//! Lean's hygiene (`Init/Prelude`'s macro scopes, `Command.withInitQuotContext`): the quotation context of the
//! running command, `<module>.<idx>._hygCtx`, and its macro-scope counter (`Core.State.nextMacroScope`), from which
//! every hygienic name the build makes takes its scope: `base._@.<module>.<idx>._hygCtx._hyg.<scope>`.
//!
//! A top-level command's context takes as `idx` the hash of its source (`elabCommandTopLevel`), a declaration's the
//! hash of its names (`elabMutualDef`, `elabDeclaration`); either starts its scopes at `firstFrontendMacroScope + 1`
//! and gives the enclosing counter back when it ends. The counter only grows: `Core.SavedState.restore` keeps it, so
//! backtracking keeps the scopes an attempt took.
use super::Elab;
use crate::core::Core;
use crate::name::{Name, Names, Part};
use std::cell::{Cell, RefCell};
use std::sync::Arc;

/// Lean's `firstFrontendMacroScope`: the scope of the frontend outside a command's elaboration (its linters).
pub(crate) const FRONTEND_SCOPE: u64 = 1;
/// `firstFrontendMacroScope + 1`, where a fresh context's counter starts.
const FIRST_SCOPE: u64 = FRONTEND_SCOPE + 1;

#[derive(Clone, Default)]
struct Quot {
    module: Option<Name>,
    /// The indices the module's contexts have taken (Lean's `usedQuotCtxts`).
    used: std::sync::Arc<rustc_hash::FxHashSet<u32>>,
    idx: Option<u32>,
    next: u64,
    /// The counter shared by deferred handlers of the current declaration.
    handlers: Option<Arc<Cell<u64>>>,
    /// Inside a realization (`realizeConst`'s fresh `Core` run): no quotation context.
    realizing: bool,
}

/// The quotation context, counter and scope a declaration's context was entered from.
pub(crate) struct DeclQuotOuter {
    idx: Option<u32>,
    next: u64,
    handlers: Option<Arc<Cell<u64>>>,
    scope: u64,
}

/// The quotation context and macro scope in which a declaration queued a handler.
#[derive(Clone)]
pub(super) struct HandlerQuotation {
    index: Option<u32>,
    next: Arc<Cell<u64>>,
    scope: u64,
}

thread_local! {
    static QUOT: RefCell<Quot> = RefCell::new(Quot::default());
}

/// The command's macro scope counter (Lean's `Command.State.nextMacroScope`, threaded into `Core` and `Term`): the
/// next fresh scope. The meta layer's Lean code takes its scopes from it too.
pub(crate) fn next_scope() -> u64 {
    QUOT.with(|q| q.borrow().next.max(FIRST_SCOPE))
}

/// A Lean entry's current scope and its share of the fresh scope supply.
#[derive(Clone, Copy)]
pub(super) enum QuotationScope {
    Fresh,
    Current(u64),
}

impl QuotationScope {
    pub(super) fn current_and_next(self) -> (usize, usize) {
        let next = next_scope() as usize;
        match self {
            Self::Fresh => (next, next + 1),
            Self::Current(current) => (current as usize, next),
        }
    }
}

/// The quotation context names with macro scopes take in `module` (Lean's `quotContext`): the declaration's
/// `module.idx._hygCtx` (`withInitQuotContext`), else the module.
pub(crate) fn quot_context(names: &mut Names, module: Name) -> Name {
    let (idx, realizing) = QUOT.with(|q| {
        let q = q.borrow();
        (if q.module == Some(module) { q.idx } else { None }, q.realizing)
    });
    if realizing {
        return Name::ANON;
    }
    match idx {
        Some(i) => {
            let n = names.num(module, i as u64);
            names.str(n, "_hygCtx")
        }
        None => module,
    }
}

/// Account for scopes taken by Lean code in this quotation context.
pub(crate) fn advance_next_scope(n: u64) {
    QUOT.with(|q| {
        let mut q = q.borrow_mut();
        q.next = q.next.max(n);
    });
}

/// Restore the thread-local macro-scope counter to a saved checkpoint.
pub(crate) fn set_next_scope(n: u64) {
    QUOT.with(|q| {
        q.borrow_mut().next = n;
    });
}

/// The command-local quotation context fields (`idx`, `next`, `realizing`), leaving the monotonic
/// `used` set shared across the module untouched.
#[derive(Clone, Copy)]
pub(crate) struct SavedQuotScope {
    idx: Option<u32>,
    next: u64,
    realizing: bool,
}

/// The commands from here on are of another file: no index is taken.
pub(crate) fn begin_file() {
    QUOT.with(|q| *q.borrow_mut() = Quot::default());
}

/// The quotation context names are made in.
pub(super) fn quotation_index() -> (Option<u32>, bool) {
    QUOT.with(|q| {
        let q = q.borrow();
        (q.idx, q.realizing)
    })
}

/// The indices taken so far: a command that is given up gives back those it took ([`return_quotations`]), so that the
/// same command elaborated again makes the same names.
#[derive(Clone)]
pub(crate) struct TakenQuotations(Arc<rustc_hash::FxHashSet<u32>>);

pub(crate) fn taken_quotations() -> TakenQuotations {
    QUOT.with(|q| TakenQuotations(q.borrow().used.clone()))
}

pub(crate) fn return_quotations(taken: &TakenQuotations) {
    QUOT.with(|q| q.borrow_mut().used = taken.0.clone());
}

pub(crate) fn save_quot_scope() -> SavedQuotScope {
    QUOT.with(|q| {
        let q = q.borrow();
        SavedQuotScope { idx: q.idx, next: q.next, realizing: q.realizing }
    })
}

pub(crate) fn with_quot_scope<T>(saved: SavedQuotScope, f: impl FnOnce() -> T) -> T {
    let prev = QUOT.with(|q| {
        let mut q = q.borrow_mut();
        SavedQuotScope {
            idx: std::mem::replace(&mut q.idx, saved.idx),
            next: std::mem::replace(&mut q.next, saved.next),
            realizing: std::mem::replace(&mut q.realizing, saved.realizing),
        }
    });
    let r = f();
    QUOT.with(|q| {
        let mut q = q.borrow_mut();
        q.idx = prev.idx;
        q.next = prev.next;
        q.realizing = prev.realizing;
    });
    r
}

/// Lean's `Name.hash`.
pub fn name_hash(names: &Names, n: Name) -> u64 {
    names.lean_hash(n)
}

/// Lean's `hash` of an `Array Name`.
pub fn names_hash(names: &Names, ns: &[Name]) -> u64 {
    ns.iter().fold(7, |h, &n| crate::lean_rt::name::mix_hash(h, name_hash(names, n)))
}

impl<C: Core> Elab<C> {
    /// A speculative command restores its quotation context and fresh scope supply with its state.
    pub(super) fn without_modifying_quot<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = QUOT.with(|q| q.borrow().clone());
        let result = f(self);
        QUOT.with(|q| *q.borrow_mut() = saved);
        result
    }

    /// Enter a quotation context of `module` with the hint `hint` (`withInitQuotContext`): its index past those the
    /// module has used, its current scope and fresh-scope counter starting afresh.
    fn enter_quot_context(&mut self, hint: u64) -> (Option<u32>, u64, Option<Arc<Cell<u64>>>, u64) {
        let scope = std::mem::replace(&mut self.command_scope, FRONTEND_SCOPE);
        let module = self.module;
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            if q.module != Some(module) {
                *q = Quot { module: Some(module), ..Quot::default() };
            }
            let mut idx = hint as u32;
            while q.used.contains(&idx) {
                idx = idx.wrapping_add(1);
            }
            std::sync::Arc::make_mut(&mut q.used).insert(idx);
            let outer = (q.idx.replace(idx), q.next, q.handlers.take(), scope);
            q.next = FIRST_SCOPE;
            outer
        })
    }

    /// The top-level command's context, from the hash of its source (`hint`); a command without source keeps the
    /// enclosing one.
    pub(super) fn enter_command_quot_context(&mut self, hint: Option<u64>) {
        match hint {
            Some(h) => {
                self.enter_quot_context(h);
            }
            None => QUOT.with(|q| q.borrow_mut().next = FIRST_SCOPE),
        }
    }

    /// `f` in a declaration's quotation context, `hint` the hash of its names; the enclosing context and counter
    /// after (`withInitQuotContext`'s `finally`).
    pub(super) fn with_decl_quot_context<T>(&mut self, hint: u64, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = self.enter_decl_quot_context(hint);
        let r = f(self);
        self.leave_decl_quot_context(outer);
        r
    }

    /// Enter a declaration's quotation context (`with_decl_quot_context`'s first half): the enclosing one, for
    /// `leave_decl_quot_context`.
    pub(crate) fn enter_decl_quot_context(&mut self, hint: u64) -> DeclQuotOuter {
        let (idx, next, handlers, scope) = self.enter_quot_context(hint);
        // The command's quotations, expanded before it, are elaborated in its declaration's context.
        let quotations = std::mem::take(&mut self.quotation_scopes);
        self.take_macro_scopes(quotations);
        DeclQuotOuter { idx, next, handlers, scope }
    }

    /// Leave a declaration's quotation context for the enclosing one `outer`.
    pub(crate) fn leave_decl_quot_context(&mut self, outer: DeclQuotOuter) {
        let DeclQuotOuter { idx, next, handlers, scope } = outer;
        let inner_scope = std::mem::replace(&mut self.command_scope, scope);
        self.decl_quotation = Some(QUOT.with(|q| {
            let mut q = q.borrow_mut();
            if let Some(handler) = &q.handlers {
                handler.set(handler.get().max(q.next));
            }
            // A counter of its own: the deriving handlers the declaration queued continue from where it ended.
            let ended = HandlerQuotation { index: q.idx, next: Arc::new(Cell::new(q.next)), scope: inner_scope };
            (q.idx, q.next, q.handlers) = (idx, next, handlers);
            ended
        }));
    }

    pub(super) fn handler_quotation(&self) -> HandlerQuotation {
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let next = q.next;
            let counter = q.handlers.get_or_insert_with(|| Arc::new(Cell::new(next))).clone();
            HandlerQuotation { index: q.idx, next: counter, scope: self.command_scope }
        })
    }

    pub(super) fn with_handler_quotation<T>(&mut self, context: HandlerQuotation, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let next = if q.handlers.as_ref().is_some_and(|counter| Arc::ptr_eq(counter, &context.next)) {
                q.next.max(context.next.get())
            } else {
                context.next.get()
            };
            let saved = (q.idx, q.next, q.handlers.take());
            (q.idx, q.next, q.handlers) = (context.index, next, Some(context.next));
            saved
        });
        let outer_scope = std::mem::replace(&mut self.command_scope, context.scope);
        let result = f(self);
        self.command_scope = outer_scope;
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let counter = q.handlers.take().expect("a handler's quotation context");
            counter.set(counter.get().max(q.next));
            let (idx, next, handlers) = saved;
            q.idx = idx;
            q.next = handlers.as_ref().filter(|outer| Arc::ptr_eq(outer, &counter)).map_or(next, |outer| next.max(outer.get()));
            q.handlers = handlers;
        });
        result
    }

    /// `f` as a realization runs (`realizeConst`'s `Core` run from a fresh state): names take scopes without a
    /// quotation context, from `firstFrontendMacroScope + 1`; the enclosing context and counter after.
    pub(super) fn with_realization_quot_context<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let outer = (q.realizing, q.next);
            q.realizing = true;
            q.next = FIRST_SCOPE;
            outer
        });
        let r = f(self);
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            (q.realizing, q.next) = outer;
        });
        r
    }

    /// `withFreshMacroScope`'s scope.
    pub fn fresh_macro_scope(&mut self) -> u64 {
        QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let k = q.next.max(FIRST_SCOPE);
            q.next = k + 1;
            k
        })
    }

    /// `f` with the fresh scopes it takes given back after, and their number.
    pub(super) fn with_scopes_given_back<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> (T, usize) {
        let next = QUOT.with(|q| q.borrow().next);
        let r = f(self);
        let used = QUOT.with(|q| {
            let mut q = q.borrow_mut();
            let used = q.next.saturating_sub(next);
            q.next = next;
            used
        });
        (r, used as usize)
    }

    /// The syntax of a command that declares, its quotations expanded: the scopes they take are taken where Lean
    /// elaborates them, in the declaration's quotation context (`quotation_scopes`, which the next one entered takes),
    /// or after `elaborate` when it entered none.
    pub(super) fn with_declaration_syntax<T>(&mut self, stx: &crate::parse::stx::Stx, elaborate: impl FnOnce(&mut Self, &crate::syntax::Syntax) -> crate::meta::R<T>) -> crate::meta::R<T> {
        let (c, quotations) = self.with_scopes_given_back(|me| me.command_syntax(stx));
        let c = c?;
        let outer = std::mem::replace(&mut self.quotation_scopes, quotations);
        let r = elaborate(self, &c);
        let unused = std::mem::replace(&mut self.quotation_scopes, outer);
        self.take_macro_scopes(unused);
        r
    }

    /// `f` with the fresh scopes it takes given back after: a `set savedState` of the command state.
    pub(super) fn with_scopes_restored<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let next = QUOT.with(|q| q.borrow().next);
        let r = f(self);
        QUOT.with(|q| q.borrow_mut().next = next);
        r
    }

    /// The scopes `n` steps of Lean's elaboration take that the native elaborator does not run as such (macro
    /// attempts, the commands of a macro's expansion it elaborates in place).
    pub(super) fn take_macro_scopes(&mut self, n: usize) {
        for _ in 0..n {
            self.fresh_macro_scope();
        }
    }

    /// Set the current scope for `f` while keeping the fresh scope supply shared.
    pub(super) fn with_macro_scope<T>(&mut self, scope: u64, f: impl FnOnce(&mut Self) -> T) -> T {
        let outer = std::mem::replace(&mut self.command_scope, scope);
        let result = f(self);
        self.command_scope = outer;
        result
    }

    /// `withFreshMacroScope <| addMacroScope base`: `base` with a fresh scope of the current context
    /// (`Name.addMacroScope`: a name with macro scopes of the context gets one more).
    pub fn macro_scoped(&mut self, base: &str) -> Name {
        let k = self.fresh_macro_scope();
        let b = self.m.st().names.of(base);
        self.add_scope(b, k)
    }

    /// The identifier a quotation makes for the global constant `n`: `n` with a fresh macro scope, so a user local of
    /// the same name does not capture it, preresolved to `n`.
    pub fn quoted_global(&mut self, n: &str) -> crate::syntax::Syntax {
        let n = self.m.n(n);
        let k = self.fresh_macro_scope();
        let scoped = self.add_scope(n, k);
        crate::syntax::Syntax::of_node(crate::syntax::Node::Ident(scoped, vec![crate::syntax::Pre::Decl(n, Vec::new())]))
    }

    /// `Name.addMacroScope` of the current context: `n` with scope `k`. A name with scopes of another context keeps
    /// them, with that context, among its imported components.
    pub fn add_scope(&mut self, n: Name, k: u64) -> Name {
        let module = self.module;
        let (idx, realizing) = QUOT.with(|q| {
            let q = q.borrow();
            (if q.module == Some(module) { q.idx } else { None }, q.realizing)
        });
        let names = &mut self.m.st().names;
        let mut ctx = if realizing { Name::ANON } else { module };
        if !realizing && let Some(i) = idx {
            ctx = names.num(ctx, i as u64);
            ctx = names.str(ctx, "_hygCtx");
        }
        if !names.has_macro_scopes(n) {
            return review(names, n, Name::ANON, ctx, &[k]);
        }
        let v = extract_macro_scopes(names, n);
        if v.ctx == ctx {
            return names.num(n, k);
        }
        let mut imported = names.append(v.imported, v.ctx);
        for &s in &v.scopes {
            imported = names.num(imported, s);
        }
        review(names, v.name, imported, ctx, &[k])
    }
}

/// Lean's `Name.append`: `a ++ b` in the name before the macro scopes of the one that has some.
pub fn name_append(names: &mut Names, a: Name, b: Name) -> Name {
    match (names.has_macro_scopes(a), names.has_macro_scopes(b)) {
        (true, true) => Name::ANON,
        (true, false) => {
            let v = extract_macro_scopes(names, a);
            let n = names.append(v.name, b);
            review(names, n, v.imported, v.ctx, &v.scopes)
        }
        (false, true) => {
            let v = extract_macro_scopes(names, b);
            let n = names.append(a, v.name);
            review(names, n, v.imported, v.ctx, &v.scopes)
        }
        (false, false) => names.append(a, b),
    }
}

/// Lean's `appendTag`: `suffix` without its macro scopes appended to `tag`'s base name (`Name.modifyBase`).
pub(super) fn append_tag(names: &mut Names, tag: Name, suffix: Name) -> Name {
    let suffix = names.erase_macro_scopes(suffix);
    name_append(names, tag, suffix)
}

/// Lean's `MacroScopesView`.
pub struct MacroScopes {
    pub name: Name,
    pub imported: Name,
    pub ctx: Name,
    pub scopes: Vec<u64>,
}

/// Lean's `MacroScopesView.review`: `name._@.imported.ctx._hyg.scopes`, `name` without scopes.
pub fn review(names: &mut Names, name: Name, imported: Name, ctx: Name, scopes: &[u64]) -> Name {
    if scopes.is_empty() {
        return name;
    }
    let mut m = names.str(name, "_@");
    m = names.append(m, imported);
    m = names.append(m, ctx);
    m = names.str(m, "_hyg");
    for &s in scopes {
        m = names.num(m, s);
    }
    m
}

/// Lean's `extractMacroScopes` of a name with macro scopes: its scopes after `_hyg`, then its context up to `_@`, which
/// ends at the last numeric component, before which the components are the imported ones.
pub fn extract_macro_scopes(names: &mut Names, n: Name) -> MacroScopes {
    let parts = names.parts(n);
    let mut i = parts.len();
    let mut scopes = Vec::new();
    while i > 0 && let Part::Num(s) = parts[i - 1] {
        scopes.push(s);
        i -= 1;
    }
    scopes.reverse();
    // `_hyg`.
    i -= 1;
    let is_at = |p: &Part, names: &Names| matches!(p, Part::Str(s) if names.sym_str(*s) == "_@");
    let mut ctx_start = i;
    while ctx_start > 0 && !is_at(&parts[ctx_start - 1], names) && !matches!(parts[ctx_start - 1], Part::Num(_)) {
        ctx_start -= 1;
    }
    let mut imported_start = ctx_start;
    if ctx_start > 0 && matches!(parts[ctx_start - 1], Part::Num(_)) {
        while imported_start > 0 && !is_at(&parts[imported_start - 1], names) {
            imported_start -= 1;
        }
    }
    // A `_hyg` name without `_@`: `extractMainModule`'s or `extractImported`'s `panic`, the default view.
    if imported_start == 0 {
        return MacroScopes { name: Name::ANON, imported: Name::ANON, ctx: Name::ANON, scopes: Vec::new() };
    }
    let assemble = |names: &mut Names, ps: &[Part]| ps.iter().fold(Name::ANON, |a, p| names.mk(a, *p));
    let at = imported_start - 1;
    MacroScopes {
        name: assemble(names, &parts[..at]),
        imported: assemble(names, &parts[imported_start..ctx_start]),
        ctx: assemble(names, &parts[ctx_start..i]),
        scopes,
    }
}

/// Lean's `addMacroScope`: `n` with the scope `k` of the context `ctx` (a
/// module, or a declaration's quotation context in it).  A name with scopes
/// of another context keeps them, with that context, among its imported
/// components.
pub fn add_macro_scope(names: &mut Names, ctx: Name, n: Name, k: u64) -> Name {
    if !names.has_macro_scopes(n) {
        return review(names, n, Name::ANON, ctx, &[k]);
    }
    let v = extract_macro_scopes(names, n);
    if v.ctx == ctx {
        return names.num(n, k);
    }
    let mut imported = names.append(v.imported, v.ctx);
    for &s in &v.scopes {
        imported = names.num(imported, s);
    }
    review(names, v.name, imported, ctx, &[k])
}


#[cfg(test)]
mod tests {
    use super::*;

    fn name(names: &mut Names, parts: &[&str]) -> Name {
        parts.iter().fold(Name::ANON, |a, p| match p.parse::<u64>() {
            Ok(k) => names.num(a, k),
            Err(_) => names.str(a, p),
        })
    }

    #[test]
    fn a_scope_of_another_context_nests() {
        let mut names = Names::fresh();
        let ctx = name(&mut names, &["M", "123", "_hygCtx"]);
        let x = name(&mut names, &["x", "_@", "M", "123", "_hygCtx", "_hyg", "41"]);
        let v = extract_macro_scopes(&mut names, x);
        assert_eq!(names.display(v.name), "x");
        assert_eq!(names.display(v.imported), "M.123");
        assert_eq!(names.display(v.ctx), "_hygCtx");
        assert_eq!(v.scopes, vec![41]);
        let mut imported = names.append(v.imported, v.ctx);
        imported = names.num(imported, 41);
        let r = review(&mut names, v.name, imported, ctx, &[53]);
        assert_eq!(names.display(r), "x._@.M.123._hygCtx.41.M.123._hygCtx._hyg.53");
    }

    #[test]
    fn a_hyg_name_without_its_marker_is_the_default_view() {
        let mut names = Names::fresh();
        let n = name(&mut names, &["x", "_hyg", "3"]);
        let v = extract_macro_scopes(&mut names, n);
        assert!(v.name.is_anon() && v.imported.is_anon() && v.ctx.is_anon() && v.scopes.is_empty());
        let b = name(&mut names, &["b"]);
        assert_eq!(name_append(&mut names, n, b), b);
    }
}
