//! Universe levels, in the shape the ported elaborator code uses them.
//!
//! The levels are the store's ([`shomei_store::level::Levels`]): one
//! interner for the pack and everything made later, so nothing here is
//! forgotten after a declaration (`rewind` and `persist` have nothing to
//! do).  The algorithms on levels (`mkLevelMax'`, normalization, `geq`,
//! printing) are leap-elab's, on top of the store's constructors.

use crate::name::{Name, Names, Part};
use shomei_store::{
    env::Env,
    level::{L, LMVarId, LevelId, LevelsId},
};
use std::sync::Arc;

/// The order of universe metavariables `Level.normLt` sorts by: Lean compares their names.
pub type MVarLt<'a> = &'a dyn Fn(u32, u32) -> bool;

/// A universe level: an index into the store's table.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Level(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LNode {
    Zero,
    Succ(Level),
    Max(Level, Level),
    IMax(Level, Level),
    Param(Name),
    MVar(u32),
}

/// An interned list of levels; 0 is the empty list.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct Levels(pub u32);

pub const HAS_MVAR: u8 = 1;
pub const HAS_PARAM: u8 = 2;

impl From<LevelId> for Level {
    fn from(u: LevelId) -> Self {
        Level(u.0)
    }
}

impl From<Level> for LevelId {
    fn from(u: Level) -> Self {
        LevelId(u.0)
    }
}

impl From<LevelsId> for Levels {
    fn from(us: LevelsId) -> Self {
        Levels(us.0)
    }
}

impl From<Levels> for LevelsId {
    fn from(us: Levels) -> Self {
        LevelsId(us.0)
    }
}

/// The levels of an environment.  Cloning shares them.
#[derive(Clone)]
pub struct LevelStore {
    env: Arc<Env>,
}

impl LevelStore {
    pub const ZERO: Level = Level(0);

    pub fn new(env: Arc<Env>) -> Self {
        Self { env }
    }

    #[inline]
    fn table(&self) -> &shomei_store::level::Levels {
        &self.env.store.levels
    }

    pub fn mk(&self, n: LNode) -> Level {
        let t = self.table();
        match n {
            LNode::Zero => Self::ZERO,
            LNode::Succ(a) => t.succ(a.into()).into(),
            LNode::Max(a, b) => t.max(a.into(), b.into()).into(),
            LNode::IMax(a, b) => t.imax(a.into(), b.into()).into(),
            LNode::Param(name) => t.param(&self.env.store.names, name.id()).into(),
            LNode::MVar(i) => t.mvar(LMVarId(i)).into(),
        }
    }

    #[inline]
    pub fn get(&self, l: Level) -> LNode {
        match self.table().view(l.into()) {
            L::Zero => LNode::Zero,
            L::Succ(a) => LNode::Succ(a.into()),
            L::Max(a, b) => LNode::Max(a.into(), b.into()),
            L::IMax(a, b) => LNode::IMax(a.into(), b.into()),
            L::Param(n) => LNode::Param(n.into()),
            L::MVar(m) => LNode::MVar(m.0),
        }
    }

    #[inline]
    pub fn flags(&self, l: Level) -> u8 {
        let t = self.table();
        (if t.has_mvar(l.into()) { HAS_MVAR } else { 0 }) | (if t.has_param(l.into()) { HAS_PARAM } else { 0 })
    }

    /// Lean's `Level.hash`.
    pub fn lean_hash(&self, _names: &Names, l: Level) -> u64 {
        self.table().hash(l.into())
    }

    /// Every level lasts: the store keeps one table.
    pub fn is_lasting(&self, _l: Level) -> bool {
        true
    }

    pub fn persist(&self, l: Level) -> Option<Level> {
        Some(l)
    }

    pub fn list_is_lasting(&self, _ls: Levels) -> bool {
        true
    }

    pub fn persist_list(&self, ls: Levels) -> Option<Levels> {
        Some(ls)
    }

    pub fn list(&self, ls: &[Level]) -> Levels {
        // SAFETY: `Level` is `repr(transparent)` over the `u32` that `LevelId` is too.
        let ids: &[LevelId] = unsafe { std::slice::from_raw_parts(ls.as_ptr().cast(), ls.len()) };
        self.table().list(ids).into()
    }

    #[inline]
    pub fn list_get(&self, l: Levels) -> &[Level] {
        let ids = self.table().list_items(l.into());
        // SAFETY: as in `list`.
        unsafe { std::slice::from_raw_parts(ids.as_ptr().cast(), ids.len()) }
    }

    #[inline]
    pub fn list_flags(&self, l: Levels) -> u8 {
        let (mvar, param) = self.table().list_flags(l.into());
        (if mvar { HAS_MVAR } else { 0 }) | (if param { HAS_PARAM } else { 0 })
    }

    /// Nothing is forgotten after a declaration.
    pub fn checkpoint(&self) {}

    pub fn persist_closed(&self) {}

    pub fn rewind(&self) {}

    // The rest is leap-elab's, on the constructors above.

    pub fn has_mvar(&self, l: Level) -> bool {
        self.flags(l) & HAS_MVAR != 0
    }
    pub fn has_param(&self, l: Level) -> bool {
        self.flags(l) & HAS_PARAM != 0
    }
    pub fn len(&self) -> usize {
        self.table().nodes().len() as usize
    }
    pub fn succ(&mut self, l: Level) -> Level {
        self.mk(LNode::Succ(l))
    }
    pub fn param(&mut self, n: Name) -> Level {
        self.mk(LNode::Param(n))
    }
    pub fn mvar(&mut self, i: u32) -> Level {
        self.mk(LNode::MVar(i))
    }
    pub fn one(&mut self) -> Level {
        self.succ(Self::ZERO)
    }
    pub fn of_nat(&mut self, k: u64) -> Level {
        let mut l = Self::ZERO;
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn add_offset(&mut self, mut l: Level, k: u64) -> Level {
        for _ in 0..k {
            l = self.succ(l);
        }
        l
    }
    pub fn max_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::Max(a, b))
    }
    pub fn imax_raw(&mut self, a: Level, b: Level) -> Level {
        self.mk(LNode::IMax(a, b))
    }
    /// The offset view: `l = base + k`.
    pub fn offset(&self, mut l: Level) -> (Level, u64) {
        let mut k = 0;
        while let LNode::Succ(a) = self.get(l) {
            l = a;
            k += 1;
        }
        (l, k)
    }
    pub fn is_zero(&self, l: Level) -> bool {
        l == Self::ZERO
    }
    pub fn is_always_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero => true,
            LNode::Max(a, b) => self.is_always_zero(a) && self.is_always_zero(b),
            LNode::IMax(_, b) => self.is_always_zero(b),
            _ => false,
        }
    }
    pub fn is_never_zero(&self, l: Level) -> bool {
        match self.get(l) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => false,
            LNode::Succ(_) => true,
            LNode::Max(a, b) => self.is_never_zero(a) || self.is_never_zero(b),
            LNode::IMax(_, b) => self.is_never_zero(b),
        }
    }
    pub fn to_nat(&self, l: Level) -> Option<u64> {
        let (b, k) = self.offset(l);
        (b == Self::ZERO).then_some(k)
    }
    /// `max` with Lean's cheap simplifications (`mkLevelMax'`).
    pub fn max(&mut self, u: Level, v: Level) -> Level {
        // `v ≤ u` syntactically: `v` explicit with at most `u`'s offset, or a component of `u = max u₁ u₂`.
        let subsumes = |s: &Self, u: Level, v: Level| -> bool {
            if s.to_nat(v).is_some() && s.offset(u).1 >= s.offset(v).1 {
                return true;
            }
            matches!(s.get(u), LNode::Max(a, b) if s.same_level(a, v) || s.same_level(b, v))
        };
        if self.same_level(u, v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if self.is_zero(v) {
            return u;
        }
        if subsumes(self, u, v) {
            return u;
        }
        if subsumes(self, v, u) {
            return v;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk >= vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `max` as the C++ `mk_max` builds it, which `instantiateMVars` rebuilds levels with: unlike `mkLevelMax'`, it
    /// keeps `max 1 (u+1)` (an explicit level is dropped only beside another explicit one), and drops a level only
    /// beside a `max` that has it as an argument.
    pub fn max_core(&mut self, u: Level, v: Level) -> Level {
        if let (Some(a), Some(b)) = (self.to_nat(u), self.to_nat(v)) {
            return if a >= b { u } else { v };
        }
        if self.same_level(u, v) || self.is_zero(v) {
            return u;
        }
        if self.is_zero(u) {
            return v;
        }
        if matches!(self.get(v), LNode::Max(a, b) if self.same_level(a, u) || self.same_level(b, u)) {
            return v;
        }
        if matches!(self.get(u), LNode::Max(a, b) if self.same_level(a, v) || self.same_level(b, v)) {
            return u;
        }
        let ((ub, uk), (vb, vk)) = (self.offset(u), self.offset(v));
        if self.same_level(ub, vb) {
            return if uk > vk { u } else { v };
        }
        self.max_raw(u, v)
    }
    /// `imax` as the C++ `mk_imax` builds it (with `max_core`): `imax 0 u` and `imax 1 u` are `u`.
    pub fn imax_core(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max_core(u, v)
        } else if self.is_zero(v) || self.is_zero(u) || self.to_nat(u) == Some(1) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    pub fn imax(&mut self, u: Level, v: Level) -> Level {
        if self.is_never_zero(v) {
            self.max(u, v)
        } else if self.is_zero(v) || self.is_zero(u) {
            v
        } else if self.same_level(u, v) {
            u
        } else {
            self.imax_raw(u, v)
        }
    }
    #[inline]
    /// Structural equality across local and persistent level nodes.
    pub fn same_level(&self, a: Level, b: Level) -> bool {
        if a == b {
            return true;
        }
        match (self.get(a), self.get(b)) {
            (LNode::Succ(x), LNode::Succ(y)) => self.same_level(x, y),
            (LNode::Max(x, y), LNode::Max(u, v)) | (LNode::IMax(x, y), LNode::IMax(u, v)) => self.same_level(x, u) && self.same_level(y, v),
            (x, y) => x == y,
        }
    }
    pub fn same_levels(&self, a: Levels, b: Levels) -> bool {
        if a == b {
            return true;
        }
        let (a, b) = (self.list_get(a), self.list_get(b));
        a.len() == b.len() && a.iter().zip(b).all(|(&u, &v)| self.same_level(u, v))
    }

    #[inline]
    /// `l` with every metavariable replaced by `p`.
    pub fn replace_mvars(&mut self, l: Level, p: Level) -> Level {
        if !self.has_mvar(l) {
            return l;
        }
        match self.get(l) {
            LNode::MVar(_) => p,
            LNode::Succ(a) => {
                let a = self.replace_mvars(a, p);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.max_raw(a, b)
            }
            LNode::IMax(a, b) => {
                let (a, b) = (self.replace_mvars(a, p), self.replace_mvars(b, p));
                self.imax_raw(a, b)
            }
            _ => l,
        }
    }
    /// Substitute parameters.
    pub fn instantiate(&mut self, l: Level, ps: &[Name], us: &[Level]) -> Level {
        if !self.has_param(l) {
            return l;
        }
        match self.get(l) {
            LNode::Param(n) => match ps.iter().position(|p| *p == n) {
                Some(i) => us[i],
                None => l,
            },
            LNode::Succ(a) => {
                let a = self.instantiate(a, ps, us);
                self.succ(a)
            }
            LNode::Max(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.max(a, b)
            }
            LNode::IMax(a, b) => {
                let a = self.instantiate(a, ps, us);
                let b = self.instantiate(b, ps, us);
                self.imax(a, b)
            }
            _ => l,
        }
    }
    /// The number of levels and of level lists at the checkpoint.
    // Normalization, after Lean's `Level.normalize`.

    fn ctor_rank(&self, l: Level) -> u8 {
        match self.get(l) {
            LNode::Zero => 0,
            LNode::Param(_) => 1,
            LNode::MVar(_) => 2,
            LNode::Succ(_) => 3,
            LNode::Max(..) => 4,
            LNode::IMax(..) => 5,
        }
    }
    /// Lean's `Level.normLt`: the total order on levels that normalization sorts by.
    pub fn norm_lt(&self, names: &Names, mvar_lt: MVarLt, l1: Level, l2: Level) -> bool {
        self.norm_lt_aux(names, mvar_lt, l1, 0, l2, 0)
    }
    fn norm_lt_aux(&self, names: &Names, mvar_lt: MVarLt, l1: Level, k1: u64, l2: Level, k2: u64) -> bool {
        match (self.get(l1), self.get(l2)) {
            (LNode::Succ(a), _) => self.norm_lt_aux(names, mvar_lt, a, k1 + 1, l2, k2),
            (_, LNode::Succ(b)) => self.norm_lt_aux(names, mvar_lt, l1, k1, b, k2 + 1),
            (LNode::Max(a1, a2), LNode::Max(b1, b2)) | (LNode::IMax(a1, a2), LNode::IMax(b1, b2)) => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else if !self.same_level(a1, b1) {
                    self.norm_lt_aux(names, mvar_lt, a1, 0, b1, 0)
                } else {
                    self.norm_lt_aux(names, mvar_lt, a2, 0, b2, 0)
                }
            }
            (LNode::Param(n1), LNode::Param(n2)) => {
                if n1 == n2 {
                    k1 < k2
                } else {
                    name_lt(names, n1, n2)
                }
            }
            (LNode::MVar(a), LNode::MVar(b)) => {
                if a == b {
                    k1 < k2
                } else {
                    mvar_lt(a, b)
                }
            }
            _ => {
                if self.same_level(l1, l2) {
                    k1 < k2
                } else {
                    self.ctor_rank(l1) < self.ctor_rank(l2)
                }
            }
        }
    }
    fn max_args(&mut self, names: &Names, mvar_lt: MVarLt, l: Level, normalized: bool, out: &mut Vec<Level>) {
        match self.get(l) {
            LNode::Max(a, b) => {
                self.max_args(names, mvar_lt, a, normalized, out);
                self.max_args(names, mvar_lt, b, normalized, out);
            }
            _ if !normalized => {
                let n = self.normalize(names, mvar_lt, l);
                self.max_args(names, mvar_lt, n, true, out);
            }
            _ => out.push(l),
        }
    }
    fn acc_max(&mut self, result: Level, prev: Level, k: u64) -> Level {
        let p = self.add_offset(prev, k);
        if self.is_zero(result) { p } else { self.max_raw(result, p) }
    }
    /// Lean's `Level.normalize`, with `mvar_lt` Lean's order of metavariable names (`normLt`'s).
    pub fn normalize(&mut self, names: &Names, mvar_lt: MVarLt, l: Level) -> Level {
        let (u, k) = self.offset(l);
        match self.get(u) {
            LNode::Zero | LNode::Param(_) | LNode::MVar(_) => l,
            LNode::Max(a, b) => {
                let mut lvls = Vec::new();
                self.max_args(names, mvar_lt, a, false, &mut lvls);
                self.max_args(names, mvar_lt, b, false, &mut lvls);
                // Stable insertion sort with normLt.
                for i in 1..lvls.len() {
                    let mut j = i;
                    while j > 0 && self.norm_lt_aux(names, mvar_lt, lvls[j], 0, lvls[j - 1], 0) {
                        lvls.swap(j, j - 1);
                        j -= 1;
                    }
                }
                let mut first_non_explicit = 0;
                while first_non_explicit < lvls.len() && self.offset(lvls[first_non_explicit]).0 == Self::ZERO {
                    first_non_explicit += 1;
                }
                let subsumed = first_non_explicit != 0 && {
                    let max = self.offset(lvls[first_non_explicit - 1]).1;
                    lvls[first_non_explicit..].iter().any(|&l| self.offset(l).1 >= max)
                };
                let i = if subsumed { first_non_explicit } else { first_non_explicit.saturating_sub(1) };
                let (mut prev, mut prev_k) = self.offset(lvls[i]);
                let mut result = Self::ZERO;
                for &lvl in &lvls[i + 1..] {
                    let (curr, curr_k) = self.offset(lvl);
                    if !self.same_level(curr, prev) {
                        result = self.acc_max(result, prev, k + prev_k);
                    }
                    prev = curr;
                    prev_k = curr_k;
                }
                self.acc_max(result, prev, k + prev_k)
            }
            LNode::IMax(a, b) => {
                if self.is_never_zero(b) {
                    let m = self.max_raw(a, b);
                    let n = self.normalize(names, mvar_lt, m);
                    self.add_offset(n, k)
                } else {
                    let a = self.normalize(names, mvar_lt, a);
                    let b = self.normalize(names, mvar_lt, b);
                    let r = if b == Self::ZERO {
                        Self::ZERO
                    } else if a == Self::ZERO || self.to_nat(a) == Some(1) {
                        b
                    } else if self.same_level(a, b) {
                        a
                    } else {
                        self.imax_raw(a, b)
                    };
                    self.add_offset(r, k)
                }
            }
            LNode::Succ(_) => unreachable!(),
        }
    }
    /// Lean's `Level.isEquiv`; any order of metavariables normalizes both sides alike.
    pub fn is_equiv(&mut self, names: &Names, a: Level, b: Level) -> bool {
        if self.same_level(a, b) {
            return true;
        }
        let a = self.normalize(names, &|x, y| x < y, a);
        let b = self.normalize(names, &|x, y| x < y, b);
        self.same_level(a, b)
    }
    /// `u ≥ v` for all parameter values (Lean's incomplete `Level.geq`).
    pub fn geq(&mut self, names: &Names, u: Level, v: Level) -> bool {
        let u = self.normalize(names, &|x, y| x < y, u);
        let v = self.normalize(names, &|x, y| x < y, v);
        self.geq_go(u, v)
    }
    fn geq_go(&self, u: Level, v: Level) -> bool {
        if self.same_level(u, v) {
            return true;
        }
        let k = || match self.get(v) {
            LNode::IMax(v1, v2) => self.geq_go(u, v1) && self.geq_go(u, v2),
            _ => {
                let (vb, vk) = self.offset(v);
                let (ub, uk) = self.offset(u);
                (self.same_level(ub, vb) || vb == Self::ZERO) && uk >= vk
            }
        };
        match (self.get(u), self.get(v)) {
            (_, LNode::Zero) => true,
            (_, LNode::Max(v1, v2)) => self.geq_go(u, v1) && self.geq_go(u, v2),
            (LNode::Max(u1, u2), _) => self.geq_go(u1, v) || self.geq_go(u2, v) || k(),
            (LNode::IMax(_, u2), _) => self.geq_go(u2, v),
            (LNode::Succ(a), LNode::Succ(b)) => self.geq_go(a, b),
            _ => k(),
        }
    }
    pub fn display(&self, names: &Names, l: Level) -> String {
        let (b, k) = self.offset(l);
        let base = match self.get(b) {
            LNode::Zero => return k.to_string(),
            LNode::Param(n) => names.display(n),
            LNode::MVar(i) => format!("?u{i}"),
            LNode::Max(x, y) => format!("(max {} {})", self.display(names, x), self.display(names, y)),
            LNode::IMax(x, y) => format!("(imax {} {})", self.display(names, x), self.display(names, y)),
            LNode::Succ(_) => unreachable!(),
        };
        if k == 0 { base } else { format!("{base}+{k}") }
    }
}


/// Lean's `Name.lt`.
pub fn name_lt(names: &Names, a: Name, b: Name) -> bool {
    name_cmp(names, a, b) == std::cmp::Ordering::Less
}

/// C++ `name::cmp` (`Expr.lt` / `Level.lt`): component-wise from the root, a numeral before a string, a prefix first.
pub fn name_cmp_root(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    let collect = |mut n: Name| -> smallvec::SmallVec<[Part; 8]> {
        let mut out = smallvec::SmallVec::new();
        while !n.is_anon() {
            out.push(names.part(n));
            n = names.prefix(n);
        }
        out
    };
    let (x, y) = (collect(a), collect(b));
    for (p, q) in x.iter().rev().zip(y.iter().rev()) {
        let ord = match (*p, *q) {
            (Part::Num(i), Part::Num(j)) => i.cmp(&j),
            (Part::Num(_), Part::Str(_)) => Ordering::Less,
            (Part::Str(_), Part::Num(_)) => Ordering::Greater,
            (Part::Str(i), Part::Str(j)) => names.sym_str(i).cmp(names.sym_str(j)),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    x.len().cmp(&y.len())
}

pub fn name_lt_root(names: &Names, a: Name, b: Name) -> bool {
    name_cmp_root(names, a, b) == std::cmp::Ordering::Less
}

/// Lean's `Name.cmp`: a numeric last component before a string one; otherwise the prefixes first (a shorter name
/// is smaller), then the last components.
pub fn name_cmp(names: &Names, a: Name, b: Name) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if a == b {
        return Ordering::Equal;
    }
    match (a.is_anon(), b.is_anon()) {
        (true, _) => return Ordering::Less,
        (_, true) => return Ordering::Greater,
        _ => {}
    }
    match (names.part(a), names.part(b)) {
        (Part::Num(i), Part::Num(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then(i.cmp(&j)),
        (Part::Num(_), Part::Str(_)) => Ordering::Less,
        (Part::Str(_), Part::Num(_)) => Ordering::Greater,
        (Part::Str(i), Part::Str(j)) => name_cmp(names, names.prefix(a), names.prefix(b)).then_with(|| names.sym_str(i).cmp(names.sym_str(j))),
    }
}
