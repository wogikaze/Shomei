//! A compact printer for terms, for diagnostics.
use crate::expr::{E, Expr};
use crate::core::Core;

pub fn pp<C: Core>(m: &C, e: Expr, depth: u32) -> String {
    let mut s = String::new();
    go(m, e, depth, &mut s);
    s
}

fn go<C: Core>(m: &C, e: Expr, depth: u32, s: &mut String) {
    if depth == 0 {
        s.push('…');
        return;
    }
    match m.st_ref().get(e) {
        E::BVar(i) => s.push_str(&format!("#{i}")),
        E::FVar(x) => s.push_str(&m.st_ref().names.display(m.fdecl(x).name)),
        E::MVar(i) => match m.assignment(i) {
            Some(v) => go(m, v, depth, s),
            None => s.push_str(&format!("?m{i}")),
        },
        E::Sort(l) => s.push_str(&format!("Sort({})", m.st_ref().lv.display(&m.st_ref().names, l))),
        E::Const(c, _) => s.push_str(&m.st_ref().names.display(c)),
        E::App(..) => {
            let (f, args) = m.st_ref().app_args(e);
            s.push('(');
            go(m, f, depth, s);
            for a in args {
                s.push(' ');
                go(m, a, depth - 1, s);
            }
            s.push(')');
        }
        E::Lam(x, _, t, b) => {
            s.push_str(&format!("(fun {} : ", m.st_ref().names.display(x)));
            go(m, t, depth - 1, s);
            s.push_str(" => ");
            go(m, b, depth - 1, s);
            s.push(')');
        }
        E::Pi(x, bi, t, b) => {
            s.push_str(&format!("({}({}) : ", match bi { crate::expr::BI::Default => "", crate::expr::BI::Implicit => "{}", crate::expr::BI::StrictImplicit => "⦃⦄", crate::expr::BI::Inst => "[]" }, m.st_ref().names.display(x)));
            go(m, t, depth - 1, s);
            s.push_str(") → ");
            go(m, b, depth - 1, s);
        }
        E::Let(x, _, v, b, _) => {
            s.push_str(&format!("(let {} := ", m.st_ref().names.display(x)));
            go(m, v, depth - 1, s);
            s.push_str("; ");
            go(m, b, depth - 1, s);
            s.push(')');
        }
        E::Nat(k) => s.push_str(&k.to_string()),
        E::BigNat(i) => s.push_str(&m.st_ref().ex.bignats[i as usize].to_string()),
        E::Str(i) => s.push_str(&format!("{:?}", m.st_ref().ex.strs[i as usize])),
        E::Proj(_, i, x) => {
            go(m, x, depth - 1, s);
            let fields = &m.st_ref().ex;
            let field = i.small().map_or_else(
                || (fields.proj_index_value(i).into_owned() + 1u32).to_string(),
                |i| (u64::from(i) + 1).to_string(),
            );
            s.push('.');
            s.push_str(&field);
        }
        E::MData(_, x) => go(m, x, depth, s),
    }
}
