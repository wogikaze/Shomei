//! The constants `Sym` and its clients name, interned once per `SymM` run.
use crate::name::{Name, Names};

macro_rules! sym_names {
    ($($field:ident = $s:literal),* $(,)?) => {
        #[derive(Clone, Debug)]
        pub struct Ns { $(pub $field: Name),* }
        impl Ns {
            pub fn new(names: &mut Names) -> Ns {
                Ns { $($field: names.of($s)),* }
            }
        }
    };
}

sym_names! {
    true_ = "True",
    false_ = "False",
    true_intro = "True.intro",
    not = "Not",
    not_false = "not_false",
    bool = "Bool",
    bool_true = "Bool.true",
    bool_false = "Bool.false",
    nat = "Nat",
    nat_zero = "Nat.zero",
    nat_succ = "Nat.succ",
    int = "Int",
    ordering_eq = "Ordering.eq",
    of_nat = "OfNat.ofNat",
    neg = "Neg.neg",
    hadd = "HAdd.hAdd",
    hsub = "HSub.hSub",
    hmul = "HMul.hMul",
    hdiv = "HDiv.hDiv",
    hmod = "HMod.hMod",
    bitvec = "BitVec",
    bitvec_of_nat = "BitVec.ofNat",
    bitvec_of_nat_lt = "BitVec.ofNatLT",
    fin = "Fin",
    char_of_nat = "Char.ofNat",
    eq = "Eq",
    eq_refl = "Eq.refl",
    eq_trans = "Eq.trans",
    congr_arg = "congrArg",
    congr_fun = "congrFun",
    congr_fun_p = "congrFun'",
    congr = "congr",
    decidable = "Decidable",
    decidable_intro = "Decidable.intro",
    decide = "Decidable.decide",
    ite = "ite",
    dite = "dite",
    cond = "cond",
    of_eq_true = "of_eq_true",
    of_eq_false = "of_eq_false",
    eq_true = "eq_true",
    eq_false = "eq_false",
    no_index = "noindex",
    grind_eq_match = "Lean.Grind.EqMatch",
    grind_match_cond = "Lean.Grind.MatchCond",
    grind_nested_decidable = "Lean.Grind.nestedDecidable",
    uvar = "_uvar",
    list_nil = "List.nil",
    list_cons = "List.cons",
}
