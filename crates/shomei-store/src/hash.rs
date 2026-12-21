//! Hash functions that agree with Lean 4.36.0 (`mixHash`, `String.hash`).
//!
//! Terms, levels and names carry the same 32 or 64 bit hash Lean computes for
//! them, so that any procedure ordered by `Expr.hash` can be reproduced.

const M: u64 = 0xc6a4_a793_5bd1_e995;
const R: u32 = 47;

/// `mixHash` (`lean_uint64_mix_hash`).
#[inline(always)]
pub const fn mix(h: u64, k: u64) -> u64 {
    let mut k = k.wrapping_mul(M);
    k ^= k >> R;
    k ^= M;
    (h ^ k).wrapping_mul(M)
}

/// `String.hash` (`lean_string_hash`): MurmurHash64A with seed 11.
pub fn string(bytes: &[u8]) -> u64 {
    let len = bytes.len();
    let mut h: u64 = 11 ^ (len as u64).wrapping_mul(M);
    let mut chunks = bytes.chunks_exact(8);
    for c in &mut chunks {
        let mut k = u64::from_le_bytes(c.try_into().unwrap());
        k = k.wrapping_mul(M);
        k ^= k >> R;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, &b) in rest.iter().enumerate().rev() {
            h ^= u64::from(b) << (8 * i);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> R;
    h = h.wrapping_mul(M);
    h ^= h >> R;
    h
}

/// A fast non-cryptographic mixer for internal tables (not Lean's).
#[inline(always)]
pub const fn fx(h: u64, v: u64) -> u64 {
    (h.rotate_left(5) ^ v).wrapping_mul(0x517c_c1b7_2722_0a95)
}

/// Spread a 64 bit hash for use in a power-of-two table.
#[inline(always)]
pub const fn finish(h: u64) -> u64 {
    let h = h ^ (h >> 32);
    h.wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

#[cfg(test)]
mod tests {
    use super::*;

    // Values printed by Lean 4.36.0 (`hash "..."`).
    #[test]
    fn string_hash_matches_lean() {
        assert_eq!(string(b""), 9877294847684254529);
        assert_eq!(string(b"a"), 15917291556903334389);
        assert_eq!(string(b"Nat"), 7337748955408223552);
        assert_eq!(
            string(b"hello world, this is a longer string!"),
            15057205496978039291
        );
        assert_eq!(string("αβγ".as_bytes()), 10871198282752124646);
    }
}
