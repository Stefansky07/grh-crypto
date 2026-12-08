import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-!
# Strong probable-primality correctness

The analytic witness bound is not proved here. `bounded_test_correct` takes an
explicit witness-bound hypothesis. The unconditional results prove that primes
pass the strong test and that a failed test is a compositeness certificate.
-/

namespace MillerRabin

/-- A strong probable-prime pass, with zero residue accepted as in the code. -/
def StrongProbablePrime (n a : ℕ) : Prop :=
  ∃ d s : ℕ, Odd d ∧ n - 1 = 2 ^ s * d ∧
    (a % n = 0 ∨ a ^ d % n = 1 ∨ a ^ d % n = n - 1 ∨
      ∃ i : ℕ, i < s ∧ a ^ (d * 2 ^ (i + 1)) % n = n - 1)

/-- Every prime passes every strong probable-prime test. -/
theorem prime_strongProbablePrime {n a : ℕ} (hn : n.Prime) :
    StrongProbablePrime n a := by
  letI : Fact n.Prime := ⟨hn⟩
  obtain ⟨s, d, hdodd, hdecomp⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Nat.sub_ne_zero_of_lt hn.one_lt)
  refine ⟨d, s, hdodd, hdecomp, ?_⟩
  · by_cases hz : a % n = 0
    · exact Or.inl hz
    · have ha0 : (a : ZMod n) ≠ 0 := by
        intro hzero
        exact hz (Nat.mod_eq_zero_of_dvd
          ((ZMod.natCast_zmod_eq_zero_iff_dvd a n).mp hzero))
      let x : (ZMod n)ˣ := Units.mk0 ((a ^ d : ℕ) : ZMod n) (by
        simp only [Nat.cast_pow]
        exact pow_ne_zero d ha0)
      by_cases hx1 : x = 1
      · have hv := congrArg Units.val hx1
        have hone : a ^ d % n = 1 % n :=
          (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 n).mp (by simpa [x] using hv)
        exact Or.inr (Or.inl (by simpa [Nat.mod_eq_of_lt hn.one_lt] using hone))
      · have hxpow : x ^ (2 ^ s) = 1 := by
          have hfermat : (a : ZMod n) ^ (n - 1) = 1 :=
            ZMod.pow_card_sub_one_eq_one (a := (a : ZMod n)) ha0
          rw [hdecomp, pow_mul] at hfermat
          apply Units.ext
          simpa only [x, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one,
            Nat.cast_pow, ← pow_mul, Nat.mul_comm] using hfermat
        obtain ⟨k, hk, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
          (orderOf_dvd_of_pow_eq_one hxpow)
        have hk0 : k ≠ 0 := by
          intro hkzero
          subst k
          simp only [pow_zero] at hord
          exact hx1 (orderOf_eq_one_iff.mp hord)
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        let y := x ^ (2 ^ (k - 1))
        have hy_sq : y ^ 2 = 1 := by
          have he : 2 ^ (k - 1) * 2 = 2 ^ k := by
            calc
              2 ^ (k - 1) * 2 = 2 ^ (k - 1 + 1) := by rw [pow_succ]
              _ = 2 ^ k := by congr 1; omega
          calc
            y ^ 2 = x ^ (2 ^ (k - 1) * 2) := by rw [pow_mul]
            _ = x ^ (2 ^ k) := by rw [he]
            _ = 1 := by rw [← hord, pow_orderOf_eq_one]
        have hy_ne1 : y ≠ 1 := by
          intro hy
          have hdiv : orderOf x ∣ 2 ^ (k - 1) := orderOf_dvd_of_pow_eq_one hy
          rw [hord] at hdiv
          have hle : k ≤ k - 1 := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hdiv
          omega
        have hyval : (y : ZMod n) = -1 := by
          have hsq : (y : ZMod n) ^ 2 = 1 := by
            have hcoe : ((y ^ 2 : (ZMod n)ˣ) : ZMod n) = (1 : (ZMod n)ˣ) :=
              congrArg Units.val hy_sq
            simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hcoe
          exact (sq_eq_one_iff.mp hsq).resolve_left (by
            intro hone
            exact hy_ne1 (Units.ext hone))
        have hycast : ((a ^ (d * 2 ^ (k - 1)) : ℕ) : ZMod n) = -1 := by
          have hv : ((x ^ (2 ^ (k - 1)) : (ZMod n)ˣ) : ZMod n) = -1 := hyval
          simpa only [x, y, Units.val_pow_eq_pow_val, Units.val_mk0, Nat.cast_pow,
            ← pow_mul] using hv
        have hmod : a ^ (d * 2 ^ (k - 1)) % n = n - 1 := by
          have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
            rw [Nat.cast_sub hn.one_le, Nat.cast_one, ZMod.natCast_self]
            simp
          have hcast : ((a ^ (d * 2 ^ (k - 1)) : ℕ) : ZMod n) =
              ((n - 1 : ℕ) : ZMod n) := by
            rw [hneg]
            exact hycast
          simpa [Nat.mod_eq_of_lt hn.one_lt] using
            (ZMod.natCast_eq_natCast_iff' _ (n - 1) n).mp hcast
        by_cases hkone : k = 1
        · exact Or.inr (Or.inr (Or.inl (by simpa [hkone] using hmod)))
        · have hk2 : 2 ≤ k := by omega
          have hi : k - 2 < s := by omega
          have hpow : d * 2 ^ (k - 2 + 1) = d * 2 ^ (k - 1) := by
            congr 2
            omega
          exact Or.inr (Or.inr (Or.inr ⟨k - 2, hi, by rwa [hpow]⟩))

/-- A failed strong test is an unconditional compositeness certificate. -/
theorem strong_witness_composite {n a : ℕ}
    (h : ¬ StrongProbablePrime n a) : ¬ n.Prime :=
  fun hp => h (prime_strongProbablePrime hp)

/-- Passing every integer-base test in `[2, B]`. -/
def PassesBoundedTest (n B : ℕ) : Prop :=
  ∀ a : ℕ, 2 ≤ a → a ≤ B → StrongProbablePrime n a

/-- Explicit external certificate that a composite has a witness in `[2, B]`. -/
def WitnessBound (n B : ℕ) : Prop :=
  ∃ a : ℕ, 2 ≤ a ∧ a ≤ B ∧ ¬ StrongProbablePrime n a

/-- Correctness of a bounded scan when its witness bound is supplied explicitly. -/
theorem bounded_test_correct {n B : ℕ}
    (hbound : ¬ n.Prime → WitnessBound n B) : PassesBoundedTest n B ↔ n.Prime := by
  constructor
  · intro hpass
    by_contra hprime
    obtain ⟨a, ha2, haB, hwit⟩ := hbound hprime
    exact hwit (hpass a ha2 haB)
  · intro hp a _ _
    exact prime_strongProbablePrime hp

end MillerRabin
