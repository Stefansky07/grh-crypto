import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-!
# Q1: Strict Miller–Rabin Specification, Executable Reflection, and Two Counterexamples
Formalizes Astra's proof (`blog/astra_showcase/proofs/q01_miller_rabin.md`):
- Strict textbook index range `0 ≤ r < s` (excluding `r = s`, i.e., `a^(n-1) ≡ -1`).
- Executable `strongTestBool` and `boundedScanBool` with exact boolean reflection.
- `prime_passes_strongTest`, `boundedScanBool_correct`.
- `odd_pow_sub_one_ne_neg_one`: Astra's theorem that for every odd `n > 1` and all `a`,
  `a ^ (n - 1) % n ≠ n - 1` (so the extra `r = s` branch is unreachable on odd inputs).
- `even_endpoint_counterexample` (`n = 28, a = 3`) and `strong_liars_not_closed` (`n = 65`).
-/

namespace Astra.MillerRabin

/-- Strict Miller–Rabin strong probable-prime predicate: `x₀ = 1` or `∃ r < s, x_r = n - 1`. -/
def StrongPass (n s d a : ℕ) : Prop :=
  a ^ d % n = 1 ∨ ∃ r < s, a ^ (d * 2 ^ r) % n = n - 1

/-- Executable squaring loop checking `x_0, ..., x_{s-1}` against `n - 1`. -/
def strongLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => if x == n - 1 then true else strongLoop n k (x * x % n)

/-- Executable strong probable-prime test for `n - 1 = 2^s * d`. -/
def strongTestBool (n s d a : ℕ) : Bool :=
  let x := a ^ d % n
  if x == 1 then true else strongLoop n s x

theorem strongLoop_eq_true_iff (n : ℕ) :
    ∀ k x : ℕ, strongLoop n k (x % n) = true ↔ ∃ r < k, x ^ (2 ^ r) % n = n - 1 := by
  intro k
  induction k with
  | zero =>
    intro x; simp [strongLoop]
  | succ k ih =>
    intro x
    unfold strongLoop
    by_cases hx : x % n = n - 1
    · simp only [beq_iff_eq, hx, if_true, true_iff]
      exact ⟨0, Nat.zero_lt_succ k, by simpa using hx⟩
    · simp only [beq_iff_eq, hx, if_false]
      have hsq : x % n * (x % n) % n = (x * x) % n := (Nat.mul_mod x x n).symm
      rw [hsq, ih (x * x)]
      have hpow_eq : ∀ r : ℕ, (x * x) ^ (2 ^ r) = x ^ (2 ^ (r + 1)) := fun r => by
        rw [← sq, ← pow_mul, mul_comm, ← pow_succ]
      constructor
      · rintro ⟨r, hr, hpow⟩
        refine ⟨r + 1, Nat.succ_lt_succ hr, ?_⟩
        rwa [← hpow_eq]
      · rintro ⟨r, hr, hpow⟩
        cases r with
        | zero => exact absurd (by simpa using hpow) hx
        | succ r =>
          refine ⟨r, Nat.lt_of_succ_lt_succ hr, ?_⟩
          rwa [hpow_eq]

/-- Executable `strongTestBool` reflects `StrongPass` identically. -/
theorem strongTestBool_eq_true_iff (n s d a : ℕ) :
    strongTestBool n s d a = true ↔ StrongPass n s d a := by
  unfold strongTestBool StrongPass
  by_cases hx : a ^ d % n = 1
  · simp [hx]
  · simp only [beq_iff_eq, hx, if_false, false_or]
    rw [strongLoop_eq_true_iff]
    simp_rw [pow_mul]

/-- Theorem 1: Every prime `n` with `n - 1 = 2^s * d` passes for every coprime base `a`. -/
theorem prime_passes_strongTest {n s d a : ℕ} (hn : n.Prime)
    (hdecomp : n - 1 = 2 ^ s * d) (ha : a % n ≠ 0) : StrongPass n s d a := by
  letI : Fact n.Prime := ⟨hn⟩
  have ha0 : (a : ZMod n) ≠ 0 := fun h =>
    ha (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_zmod_eq_zero_iff_dvd a n).mp h))
  have hxpow : ((a ^ d : ℕ) : ZMod n) ^ (2 ^ s) = 1 := by
    rw [Nat.cast_pow, ← pow_mul, mul_comm, ← hdecomp]
    exact ZMod.pow_card_sub_one_eq_one ha0
  classical
  have hex : ∃ j, ((a ^ d : ℕ) : ZMod n) ^ (2 ^ j) = 1 := ⟨s, hxpow⟩
  let j := Nat.find hex
  have hj_le : j ≤ s := Nat.find_min' hex hxpow
  have hj_spec : ((a ^ d : ℕ) : ZMod n) ^ (2 ^ j) = 1 := Nat.find_spec hex
  cases hj0 : j with
  | zero =>
    left
    rw [hj0, pow_zero, pow_one] at hj_spec
    have h1 := (ZMod.natCast_eq_natCast_iff' (a ^ d) 1 n).mp (by simpa using hj_spec)
    rwa [Nat.mod_eq_of_lt hn.one_lt] at h1
  | succ r =>
    right
    refine ⟨r, by omega, ?_⟩
    have hr_ne : ((a ^ d : ℕ) : ZMod n) ^ (2 ^ r) ≠ 1 :=
      Nat.find_min hex (by omega : r < j)
    have hr_sq : (((a ^ d : ℕ) : ZMod n) ^ (2 ^ r)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← hj0]; exact hj_spec
    have hr_neg : ((a ^ d : ℕ) : ZMod n) ^ (2 ^ r) = -1 :=
      (sq_eq_one_iff.mp hr_sq).resolve_left hr_ne
    have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub hn.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
    have hcast : ((a ^ (d * 2 ^ r) : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [hneg, pow_mul, Nat.cast_pow]; exact hr_neg
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ (d * 2 ^ r)) (n - 1) n).mp hcast
    rwa [Nat.mod_eq_of_lt (Nat.sub_lt hn.pos zero_lt_one)] at hmod

/-- Executable bounded scan testing every integer base `a ∈ [2, min B (n - 2)]`. -/
def boundedScanBool (n s d B : ℕ) : Bool :=
  (List.range (min B (n - 2) + 1)).all fun a =>
    if a < 2 then true else strongTestBool n s d a

/-- Theorem 2: Under an explicit witness bound, `boundedScanBool` reflects primality. -/
theorem boundedScanBool_correct {n s d B : ℕ} (hn5 : 5 ≤ n)
    (hdecomp : n - 1 = 2 ^ s * d)
    (hbound : ¬ n.Prime → ∃ a, 2 ≤ a ∧ a ≤ min B (n - 2) ∧ ¬ StrongPass n s d a) :
    boundedScanBool n s d B = true ↔ n.Prime := by
  unfold boundedScanBool
  rw [List.all_eq_true]
  constructor
  · intro hall
    by_contra hnp
    obtain ⟨a, ha2, haB, hfail⟩ := hbound hnp
    have hmem : a ∈ List.range (min B (n - 2) + 1) := List.mem_range.mpr (by omega)
    have hpass := hall a hmem
    simp only [show ¬ a < 2 by omega, if_false, strongTestBool_eq_true_iff] at hpass
    exact hfail hpass
  · intro hp a hmem
    by_cases ha2 : a < 2
    · simp [ha2]
    · have ha_le : a ≤ min B (n - 2) := Nat.lt_succ_iff.mp (List.mem_range.mp hmem)
      simp only [ha2, if_false, strongTestBool_eq_true_iff]
      apply prime_passes_strongTest hp hdecomp
      rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Astra's Proposition: For EVERY odd `n > 1` and ALL `a : ℕ`, `a ^ (n - 1) % n ≠ n - 1`.
Hence `step-5`'s extra `r = s` branch is mathematically unreachable on odd inputs! -/
theorem odd_pow_sub_one_ne_neg_one {n s d a : ℕ} (hn1 : 1 < n) (hodd : Odd d)
    (hdecomp : n - 1 = 2 ^ s * d) (hnodd : Odd n) :
    a ^ (n - 1) % n ≠ n - 1 := by
  intro heq
  have hmod_all : ∀ l : ℕ, l.Prime → l ∣ n → 2 ^ (s + 1) ∣ l - 1 := by
    intro l hl hln
    letI : Fact l.Prime := ⟨hl⟩
    have hlodd : l ≠ 2 := by
      intro h2; subst h2
      obtain ⟨k, hk⟩ := hln; obtain ⟨m, hm⟩ := hnodd; omega
    have hpow_l : ((a : ZMod l) ^ (n - 1)) = -1 := by
      have h1 : a ^ (n - 1) + 1 ≡ 0 [MOD n] := by
        rw [Nat.ModEq, Nat.add_mod, heq, Nat.mod_eq_of_lt hn1, Nat.sub_add_cancel (by omega),
          Nat.mod_self, Nat.zero_mod]
      have h2 : l ∣ a ^ (n - 1) + 1 := hln.trans (Nat.dvd_of_mod_eq_zero h1)
      have hz : ((a ^ (n - 1) + 1 : ℕ) : ZMod l) = 0 :=
        (ZMod.natCast_zmod_eq_zero_iff_dvd _ l).mpr h2
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hneg_ne : (-1 : ZMod l) ≠ 1 := by
      intro h1
      have h2 : (2 : ZMod l) = 0 := by
        calc (2 : ZMod l) = 1 - (-1) := by ring
          _ = 0 := by rw [h1, sub_self]
      have hd2 : l ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 l).mp h2
      rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with h | h
      · exact hl.ne_one h
      · exact hlodd h
    have ha0 : (a : ZMod l) ≠ 0 := by
      intro hz
      have hpos : 0 < n - 1 := by omega
      rw [hz, zero_pow hpos.ne'] at hpow_l
      exact neg_ne_zero.mpr (one_ne_zero (α := ZMod l)) hpow_l.symm
    have hord_dvd2 : orderOf (a : ZMod l) ∣ 2 * (n - 1) := by
      rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hpow_l]; ring
    have hord_ndvd : ¬ orderOf (a : ZMod l) ∣ (n - 1) := by
      rw [orderOf_dvd_iff_pow_eq_one, hpow_l]; exact hneg_ne
    have hord_dvd_l : orderOf (a : ZMod l) ∣ l - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
    have hpow2_dvd : 2 ^ (s + 1) ∣ orderOf (a : ZMod l) := by
      rw [hdecomp] at hord_dvd2 hord_ndvd
      have h2m : 2 * (2 ^ s * d) = 2 ^ (s + 1) * d := by rw [pow_succ]; ring
      rw [h2m] at hord_dvd2
      have hcop : Nat.Coprime (2 ^ (s + 1)) d :=
        (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
          intro h2d; obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := h2d; omega) |>.pow_left _
      have ht_dvd_s : ¬ (orderOf (a : ZMod l) ∣ 2 ^ s * d) := hord_ndvd
      have hfac := Nat.dvd_mul.mp hord_dvd2
      rcases hfac with ⟨u, v, hu, hv, huv⟩
      obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
      have hks : k = s + 1 := by
        by_contra hne
        have hle : k ≤ s := by omega
        exact ht_dvd_s (by rw [← huv]; exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hle) hv)
      rw [← huv, hks]; exact dvd_mul_right _ _
    exact hpow2_dvd.trans hord_dvd_l
  have hprod : ∀ m : ℕ, 0 < m → (∀ l : ℕ, l.Prime → l ∣ m → 2 ^ (s + 1) ∣ l - 1) →
      m % 2 ^ (s + 1) = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hmpos hdiv
      by_cases hm1 : m = 1
      · subst hm1; exact Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))
      · let l := m.minFac
        have hlp : l.Prime := Nat.minFac_prime hm1
        have hlm : l ∣ m := Nat.minFac_dvd m
        have hqpos : 0 < m / l := Nat.div_pos (Nat.le_of_dvd hmpos hlm) hlp.pos
        have hqlt : m / l < m := Nat.div_lt_self hmpos hlp.one_lt
        have hqmod : (m / l) % 2 ^ (s + 1) = 1 :=
          ih (m / l) hqlt hqpos (fun r hr hrm => hdiv r hr (hrm.trans (Nat.div_dvd_of_dvd hlm)))
        have hlmod : l % 2 ^ (s + 1) = 1 := by
          obtain ⟨c, hc⟩ := hdiv l hlp hlm
          have hle : 1 ≤ l := hlp.one_le
          have hl_eq : l = 1 + 2 ^ (s + 1) * c := by omega
          rw [hl_eq, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))]
        rw [← Nat.mul_div_cancel' hlm, Nat.mul_mod, hlmod, hqmod, one_mul,
          Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))]
  have hnmod := hprod n (by omega) hmod_all
  have hdvd_n1 : 2 ^ (s + 1) ∣ n - 1 := by
    have := Nat.div_add_mod n (2 ^ (s + 1))
    rw [hnmod] at this
    exact ⟨n / 2 ^ (s + 1), by omega⟩
  rw [hdecomp, pow_succ] at hdvd_n1
  have h2d : 2 ∣ d := (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num : 0 < 2) s)).mp hdvd_n1
  obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := h2d; omega

/-- Even-input endpoint counterexample: `n = 28, a = 3` (`s = 0, d = 27`). -/
theorem even_endpoint_counterexample :
    ¬ Nat.Prime 28 ∧ 3 ^ 27 % 28 = 27 ∧ strongTestBool 28 0 27 3 = false := by
  decide

/-- Constructive counterexample: strong liars mod `65 = 5 * 13` are not closed under multiplication. -/
theorem strong_liars_not_closed :
    strongTestBool 65 6 1 8 = true ∧
    strongTestBool 65 6 1 18 = true ∧
    strongTestBool 65 6 1 (8 * 18) = false := by
  decide

end Astra.MillerRabin
