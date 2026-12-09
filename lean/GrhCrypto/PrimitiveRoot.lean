import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# The prime-factor criterion for primitive roots in prime fields

For nonzero `g` in `ZMod p`, the criterion tests `g ^ ((p - 1) / l)` for
every prime factor `l` of `p - 1`. This file proves the unconditional
criterion; no GRH bound is assumed or proved.
-/

namespace PrimitiveRoot

/-- Testing every prime factor of `p - 1`, without requiring completeness. -/
def PassesPrimeFactorTest (p g : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ p - 1 →
    ((g : ZMod p) ^ ((p - 1) / l) ≠ 1)

/-- The supplied factors are exactly the distinct prime divisors of `p - 1`. -/
def CompletePrimeFactors (p : ℕ) (s : Finset ℕ) : Prop :=
  (∀ l ∈ s, l.Prime) ∧
    (∀ l : ℕ, l.Prime → (l ∣ p - 1 ↔ l ∈ s))

/-- A generic complete finite-prime-factor set certifies the criterion. -/
theorem passes_prime_factor_test_iff
    {p g : ℕ} [Fact p.Prime] {s : Finset ℕ}
    (hg : (g : ZMod p) ≠ 0) (hcomplete : CompletePrimeFactors p s) :
    (∀ l ∈ s, ((g : ZMod p) ^ ((p - 1) / l) ≠ 1)) ↔
      IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hppos : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  have hp0 : p - 1 ≠ 0 := Nat.ne_of_gt hppos
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (a := (g : ZMod p)) hg
  have horder : orderOf (g : ZMod p) = p - 1 ↔ PassesPrimeFactorTest p g := by
    constructor
    · intro h l hl hld
      have hpos : 0 < (p - 1) / l :=
        Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hld) hl.pos
      have hlt : (p - 1) / l < p - 1 :=
        Nat.div_lt_self (Nat.sub_pos_of_lt hp1) hl.one_lt
      have hprim : IsPrimitiveRoot (g : ZMod p) (p - 1) :=
        h ▸ IsPrimitiveRoot.orderOf (g : ZMod p)
      exact hprim.pow_ne_one_of_pos_of_lt hpos hlt
    · intro h
      exact orderOf_eq_of_pow_and_pow_div_prime hppos hfermat h
  constructor
  · intro htest
    have hpass : PassesPrimeFactorTest p g := by
      intro l hl hld
      exact htest l ((hcomplete.2 l hl).mp hld)
    have ho : orderOf (g : ZMod p) = p - 1 := horder.mpr hpass
    exact ho ▸ IsPrimitiveRoot.orderOf (g : ZMod p)
  · intro hprim l hlmem
    have hl : l.Prime := hcomplete.1 l hlmem
    have hld : l ∣ p - 1 := (hcomplete.2 l hl).mpr hlmem
    exact (horder.mp hprim.eq_orderOf.symm) l hl hld

/-- The same criterion stated for every prime divisor, not a supplied list. -/
theorem passes_prime_factor_test_iff_isPrimitiveRoot
    {p g : ℕ} [Fact p.Prime] (hg : (g : ZMod p) ≠ 0) :
    PassesPrimeFactorTest p g ↔ IsPrimitiveRoot (g : ZMod p) (p - 1) := by
  let s := (p - 1).primeFactors
  have hp0 : p - 1 ≠ 0 :=
    Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hcomplete : CompletePrimeFactors p s := by
    constructor
    · intro l hl
      exact Nat.prime_of_mem_primeFactors hl
    · intro l hl
      constructor
      · intro hld
        exact (Nat.mem_primeFactors_of_ne_zero
          (n := p - 1) (p := l) hp0).mpr ⟨hl, hld⟩
      · intro hmem
        exact Nat.dvd_of_mem_primeFactors hmem
  have h := passes_prime_factor_test_iff hg hcomplete
  constructor
  · intro hpass
    exact h.mp fun l hl => hpass l (Nat.prime_of_mem_primeFactors hl)
      (Nat.dvd_of_mem_primeFactors hl)
  · intro hprim
    intro l hl hld
    exact h.mpr hprim l ((hcomplete.2 l hl).mp hld)

/-- Zero cannot be a primitive root modulo a prime. -/
theorem not_isPrimitiveRoot_zero {p : ℕ} [Fact p.Prime] :
    ¬ IsPrimitiveRoot (0 : ZMod p) (p - 1) := by
  intro h
  have hunit : IsUnit (0 : ZMod p) := h.isUnit (Nat.sub_pos_of_lt
    (Fact.out : p.Prime).one_lt)
  simp at hunit

/-- An explicit root bound, not a GRH assumption, makes the positive scan terminate. -/
theorem exists_bounded_primitive_root {p B : ℕ} [Fact p.Prime]
    (hB : ∃ g : ℕ, 1 ≤ g ∧ g ≤ B ∧ IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ B ∧ IsPrimitiveRoot (g : ZMod p) (p - 1) ∧
      ∀ m : ℕ, 1 ≤ m → m < g → ¬ IsPrimitiveRoot (m : ZMod p) (p - 1) := by
  classical
  let n := Nat.find hB
  refine ⟨n, ?_⟩
  obtain ⟨hn1, hnB, hn⟩ := Nat.find_spec hB
  refine ⟨hn1, hnB, hn, ?_⟩
  intro m hm1 hmn hm
  exact Nat.find_min hB hmn ⟨hm1, le_trans hmn.le hnB, hm⟩

end PrimitiveRoot
