import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Exact-order subgroup generators in prime fields

The primitive-root construction is unconditional. The exact-order criterion
needs both `g^d = 1` and the prime-factor tests; the latter alone do not rule
out an order that does not divide `d`.
-/

namespace Subgroup

/-- The candidate passes every prime-factor test for exact order `d`. -/
def PassesOrderTests (p d g : ℕ) : Prop :=
  ∀ l : ℕ, l.Prime → l ∣ d → ((g : ZMod p) ^ (d / l) ≠ 1)

/-- Every nonzero residue in the prime field has finite order. -/
theorem isOfFinOrder_residue {p g : ℕ} [Fact p.Prime]
    (hg : (g : ZMod p) ≠ 0) : IsOfFinOrder (g : ZMod p) := by
  rw [isOfFinOrder_iff_pow_eq_one]
  have hfermat : (g : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (a := (g : ZMod p)) hg
  exact ⟨p - 1, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt, hfermat⟩

/-- `g^d = 1` plus the prime-factor tests suffice for exact order `d`. -/
theorem exact_order_of_pow_and_tests
    {p d g : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hg : (g : ZMod p) ≠ 0)
    (hpow : (g : ZMod p) ^ d = 1)
    (ht : PassesOrderTests p d g) :
    orderOf (g : ZMod p) = d := by
  have hfin := isOfFinOrder_residue hg
  exact orderOf_eq_of_pow_and_pow_div_prime hd hpow ht

/-- A primitive root has order p-1 by uniqueness of primitive-root order. -/
theorem order_eq_of_primitive_root
    {p g : ℕ} [Fact p.Prime]
    (hprim : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    orderOf (g : ZMod p) = p - 1 := hprim.eq_orderOf.symm

/-- Raising a primitive root to `(p-1)/d` gives an element of exact order `d`. -/
theorem orderOf_primitive_root_power
    {p d g : ℕ} [Fact p.Prime] (hd : 0 < d)
    (hdvd : d ∣ p - 1)
    (hprim : IsPrimitiveRoot (g : ZMod p) (p - 1)) :
    orderOf ((g : ZMod p) ^ ((p - 1) / d)) = d := by
  have horder : orderOf (g : ZMod p) = p - 1 := order_eq_of_primitive_root hprim
  calc
    orderOf ((g : ZMod p) ^ ((p - 1) / d)) =
        orderOf ((g : ZMod p) ^ (orderOf (g : ZMod p) / d)) := by rw [horder]
    _ = d := orderOf_pow_orderOf_div (by
      rw [horder]
      exact Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
      (by simpa [horder] using hdvd)

end Subgroup
