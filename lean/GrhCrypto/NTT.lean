import Mathlib.RingTheory.IntegralDomain
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Exact-order roots of unity for NTT primes
A primitive root of F_p^times exists unconditionally. Raising it to (p-1)/n
produces a root of exact order n when n divides p-1.
-/

namespace NTT

/-- Existence of a primitive root modulo a prime. -/
theorem exists_primitive_root (p : ℕ) (hp : p.Prime) :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
    ← Nat.prime_iff_card_units]

/-- A primitive root raised to (p-1)/n has exact order n. -/
theorem primitive_root_power_order {p n : ℕ} (hp : p.Prime)
    (hdvd : n ∣ p - 1) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) :
    orderOf (g ^ ((p - 1) / n)) = n := by
  calc
    orderOf (g ^ ((p - 1) / n)) = orderOf (g ^ (orderOf g / n)) := by rw [hg]
    _ = n := orderOf_pow_orderOf_div
      (by rw [hg]; exact Nat.sub_ne_zero_of_lt hp.one_lt)
      (by simpa [hg] using hdvd)

/-- The power is primitive as an n-th root of unity. -/
theorem isPrimitiveRoot_power {p n : ℕ} (hp : p.Prime)
    (hdvd : n ∣ p - 1) (g : (ZMod p)ˣ)
    (hg : orderOf g = p - 1) :
    IsPrimitiveRoot (g ^ ((p - 1) / n) : ZMod p) n := by
  have h : orderOf ((g : ZMod p) ^ ((p - 1) / n)) = n := by
    simpa only [map_pow] using
      (orderOf_injective (Units.coeHom (ZMod p)) Units.ext
        (g ^ ((p - 1) / n))).trans (primitive_root_power_order hp hdvd g hg)
  nth_rw 2 [← h]
  exact IsPrimitiveRoot.orderOf (ζ := (g : ZMod p) ^ ((p - 1) / n))

/-- Exact-order-n roots exist whenever n divides p-1. -/
theorem exists_exact_order_root {p n : ℕ} (hp : p.Prime)
    (hdvd : n ∣ p - 1) :
    ∃ ζ : ZMod p, orderOf ζ = n := by
  obtain ⟨g, hg⟩ := exists_primitive_root p hp
  refine ⟨(g : ZMod p) ^ ((p - 1) / n), ?_⟩
  simpa only [map_pow] using
    (orderOf_injective (Units.coeHom (ZMod p)) Units.ext
      (g ^ ((p - 1) / n))).trans (primitive_root_power_order hp hdvd g hg)

end NTT
