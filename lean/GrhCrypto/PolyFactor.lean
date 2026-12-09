import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Algebraic facts behind square-free factorization

In characteristic `p`, the derivative of a `p`-th power vanishes. This is the
algebraic fact behind the square-free extraction step. The second lemma records
the root-induced map used for equal-degree splitting.
-/

namespace GRH.PolyFactor

open Polynomial

/-- Frobenius on polynomials kills the formal derivative. -/
theorem derivative_pow_char {K : Type*} [Field K] {p : ℕ}
    [CharP K p] (f : K[X]) : derivative (f ^ p) = 0 := by
  rw [derivative_pow]
  simp

/-- A root induces an algebra map, hence preserves powers of the generator. -/
theorem adjoinRoot_liftHom_root_pow {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (f : R[X]) (a : K) (h : aeval a f = 0) (n : ℕ) :
    AdjoinRoot.liftHom f a h (AdjoinRoot.root f ^ n) = a ^ n := by
  rw [map_pow (AdjoinRoot.liftHom f a h)]
  congr 1
  exact AdjoinRoot.lift_root h

end GRH.PolyFactor
