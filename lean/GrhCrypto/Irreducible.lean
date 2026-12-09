import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Core algebraic facts behind irreducibility and field extensions

These unconditional lemmas are deliberately smaller than a formalization of
Rabin's test. The Frobenius statement characterizes the image of Frobenius on
a finite field. Root-induced algebra homomorphisms record the construction
principle used by the root-finding isomorphism in Q10.
-/

namespace GRH.Irreducible

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [CharP K p] [Fact p.Prime]

open Polynomial

/-- Frobenius is bijective on every finite field (hence surjective here). -/
theorem frobenius_surjective :
    Function.Surjective (fun x : K => x ^ p) := by
  exact surjective_frobenius K p

/-- Sending a generator to a root induces an algebra homomorphism. -/
theorem adjoinRoot_liftHom_root {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (f : R[X]) (a : K) (h : aeval a f = 0) :
    AdjoinRoot.liftHom f a h (AdjoinRoot.root f) = a := by
  exact AdjoinRoot.lift_root h

/-- Root-induced homomorphisms preserve addition and multiplication. -/
theorem adjoinRoot_liftHom_preserves {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (f : R[X]) (a : K) (h : aeval a f = 0)
    (u v : AdjoinRoot f) :
    AdjoinRoot.liftHom f a h (u + v) = AdjoinRoot.liftHom f a h u + AdjoinRoot.liftHom f a h v ∧
    AdjoinRoot.liftHom f a h (u * v) = AdjoinRoot.liftHom f a h u * AdjoinRoot.liftHom f a h v := by
  exact ⟨map_add _ _ _, map_mul _ _ _⟩

end GRH.Irreducible
