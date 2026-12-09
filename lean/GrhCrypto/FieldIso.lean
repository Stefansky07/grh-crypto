import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Finite-field isomorphisms

Equal-cardinality finite fields are isomorphic, and a root of an irreducible
polynomial induces the corresponding ring homomorphism from its quotient.
-/

namespace GRH.FieldIso

open Polynomial

/-- Equal-cardinality finite fields are isomorphic, without GRH. -/
noncomputable def ringEquiv_of_card_eq {K L : Type*} [Field K] [Field L]
    [Fintype K] [Fintype L] (h : Fintype.card K = Fintype.card L) : K ≃+* L :=
  FiniteField.ringEquivOfCardEq h

/-- A root of a polynomial induces a homomorphism from its quotient ring. -/
theorem adjoinRoot_liftHom_root {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] (f : R[X]) (a : K) (h : aeval a f = 0) :
    AdjoinRoot.liftHom f a h (AdjoinRoot.root f) = a :=
  AdjoinRoot.lift_root h

end GRH.FieldIso
