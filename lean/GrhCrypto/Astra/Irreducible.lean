import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Q8: Rabin's Irreducibility Criterion over Finite Fields
Formalizes Astra's proof (`blog/astra_showcase/proofs/q08_irreducible.md`):
- `dvd_frobeniusPoly_iff_natDegree_dvd`: irreducible `g ∣ X^(q^t) - X ↔ g.natDegree ∣ t`.
- `squarefree_frobeniusPoly`: `X^(q^t) - X` is squarefree for `t ≥ 1`.
- `rabin_irreducible_iff`: complete Rabin irreducibility criterion.
-/

namespace Astra.Irreducible

open Polynomial FiniteField

variable {K : Type*} [Field K] [Fintype K]

/-- The Frobenius polynomial `H_t = X^(|K|^t) - X` over a finite field `K`. -/
noncomputable def frobeniusPoly (K : Type*) [Field K] [Fintype K] (t : ℕ) : K[X] :=
  X ^ (Fintype.card K ^ t) - X

/-- An irreducible polynomial `g` divides `X^(|K|^t) - X` iff `deg(g) ∣ t`. -/
theorem dvd_frobeniusPoly_iff_natDegree_dvd {g : K[X]} (hg : Irreducible g) (t : ℕ) :
    g ∣ frobeniusPoly K t ↔ g.natDegree ∣ t := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  let L := AdjoinRoot g
  let pb := AdjoinRoot.powerBasis hg.ne_zero
  have hfin : Module.finrank K L = g.natDegree := by
    simpa [L, pb, AdjoinRoot.powerBasis_dim] using pb.finrank
  haveI : Module.Finite K L := pb.finite
  haveI : Finite L := Module.finite_of_finite K
  have hroot : g ∣ frobeniusPoly K t ↔
      (frobeniusAlgHom K L ^ t) (AdjoinRoot.root g) = AdjoinRoot.root g := by
    rw [frobeniusPoly, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X,
      sub_eq_zero, AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]
  have hext : (frobeniusAlgHom K L ^ t) (AdjoinRoot.root g) = AdjoinRoot.root g ↔
      frobeniusAlgHom K L ^ t = 1 := by
    constructor
    · intro h
      exact AdjoinRoot.algHom_ext h
    · intro h
      exact DFunLike.congr_fun h (AdjoinRoot.root g)
  rw [hroot, hext, ← orderOf_dvd_iff_pow_eq_one, orderOf_frobeniusAlgHom K L, hfin]

/-- For `t ≥ 1`, `X^(|K|^t) - X` has derivative `-1`, hence is separable and squarefree. -/
theorem squarefree_frobeniusPoly {t : ℕ} (ht : 1 ≤ t) :
    Squarefree (frobeniusPoly K t) := by
  obtain ⟨n, _, hcard⟩ := FiniteField.card K (ringChar K)
  have hchar : ((Fintype.card K ^ t : ℕ) : K) = 0 := by
    have hp0 : ((ringChar K : ℕ) : K) = 0 := CharP.cast_eq_zero K (ringChar K)
    rw [hcard, ← pow_mul, Nat.cast_pow, hp0, zero_pow (Nat.mul_pos n.pos (by omega)).ne']
  have hderiv : derivative (frobeniusPoly K t) = -1 := by
    rw [frobeniusPoly, derivative_sub, derivative_X_pow, derivative_X, hchar, C_0, zero_mul, zero_sub]
  have hsep : (frobeniusPoly K t).Separable := by
    refine ⟨0, -1, ?_⟩
    rw [hderiv]
    ring
  exact hsep.squarefree

/-- Rabin's irreducibility criterion for positive-degree polynomials over `K`. -/
theorem rabin_irreducible_iff {f : K[X]} (hf : 1 ≤ f.natDegree) :
    Irreducible f ↔
      f ∣ frobeniusPoly K f.natDegree ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ f.natDegree →
        IsCoprime f (frobeniusPoly K (f.natDegree / ℓ)) := by
  constructor
  · intro hirr
    refine ⟨(dvd_frobeniusPoly_iff_natDegree_dvd hirr f.natDegree).mpr dvd_rfl, ?_⟩
    intro ℓ hℓ hℓd
    rw [hirr.coprime_iff_not_dvd, dvd_frobeniusPoly_iff_natDegree_dvd hirr]
    intro hdvd
    have hpos : 0 < f.natDegree / ℓ := Nat.div_pos (Nat.le_of_dvd (by omega) hℓd) hℓ.pos
    have hlt : f.natDegree / ℓ < f.natDegree := Nat.div_lt_self (by omega) hℓ.one_lt
    exact (Nat.le_of_dvd hpos hdvd).not_lt hlt
  · rintro ⟨hdvdn, hcop⟩
    have hf0 : f ≠ 0 := fun h => by simp [h] at hf
    have hnu : ¬ IsUnit f := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨g, hgirr, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
    have he_dvd : g.natDegree ∣ f.natDegree :=
      (dvd_frobeniusPoly_iff_natDegree_dvd hgirr f.natDegree).mp (hgf.trans hdvdn)
    have hgpos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 =>
      hgirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hgirr.ne_zero, h0]; rfl))
    have he_eq : g.natDegree = f.natDegree := by
      by_contra hne
      have hlt : g.natDegree < f.natDegree :=
        lt_of_le_of_ne (Nat.le_of_dvd (by omega) he_dvd) hne
      have hqgt : 1 < f.natDegree / g.natDegree := by
        obtain ⟨q, hq⟩ := he_dvd
        have hq1 : 1 < q := by nlinarith
        rwa [hq, Nat.mul_div_cancel_left _ hgpos]
      let ℓ := (f.natDegree / g.natDegree).minFac
      have hℓp : ℓ.Prime := Nat.minFac_prime hqgt.ne'
      have hℓq : ℓ ∣ f.natDegree / g.natDegree := Nat.minFac_dvd _
      have hℓn : ℓ ∣ f.natDegree := hℓq.trans (Nat.div_dvd_of_dvd he_dvd)
      have hed : g.natDegree ∣ f.natDegree / ℓ := by
        obtain ⟨k, hk⟩ := hℓq
        have hmul : f.natDegree = g.natDegree * (ℓ * k) := by
          rw [← hk, Nat.mul_div_cancel' he_dvd]
        refine ⟨k, ?_⟩
        rw [hmul, show g.natDegree * (ℓ * k) = g.natDegree * k * ℓ by ring,
          Nat.mul_div_cancel _ hℓp.pos]
      have hgH : g ∣ frobeniusPoly K (f.natDegree / ℓ) :=
        (dvd_frobeniusPoly_iff_natDegree_dvd hgirr _).mpr hed
      exact hgirr.not_isUnit ((hcop ℓ hℓp hℓn).isUnit_of_dvd' hgf hgH)
    obtain ⟨h, rfl⟩ := hgf
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hf0
    have hhdeg : h.natDegree = 0 := by
      have := Polynomial.natDegree_mul hgirr.ne_zero hh0; omega
    have hhu : IsUnit h := Polynomial.isUnit_iff_degree_eq_zero.mpr
      (by rw [Polynomial.degree_eq_natDegree hh0, hhdeg]; rfl)
    exact (associated_mul_unit_right g h hhu).irreducible_iff.mp hgirr

end Astra.Irreducible
