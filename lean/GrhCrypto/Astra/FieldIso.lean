import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Q10: Explicit Paired-Root Isomorphisms Between Finite Fields
Formalizes Astra's proof (`blog/astra_showcase/proofs/q10_field_iso.md`):
- `pairedAlgEquiv`: explicit `K`-algebra isomorphism `AdjoinRoot f ≃ₐ[K] AdjoinRoot g`
  from paired roots `α` (root of `f`) and `β` (root of `g`) with `Φ_α(β) = root g`,
  proving BOTH `Φ ∘ Ψ = id` and `Ψ ∘ Φ = id`.
- `exists_unique_paired_root`: given any root `α` of `f` in `AdjoinRoot g`, there exists
  a unique paired root `β` of `g` in `AdjoinRoot f`.
- `unpaired_roots_not_inverse`: explicit counterexample in `F_2[t]/(t^2+t+1)`.
-/

namespace Astra.FieldIso

open Polynomial

variable {K : Type*} [Field K]

/-- Explicit K-algebra isomorphism from paired roots `α ∈ AdjoinRoot g` and `β ∈ AdjoinRoot f`.
Checking `Φ_α(β) = root g` in ONE direction suffices for BOTH compositions to be identity. -/
noncomputable def pairedAlgEquiv {f g : K[X]} (hf : Irreducible f) (hg : Irreducible g)
    (α : AdjoinRoot g) (hα : aeval α f = 0)
    (β : AdjoinRoot f) (hβ : aeval β g = 0)
    (hpair : AdjoinRoot.liftHom f α hα β = AdjoinRoot.root g) :
    AdjoinRoot f ≃ₐ[K] AdjoinRoot g := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Fact (Irreducible g) := ⟨hg⟩
  let Φ : AdjoinRoot f →ₐ[K] AdjoinRoot g := AdjoinRoot.liftHom f α hα
  let Ψ : AdjoinRoot g →ₐ[K] AdjoinRoot f := AdjoinRoot.liftHom g β hβ
  have hcomp_r : Φ.comp Ψ = AlgHom.id K (AdjoinRoot g) := by
    apply AdjoinRoot.algHom_ext
    simp [Φ, Ψ, hpair]
  have hright : ∀ b, Φ (Ψ b) = b := fun b => DFunLike.congr_fun hcomp_r b
  have hleft : ∀ a, Ψ (Φ a) = a := fun a =>
    Φ.injective (show Φ (Ψ (Φ a)) = Φ a from hright (Φ a))
  exact AlgEquiv.ofAlgHom Φ Ψ hcomp_r (AlgHom.ext hleft)

theorem pairedAlgEquiv_apply_root {f g : K[X]} (hf : Irreducible f) (hg : Irreducible g)
    (α : AdjoinRoot g) (hα : aeval α f = 0)
    (β : AdjoinRoot f) (hβ : aeval β g = 0)
    (hpair : AdjoinRoot.liftHom f α hα β = AdjoinRoot.root g) :
    pairedAlgEquiv hf hg α hα β hβ hpair (AdjoinRoot.root f) = α := by
  simp [pairedAlgEquiv]

theorem pairedAlgEquiv_symm_apply_root {f g : K[X]} (hf : Irreducible f) (hg : Irreducible g)
    (α : AdjoinRoot g) (hα : aeval α f = 0)
    (β : AdjoinRoot f) (hβ : aeval β g = 0)
    (hpair : AdjoinRoot.liftHom f α hα β = AdjoinRoot.root g) :
    (pairedAlgEquiv hf hg α hα β hβ hpair).symm (AdjoinRoot.root g) = β := by
  simp [pairedAlgEquiv]

/-- For equal-degree irreducibles over a finite field, any root `α` of `f` in `AdjoinRoot g`
induces a bijective `K`-algebra map and therefore has a UNIQUE paired inverse root `β`. -/
theorem exists_unique_paired_root [Fintype K] {f g : K[X]}
    (hf : Irreducible f) (hg : Irreducible g) (hdeg : f.natDegree = g.natDegree)
    (α : AdjoinRoot g) (hα : aeval α f = 0) :
    ∃! β : AdjoinRoot f, aeval β g = 0 ∧ AdjoinRoot.liftHom f α hα β = AdjoinRoot.root g := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI : Fact (Irreducible g) := ⟨hg⟩
  let Φ : AdjoinRoot f →ₐ[K] AdjoinRoot g := AdjoinRoot.liftHom f α hα
  have hfinA : Module.finrank K (AdjoinRoot f) = f.natDegree := by
    simpa [AdjoinRoot.powerBasis_dim] using (AdjoinRoot.powerBasis hf.ne_zero).finrank
  have hfinB : Module.finrank K (AdjoinRoot g) = g.natDegree := by
    simpa [AdjoinRoot.powerBasis_dim] using (AdjoinRoot.powerBasis hg.ne_zero).finrank
  haveI : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis hf.ne_zero).finite
  haveI : Module.Finite K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Φ.toLinearMap) (by rw [hfinA, hfinB, hdeg])).mp Φ.injective
  obtain ⟨β, hβpair⟩ := hsurj (AdjoinRoot.root g)
  have hβroot : aeval β g = 0 := by
    apply Φ.injective
    show Φ (aeval β g) = Φ 0
    rw [map_zero, ← aeval_algHom_apply Φ β g, hβpair, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  refine ⟨β, ⟨hβroot, hβpair⟩, ?_⟩
  rintro β' ⟨_, hβ'pair⟩
  exact Φ.injective (hβ'pair.trans hβpair.symm)

/-- Counterexample showing why root pairing is necessary: in `F_2[t]/(t^2+t+1)`,
`t` and `t^2` are both roots, so `id` and Frobenius do not compose to identity. -/
theorem unpaired_roots_counterexample :
    let f : (ZMod 2)[X] := X ^ 2 + X + 1
    let t : AdjoinRoot f := AdjoinRoot.root f
    aeval t f = 0 ∧ aeval (t ^ 2) f = 0 ∧ t ^ 2 ≠ t := by
  intro f t
  have ht0 : t ^ 2 + t + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root f
    simpa [f, t, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] using h
  have h1 : aeval t f = 0 := by
    simp [f, t, map_add, map_pow, ht0]
  have hchar : (2 : AdjoinRoot f) = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    have hmap : AdjoinRoot.of f (2 : ZMod 2) = (2 : AdjoinRoot f) := map_ofNat (AdjoinRoot.of f) 2
    rw [← hmap, h2, map_zero]
  have h2 : aeval (t ^ 2) f = 0 := by
    have hsq : (t ^ 2) ^ 2 + t ^ 2 + 1 = (t ^ 2 + t + 1) ^ 2 - 2 * (t ^ 3 + t ^ 2 + t) := by ring
    simp only [f, map_add, map_pow, aeval_X, map_one]
    rw [hsq, ht0, hchar]
    ring
  refine ⟨h1, h2, ?_⟩
  intro heq
  have h10 : (1 : AdjoinRoot f) = 0 := by
    calc (1 : AdjoinRoot f) = (t ^ 2 + t + 1) - 2 * t + (t - t ^ 2) := by ring
      _ = 0 - 0 * t + (t - t) := by rw [ht0, hchar, heq]
      _ = 0 := by ring
  have hfd : f.natDegree = 2 := by
    have : f = X ^ 2 + (X + 1) := by ring
    rw [this]; compute_degree!
  have hnt : Nontrivial (AdjoinRoot f) := by
    have hfne : ¬ IsUnit f := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    exact Ideal.Quotient.nontrivial (Ideal.span_singleton_ne_top hfne)
  exact one_ne_zero h10

end Astra.FieldIso
