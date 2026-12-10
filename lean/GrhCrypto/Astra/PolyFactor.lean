import GrhCrypto.Astra.Irreducible
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic

/-!
# Q7: Core Algebraic Theorems for Finite-Field Polynomial Factorization (SFF, DDF, EDF)
Formalizes Astra's proof (`blog/astra_showcase/proofs/q07_poly_factor.md`):
- `sff_iff_isCoprime_derivative`: over a finite field, `Squarefree f ↔ IsCoprime f (derivative f)`.
- `ddf_exact_degree_of_no_smaller`: once factors of degree `< d` are removed, an irreducible
  factor `g ∣ f` divides `X^(q^d) - X` iff `g.natDegree = d`.
- `odd_finite_field_euler_sq`: in any finite field of odd order `Q`, nonzero `x` is a square
  iff `x ^ ((Q - 1) / 2) = 1`.
- `cantor_zassenhaus_split`: if `a` maps to a nonzero square mod `g₁` and a nonsquare mod `g₂`,
  then `gcd h (a ^ ((q^d - 1)/2) - 1)` is divisible by `g₁` and not by `g₂` (hence a proper
  nontrivial factor of `h`).
-/

namespace Astra.PolyFactor

open Polynomial FiniteField Astra.Irreducible

variable {K : Type*} [Field K] [Fintype K]

/-- Theorem 1 (SFF): Over any finite field, `f` is squarefree iff `IsCoprime f f'`. -/
theorem sff_iff_isCoprime_derivative (f : K[X]) :
    Squarefree f ↔ IsCoprime f (derivative f) := by
  exact (PerfectField.separable_iff_squarefree (g := f)).symm

/-- Theorem 2 (DDF): Once all irreducible factors of degree `< d` are stripped from `f`,
an irreducible divisor `g` of `f` divides `X^(q^d) - X` iff `g.natDegree = d`. -/
theorem ddf_exact_degree_of_no_smaller {f g : K[X]} {d : ℕ} (hd : 1 ≤ d)
    (hg : Irreducible g) (hgf : g ∣ f)
    (hmin : ∀ r : K[X], Irreducible r → r ∣ f → d ≤ r.natDegree) :
    g ∣ frobeniusPoly K d ↔ g.natDegree = d := by
  rw [dvd_frobeniusPoly_iff_natDegree_dvd hg d]
  constructor
  · intro hdvd
    exact le_antisymm (Nat.le_of_dvd (by omega) hdvd) (hmin g hg hgf)
  · intro heq
    rw [heq]

/-- Euler's criterion in any finite field `L` of odd cardinality `Q`. -/
theorem odd_finite_field_euler_sq {L : Type*} [Field L] [Fintype L]
    (hodd : Odd (Fintype.card L)) {x : L} (hx : x ≠ 0) :
    x ^ ((Fintype.card L - 1) / 2) = 1 ↔ IsSquare x := by
  classical
  have hcard2 : 2 ∣ Fintype.card L - 1 := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  have hmul : 2 * ((Fintype.card L - 1) / 2) = Fintype.card L - 1 :=
    Nat.mul_div_cancel' hcard2
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Lˣ)
  let x' : Lˣ := Units.mk0 x hx
  have hxmem : x' ∈ Subgroup.zpowers u := hu x'
  rw [Subgroup.mem_zpowers_iff] at hxmem
  obtain ⟨k, hk⟩ := hxmem
  have hord : orderOf u = Fintype.card L - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, Fintype.card_units]
  have hne1 : u ^ ((Fintype.card L - 1) / 2) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hd
    have hpos : 0 < (Fintype.card L - 1) / 2 := by
      have hgt : 1 < Fintype.card L := Fintype.one_lt_card
      obtain ⟨m, hm⟩ := hodd; omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  constructor
  · intro hpow
    have hpow' : x' ^ ((Fintype.card L - 1) / 2) = 1 := by
      apply Units.ext; simpa [x'] using hpow
    rw [← hk, ← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord] at hpow'
    have h2k : (2 : ℤ) ∣ k := by
      obtain ⟨t, ht⟩ := hpow'
      have hmulZ : (2 : ℤ) * ((Fintype.card L - 1) / 2 : ℕ) = (Fintype.card L - 1 : ℕ) := by
        exact_mod_cast hmul
      have hposZ : (0 : ℤ) < ((Fintype.card L - 1) / 2 : ℕ) := by
        apply Nat.cast_pos.mpr
        have hgt : 1 < Fintype.card L := Fintype.one_lt_card
        obtain ⟨m, hm⟩ := hodd; omega
      refine ⟨t, ?_⟩
      rw [← hmulZ] at ht
      exact mul_right_cancel₀ hposZ.ne' (by linarith)
    obtain ⟨j, rfl⟩ := h2k
    refine ⟨(u ^ j : Lˣ), ?_⟩
    have hx'' : (x' : L) = ((u ^ j : Lˣ) : L) * ((u ^ j : Lˣ) : L) := by
      rw [← Units.val_mul, ← zpow_add, ← two_mul, hk]
    simpa [x'] using hx''
  · rintro ⟨y, rfl⟩
    have hy : y ≠ 0 := by intro h; simp [h] at hx
    calc (y * y) ^ ((Fintype.card L - 1) / 2)
        = (y ^ 2) ^ ((Fintype.card L - 1) / 2) := by rw [sq]
      _ = y ^ (2 * ((Fintype.card L - 1) / 2)) := by rw [← pow_mul]
      _ = y ^ (Fintype.card L - 1) := by rw [hmul]
      _ = 1 := FiniteField.pow_card_sub_one_eq_one y hy

/-- Theorem 3 (Cantor–Zassenhaus EDF splitting): over odd-order `K`, if `a` maps to a nonzero
square in `K[X]/(g₁)` and a nonzero nonsquare in `K[X]/(g₂)` (with `deg g₁ = deg g₂ = d`),
then `gcd h (a ^ ((|K|^d - 1)/2) - 1)` is a proper nontrivial factor of `h`. -/
theorem cantor_zassenhaus_split [DecidableEq K] {h g₁ g₂ a : K[X]} {d : ℕ}
    (hodd : Odd (Fintype.card K))
    (hg₁ : Irreducible g₁) (hg₂ : Irreducible g₂)
    (hd₁ : g₁.natDegree = d) (hd₂ : g₂.natDegree = d)
    (h₁ : g₁ ∣ h) (h₂ : g₂ ∣ h)
    (ha₁ : AdjoinRoot.mk g₁ a ≠ 0) (ha₂ : AdjoinRoot.mk g₂ a ≠ 0)
    (hsq₁ : IsSquare (AdjoinRoot.mk g₁ a)) (hnsq₂ : ¬ IsSquare (AdjoinRoot.mk g₂ a)) :
    let E := (Fintype.card K ^ d - 1) / 2
    let s := EuclideanDomain.gcd h (a ^ E - 1)
    g₁ ∣ s ∧ ¬ (g₂ ∣ s) ∧ ¬ IsUnit s ∧ ¬ Associated s h := by
  intro E s
  letI : Fact (Irreducible g₁) := ⟨hg₁⟩
  letI : Fact (Irreducible g₂) := ⟨hg₂⟩
  haveI : Module.Finite K (AdjoinRoot g₁) := (AdjoinRoot.powerBasis hg₁.ne_zero).finite
  haveI : Module.Finite K (AdjoinRoot g₂) := (AdjoinRoot.powerBasis hg₂.ne_zero).finite
  haveI : Finite (AdjoinRoot g₁) := Module.finite_of_finite K
  haveI : Finite (AdjoinRoot g₂) := Module.finite_of_finite K
  haveI : Fintype (AdjoinRoot g₁) := Fintype.ofFinite _
  haveI : Fintype (AdjoinRoot g₂) := Fintype.ofFinite _
  have hc₁ : Fintype.card (AdjoinRoot g₁) = Fintype.card K ^ d := by
    have hfin : Module.finrank K (AdjoinRoot g₁) = d := by
      rw [← hd₁]; simpa [AdjoinRoot.powerBasis_dim] using (AdjoinRoot.powerBasis hg₁.ne_zero).finrank
    rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot g₁), hfin]
  have hc₂ : Fintype.card (AdjoinRoot g₂) = Fintype.card K ^ d := by
    have hfin : Module.finrank K (AdjoinRoot g₂) = d := by
      rw [← hd₂]; simpa [AdjoinRoot.powerBasis_dim] using (AdjoinRoot.powerBasis hg₂.ne_zero).finrank
    rw [Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot g₂), hfin]
  have hodd₁ : Odd (Fintype.card (AdjoinRoot g₁)) := hc₁ ▸ hodd.pow
  have hodd₂ : Odd (Fintype.card (AdjoinRoot g₂)) := hc₂ ▸ hodd.pow
  have hpow₁ : (AdjoinRoot.mk g₁ a) ^ E = 1 := by
    have := (odd_finite_field_euler_sq hodd₁ ha₁).mpr hsq₁
    simpa [E, hc₁] using this
  have hpow₂ : (AdjoinRoot.mk g₂ a) ^ E ≠ 1 := by
    intro hp
    exact hnsq₂ ((odd_finite_field_euler_sq hodd₂ ha₂).mp (by simpa [E, hc₂] using hp))
  have hdvd₁ : g₁ ∣ a ^ E - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, sub_eq_zero]
    exact hpow₁
  have hndvd₂ : ¬ (g₂ ∣ a ^ E - 1) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, sub_eq_zero]
    exact hpow₂
  have hg₁s : g₁ ∣ s := EuclideanDomain.dvd_gcd h₁ hdvd₁
  have hg₂s : ¬ (g₂ ∣ s) := fun hdiv => hndvd₂ (hdiv.trans (EuclideanDomain.gcd_dvd_right _ _))
  refine ⟨hg₁s, hg₂s, fun hu => hg₁.not_isUnit (isUnit_of_dvd_unit hg₁s hu), ?_⟩
  rintro ⟨u, hu⟩
  exact hg₂s (u.isUnit.dvd_mul_right.mp (hu ▸ h₂))

end Astra.PolyFactor
