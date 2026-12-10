import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Q6: NTT Inversion, Cyclic Convolution, and Negacyclic Convolution
Formalizes Astra's proof (`blog/astra_showcase/proofs/q06_ntt.md`):
- `ortho_sum`: character orthogonality `∑ k : Fin N, ω^(t * k) = if N ∣ t then N else 0`.
- `intt_ntt` & `ntt_intt`: exact left and right inversion `U_ω ∘ T_ω = id`, `T_ω ∘ U_ω = id`.
- `ntt_cyclicConv`: convolution theorem `T_ω (a * b) = (T_ω a) · (T_ω b)`.
- `negacyclic_twist_eq_fold`: for primitive `2m`-th root `ψ` with `ω = ψ^2`,
  `ψ^(-i) * U_ω(T_ω(ã) · T_ω(b̃))_i = c_i - c_{i+m}`, proving both negacyclic algorithms agree.
-/

namespace Astra.NTT

open Finset BigOperators

variable {K : Type*} [Field K]

/-- Forward NTT (negative-exponent convention matching `ntt/transforms.py`). -/
def ntt {N : ℕ} (ω : K) (a : Fin N → K) (k : Fin N) : K :=
  ∑ j : Fin N, a j * (ω ^ (j.1 * k.1))⁻¹

/-- Inverse NTT. -/
def intt {N : ℕ} (ω : K) (A : Fin N → K) (i : Fin N) : K :=
  (N : K)⁻¹ * ∑ k : Fin N, A k * ω ^ (i.1 * k.1)

/-- Cyclic convolution of length `N`. -/
def cyclicConv {N : ℕ} [NeZero N] (a b : Fin N → K) (i : Fin N) : K :=
  ∑ j : Fin N, a j * b ⟨(i.1 + N - j.1) % N, Nat.mod_lt _ (NeZero.pos N)⟩

/-- Orthogonality of powers of a primitive `N`-th root of unity. -/
theorem ortho_sum {N : ℕ} {ω : K} (hω : IsPrimitiveRoot ω N) (hN : 0 < N) (t : ℤ) :
    ∑ k : Fin N, (ω ^ t) ^ k.1 = if (N : ℤ) ∣ t then (N : K) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have hz : ω ^ ((N : ℤ) * q) = 1 := by
      rw [zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    simp [hz]
  · have hz1 : ω ^ t ≠ 1 := by
      intro h1
      exact hd (hω.zpow_eq_one_iff_dvd t |>.mp h1)
    have hzN : (ω ^ t) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    have hgeom : (∑ k ∈ range N, (ω ^ t) ^ k) * (ω ^ t - 1) = (ω ^ t) ^ N - 1 :=
      geom_sum_mul (ω ^ t) N
    have hsum : ∑ k : Fin N, (ω ^ t) ^ k.1 = ∑ k ∈ range N, (ω ^ t) ^ k :=
      Fin.sum_univ_eq_sum_range (fun k => (ω ^ t) ^ k) N
    rw [hsum]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hz1)
    rw [hgeom, hzN, sub_self, zero_mul]

/-- Theorem 1a: `U_ω (T_ω a) = a`. -/
theorem intt_ntt {N : ℕ} {ω : K} (hω : IsPrimitiveRoot ω N) (hN : 0 < N)
    (hN0 : (N : K) ≠ 0) (a : Fin N → K) (i : Fin N) :
    intt ω (ntt ω a) i = a i := by
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  unfold intt ntt
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  have hterm : ∀ j : Fin N,
      ∑ k : Fin N, a j * ((ω ^ (j.1 * k.1))⁻¹ * ω ^ (i.1 * k.1)) =
        a j * (if j = i then (N : K) else 0) := by
    intro j
    rw [← mul_sum]
    congr 1
    have hpow : ∀ k : Fin N,
        (ω ^ (j.1 * k.1))⁻¹ * ω ^ (i.1 * k.1) = (ω ^ ((i.1 : ℤ) - (j.1 : ℤ))) ^ k.1 := by
      intro k
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hω0, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [ortho_sum hω hN ((i.1 : ℤ) - (j.1 : ℤ))]
    have hiff : (N : ℤ) ∣ ((i.1 : ℤ) - (j.1 : ℤ)) ↔ j = i := by
      constructor
      · intro hd
        have h0i : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg _
        have h0j : (0 : ℤ) ≤ j.1 := Nat.cast_nonneg _
        have hlt1 : (i.1 : ℤ) < N := Nat.cast_lt.mpr i.2
        have hlt2 : (j.1 : ℤ) < N := Nat.cast_lt.mpr j.2
        obtain ⟨q, hq⟩ := hd
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        ext; omega
      · rintro rfl; simp
    simp [hiff]
  simp_rw [hterm, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  field_simp [hN0]

/-- Theorem 1b: `T_ω (U_ω A) = A`. -/
theorem ntt_intt {N : ℕ} {ω : K} (hω : IsPrimitiveRoot ω N) (hN : 0 < N)
    (hN0 : (N : K) ≠ 0) (A : Fin N → K) (k : Fin N) :
    ntt ω (intt ω A) k = A k := by
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  unfold ntt intt
  simp_rw [mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have hterm : ∀ h : Fin N,
      ∑ j : Fin N, A h * (ω ^ (j.1 * h.1) * (ω ^ (j.1 * k.1))⁻¹) =
        A h * (if h = k then (N : K) else 0) := by
    intro h
    rw [← mul_sum]
    congr 1
    have hpow : ∀ j : Fin N,
        ω ^ (j.1 * h.1) * (ω ^ (j.1 * k.1))⁻¹ = (ω ^ ((h.1 : ℤ) - (k.1 : ℤ))) ^ j.1 := by
      intro j
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hω0, ← zpow_natCast, ← zpow_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [ortho_sum hω hN ((h.1 : ℤ) - (k.1 : ℤ))]
    have hiff : (N : ℤ) ∣ ((h.1 : ℤ) - (k.1 : ℤ)) ↔ h = k := by
      constructor
      · intro hd
        have h0h : (0 : ℤ) ≤ h.1 := Nat.cast_nonneg _
        have h0k : (0 : ℤ) ≤ k.1 := Nat.cast_nonneg _
        have hlt1 : (h.1 : ℤ) < N := Nat.cast_lt.mpr h.2
        have hlt2 : (k.1 : ℤ) < N := Nat.cast_lt.mpr k.2
        obtain ⟨q, hq⟩ := hd
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        ext; omega
      · rintro rfl; simp
    simp [hiff]
  simp_rw [mul_assoc, hterm, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  field_simp [hN0]

/-- Theorem 1c: Cyclic convolution theorem `T_ω (a * b)_k = (T_ω a)_k * (T_ω b)_k`. -/
theorem ntt_cyclicConv {N : ℕ} [NeZero N] {ω : K} (hω : IsPrimitiveRoot ω N)
    (a b : Fin N → K) (k : Fin N) :
    ntt ω (cyclicConv a b) k = ntt ω a k * ntt ω b k := by
  have hN : 0 < N := NeZero.pos N
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  unfold ntt cyclicConv
  rw [sum_mul]
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let e : Fin N ≃ Fin N :=
    { toFun := fun i => ⟨(i.1 + N - j.1) % N, Nat.mod_lt _ hN⟩
      invFun := fun l => ⟨(l.1 + j.1) % N, Nat.mod_lt _ hN⟩
      left_inv := fun i => by
        ext; dsimp
        have h1 : (i.1 + N - j.1) % N + j.1 ≡ i.1 + N [MOD N] := by
          have : (i.1 + N - j.1) % N ≡ i.1 + N - j.1 [MOD N] := Nat.mod_modEq _ _
          have hadd := this.add_right j.1
          rwa [Nat.sub_add_cancel (by omega)] at hadd
        rw [Nat.ModEq] at h1
        simpa [Nat.add_mod_right, Nat.mod_eq_of_lt i.2] using h1
      right_inv := fun l => by
        ext; dsimp
        have h1 : (l.1 + j.1) % N + N - j.1 ≡ l.1 [MOD N] := by
          have hsub : l.1 + j.1 ≤ (l.1 + j.1) % N + N := by
            have := Nat.div_add_mod (l.1 + j.1) N
            have : (l.1 + j.1) / N ≤ 1 := by
              rw [Nat.div_le_iff_le_mul_add_pred hN]; omega
            nlinarith
          have hmod : ((l.1 + j.1) % N + N - j.1) + j.1 = (l.1 + j.1) % N + N :=
            Nat.sub_add_cancel (by omega)
          have : (l.1 + j.1) % N + N ≡ l.1 + j.1 [MOD N] := by
            rw [Nat.ModEq, Nat.add_mod_right, Nat.mod_mod]
          rw [← hmod] at this
          exact Nat.ModEq.add_right_cancel' j.1 this
        rw [Nat.ModEq] at h1
        simpa [Nat.mod_eq_of_lt l.2] using h1 }
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  have hmod : i.1 ≡ j.1 + (e i).1 [MOD N] := by
    have hv := congrArg Fin.val (e.left_inv i)
    dsimp [e] at hv
    rw [Nat.ModEq, Nat.add_comm, Nat.mod_eq_of_lt i.2]
    exact hv.symm
  have hpow : (ω ^ (i.1 * k.1))⁻¹ = (ω ^ (j.1 * k.1))⁻¹ * (ω ^ ((e i).1 * k.1))⁻¹ := by
    rw [← mul_inv, ← pow_add, ← add_mul]
    congr 1
    have hm : (i.1 * k.1) % N = ((j.1 + (e i).1) * k.1) % N := hmod.mul_right k.1
    rw [← Nat.div_add_mod (i.1 * k.1) N, pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul,
      ← Nat.div_add_mod ((j.1 + (e i).1) * k.1) N, pow_add, pow_mul, hω.pow_eq_one, one_pow,
      one_mul, hm]
  change a j * b (e i) * (ω ^ (i.1 * k.1))⁻¹ =
    a j * (ω ^ (j.1 * k.1))⁻¹ * (b (e i) * (ω ^ ((e i).1 * k.1))⁻¹)
  rw [hpow]; ring

/-- Ordinary polynomial product coefficient `c_t` for degree-`< m` inputs `a, b`. -/
def linConv {m : ℕ} (a b : Fin m → K) (t : ℕ) : K :=
  ∑ j : Fin m, ∑ l : Fin m, if j.1 + l.1 = t then a j * b l else 0

/-- Theorem 2 (Negacyclic convolution): for primitive `2m`-th root `ψ`, `ψ^m = -1`, `ω = ψ^2`
has order `m`, and twisted length-`m` cyclic convolution equals the folded difference `c_i - c_{i+m}`. -/
theorem negacyclic_twist_eq_fold {m : ℕ} [NeZero m] {ψ : K}
    (hψ : IsPrimitiveRoot ψ (2 * m)) (hm0 : (m : K) ≠ 0) (a b : Fin m → K) (i : Fin m) :
    let ω := ψ ^ 2
    let a' : Fin m → K := fun j => ψ ^ j.1 * a j
    let b' : Fin m → K := fun j => ψ ^ j.1 * b j
    (ψ ^ i.1)⁻¹ * intt ω (fun k => ntt ω a' k * ntt ω b' k) i =
      linConv a b i.1 - linConv a b (i.1 + m) := by
  intro ω a' b'
  have hm : 0 < m := NeZero.pos m
  have h2m : 0 < 2 * m := by omega
  have hψ0 : ψ ≠ 0 := hψ.ne_zero h2m.ne'
  have hψm : ψ ^ m = -1 := by
    have hsq : (ψ ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hψ.pow_eq_one]
    have hne : ψ ^ m ≠ 1 := hψ.pow_ne_one_of_pos_of_lt hm (by omega)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hω : IsPrimitiveRoot ω m := by
    have := hψ.pow_of_dvd (by omega : 2 ≠ 0) ⟨m, rfl⟩
    simpa [ω, Nat.mul_div_cancel_left _ (by omega : 0 < 2)] using this
  have hconv : (fun k => ntt ω a' k * ntt ω b' k) = ntt ω (cyclicConv a' b') :=
    funext fun k => (ntt_cyclicConv hω a' b' k).symm
  rw [hconv, intt_ntt hω hm hm0]
  unfold cyclicConv linConv a' b'
  have hfold : ∀ j : Fin m,
      (ψ ^ i.1)⁻¹ * (ψ ^ j.1 * a j * (ψ ^ ((i.1 + m - j.1) % m) * b ⟨(i.1 + m - j.1) % m, Nat.mod_lt _ hm⟩)) =
      ∑ l : Fin m, (if j.1 + l.1 = i.1 then a j * b l else 0) -
      ∑ l : Fin m, (if j.1 + l.1 = i.1 + m then a j * b l else 0) := by
    intro j
    by_cases hji : j.1 ≤ i.1
    · have hl : (i.1 + m - j.1) % m = i.1 - j.1 := by
        rw [show i.1 + m - j.1 = (i.1 - j.1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      let l₀ : Fin m := ⟨i.1 - j.1, by omega⟩
      have hsum1 : ∑ l : Fin m, (if j.1 + l.1 = i.1 then a j * b l else 0) = a j * b l₀ := by
        rw [Finset.sum_eq_single l₀]
        · simp [l₀]; omega
        · intro l _ hne; rw [if_neg]; intro heq; apply hne; ext; dsimp [l₀]; omega
        · intro h; exact absurd (mem_univ _) h
      have hsum2 : ∑ l : Fin m, (if j.1 + l.1 = i.1 + m then a j * b l else 0) = 0 := by
        apply sum_eq_zero; intro l _; rw [if_neg]; omega
      rw [hsum1, hsum2, sub_zero]
      have hfin : (⟨(i.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = l₀ := by ext; exact hl
      rw [hfin, hl]
      have hpow : (ψ ^ i.1)⁻¹ * (ψ ^ j.1 * ψ ^ (i.1 - j.1)) = 1 := by
        rw [← pow_add, Nat.add_sub_of_le hji, inv_mul_cancel₀ (pow_ne_zero _ hψ0)]
      calc (ψ ^ i.1)⁻¹ * (ψ ^ j.1 * a j * (ψ ^ (i.1 - j.1) * b l₀))
          = ((ψ ^ i.1)⁻¹ * (ψ ^ j.1 * ψ ^ (i.1 - j.1))) * (a j * b l₀) := by ring
        _ = a j * b l₀ := by rw [hpow, one_mul]
    · have hl : (i.1 + m - j.1) % m = i.1 + m - j.1 := Nat.mod_eq_of_lt (by omega)
      let l₀ : Fin m := ⟨i.1 + m - j.1, by omega⟩
      have hsum1 : ∑ l : Fin m, (if j.1 + l.1 = i.1 then a j * b l else 0) = 0 := by
        apply sum_eq_zero; intro l _; rw [if_neg]; omega
      have hsum2 : ∑ l : Fin m, (if j.1 + l.1 = i.1 + m then a j * b l else 0) = a j * b l₀ := by
        rw [Finset.sum_eq_single l₀]
        · simp [l₀]; omega
        · intro l _ hne; rw [if_neg]; intro heq; apply hne; ext; dsimp [l₀]; omega
        · intro h; exact absurd (mem_univ _) h
      rw [hsum1, hsum2, zero_sub]
      have hfin : (⟨(i.1 + m - j.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = l₀ := by ext; exact hl
      rw [hfin, hl]
      have hpow : (ψ ^ i.1)⁻¹ * (ψ ^ j.1 * ψ ^ (i.1 + m - j.1)) = -1 := by
        rw [← pow_add, Nat.add_sub_of_le (by omega), pow_add,
          ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hψ0), one_mul, hψm]
      calc (ψ ^ i.1)⁻¹ * (ψ ^ j.1 * a j * (ψ ^ (i.1 + m - j.1) * b l₀))
          = ((ψ ^ i.1)⁻¹ * (ψ ^ j.1 * ψ ^ (i.1 + m - j.1))) * (a j * b l₀) := by ring
        _ = -(a j * b l₀) := by rw [hpow]; ring
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl (fun j _ => hfold j)

end Astra.NTT
