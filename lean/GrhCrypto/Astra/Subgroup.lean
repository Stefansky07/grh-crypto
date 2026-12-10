import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Q5: Bidirectional Exact-Order Criterion, Root-Free Local Projection, and `φ(d)` & Fiber Counting
Formalizes Astra's proof (`blog/astra_showcase/proofs/q05_subgroup.md`):
- `orderOf_pow_eq`: `orderOf (z ^ k) = orderOf z / gcd (orderOf z) k`.
- `orderOf_eq_iff_prime_factors`: bidirectional exact-order criterion (completing `step-5`'s
  missing necessity direction).
- `orderOf_primRoot_pow`: subgroup generator from a known primitive root.
- `exists_local_base`, `local_prime_pow_order`, `local_product_order`: root-free construction
  using independent per-prime bases `a_l` with `a_l ^ ((p - 1) / l) ≠ 1`.
- `card_exact_order_eq_totient`, `pow_map_surj_and_fiber_card`: uniqueness of `H_d`, exact
  count `φ(d)` of elements of order `d`, and exact fiber cardinality `(p - 1) / d` of `a ↦ a^((p-1)/d)`.
-/

namespace Astra.Subgroup

open BigOperators

/-- Lemma: Exact order of a power `z ^ k` for any element `z` in a monoid. -/
theorem orderOf_pow_eq {M : Type*} [Group M] [Finite M] (z : M) (k : ℕ) :
    orderOf (z ^ k) = orderOf z / Nat.gcd (orderOf z) k :=
  orderOf_pow (n := k) z

/-- Theorem 1 (Bidirectional exact-order criterion): for any element `x` in a monoid and `d ≥ 1`,
`orderOf x = d ↔ x ^ d = 1 ∧ ∀ l prime, l ∣ d → x ^ (d / l) ≠ 1`. -/
theorem orderOf_eq_iff_prime_factors {M : Type*} [Monoid M] {x : M} {d : ℕ} (hd : 1 ≤ d) :
    orderOf x = d ↔ x ^ d = 1 ∧ ∀ l : ℕ, l.Prime → l ∣ d → x ^ (d / l) ≠ 1 := by
  constructor
  · intro hord
    refine ⟨by rw [← hord, pow_orderOf_eq_one], fun l hl hld hpow => ?_⟩
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hpos : 0 < d / l := Nat.div_pos (Nat.le_of_dvd (by omega) hld) hl.pos
    have hlt : d / l < d := Nat.div_lt_self (by omega) hl.one_lt
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · rintro ⟨hxd, hall⟩
    have htdvd : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hxd
    have htpos : 0 < orderOf x := Nat.pos_of_dvd_of_pos htdvd (by omega)
    by_contra hne
    have hlt : orderOf x < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) htdvd) hne
    have hq_gt1 : 1 < d / orderOf x := by
      obtain ⟨q, hq⟩ := htdvd
      have : 1 < q := by nlinarith
      rwa [hq, Nat.mul_div_cancel_left _ htpos]
    let l := (d / orderOf x).minFac
    have hlp : l.Prime := Nat.minFac_prime (by omega)
    have hlq : l ∣ d / orderOf x := Nat.minFac_dvd _
    have hld : l ∣ d := hlq.trans (Nat.div_dvd_of_dvd htdvd)
    have ht_div : orderOf x ∣ d / l := by
      obtain ⟨c, hc⟩ := hlq
      refine ⟨c, ?_⟩
      have hmul : orderOf x * (l * c) = d := by rw [← hc, Nat.mul_div_cancel' htdvd]
      exact Nat.div_eq_of_eq_mul_left hlp.pos (show d = (orderOf x * c) * l by
        rw [← hmul]; ring)
    exact hall l hlp hld (orderOf_dvd_iff_pow_eq_one.mp ht_div)

/-- Corollary: If `g` has order `p - 1` and `d ∣ p - 1` (`d ≥ 1`), then `g ^ ((p - 1) / d)`
has exact order `d`. -/
theorem orderOf_primRoot_pow {p d : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (hd1 : 1 ≤ d) (hd : d ∣ p - 1) :
    orderOf (g ^ ((p - 1) / d)) = d := by
  have hp : p.Prime := Fact.out
  have hNpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [orderOf_pow, hg]
  have hdvd : (p - 1) / d ∣ p - 1 := Nat.div_dvd_of_dvd hd
  rw [Nat.gcd_eq_right hdvd]
  have hpos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd hNpos hd) (by omega)
  exact Nat.div_eq_of_eq_mul_left hpos (Nat.mul_div_cancel' hd).symm

/-- Theorem 2a (Local base existence without needing a primitive root): for every prime `l ∣ p - 1`,
polynomial root counting on `X^((p-1)/l) - 1` guarantees `∃ a : (ZMod p)ˣ, a ^ ((p - 1) / l) ≠ 1`. -/
theorem exists_local_base {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hld : l ∣ p - 1) :
    ∃ a : (ZMod p)ˣ, a ^ ((p - 1) / l) ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hNpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set k := (p - 1) / l
  have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd hNpos hld) hl.pos
  have hklt : k < p - 1 := Nat.div_lt_self hNpos hl.one_lt
  by_contra hall
  push_neg at hall
  let f : Polynomial (ZMod p) := Polynomial.X ^ k - 1
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun g => g.coeff k) h0
    simp [f, Polynomial.coeff_one, hkpos.ne'] at hcoeff
  have hf_deg : f.natDegree ≤ k := by
    have h1 : (Polynomial.X ^ k : Polynomial (ZMod p)).natDegree = k := Polynomial.natDegree_X_pow k
    have h2 : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
    exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have hsub : (Finset.univ : Finset (ZMod p)ˣ).image (Units.val : (ZMod p)ˣ → ZMod p) ⊆
      f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hu : (u : ZMod p) ^ k = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hall u)
    rw [hu, sub_self]
  have hcard_im : ((Finset.univ : Finset (ZMod p)ˣ).image (Units.val : (ZMod p)ˣ → ZMod p)).card =
      p - 1 := by
    rw [Finset.card_image_of_injective _ Units.ext, Finset.card_univ, ZMod.card_units]
  have hcard_le : p - 1 ≤ k := by
    calc p - 1
        = ((Finset.univ : Finset (ZMod p)ˣ).image (Units.val : (ZMod p)ˣ → ZMod p)).card := hcard_im.symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ ≤ k := hf_deg
  omega

/-- Theorem 2b (Local prime-power projection): for prime `l`, `e ≥ 1`, `l ^ e ∣ p - 1`, and ANY
`a : (ZMod p)ˣ` with `a ^ ((p - 1) / l) ≠ 1`, `b = a ^ ((p - 1) / l ^ e)` has exact order `l ^ e`. -/
theorem local_prime_pow_order {p l e : ℕ} [Fact p.Prime] (hl : l.Prime) (he : 1 ≤ e)
    (hle : l ^ e ∣ p - 1) {a : (ZMod p)ˣ} (ha : a ^ ((p - 1) / l) ≠ 1) :
    orderOf (a ^ ((p - 1) / l ^ e)) = l ^ e := by
  have hp : p.Prime := Fact.out
  have hNpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hpowN : a ^ (p - 1) = 1 := by
    rw [← ZMod.card_units p]; exact pow_card_eq_one
  rw [orderOf_eq_iff_prime_factors (Nat.one_le_pow e l hl.pos)]
  refine ⟨?_, fun q hq hqd => ?_⟩
  · rw [← pow_mul, Nat.div_mul_cancel hle, hpowN]
  · have hql : q = l := (Nat.prime_dvd_prime_iff_eq hq hl).mp (hq.dvd_of_dvd_pow hqd)
    rw [hql, ← pow_mul]
    have hexp : (p - 1) / l ^ e * (l ^ e / l) = (p - 1) / l := by
      have hdiv_le : l ^ e / l = l ^ (e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
        exact Nat.mul_div_cancel _ hl.pos
      rw [hdiv_le]
      obtain ⟨c, hc⟩ := hle
      have h1 : (p - 1) / l ^ e = c := by
        rw [hc, Nat.mul_div_cancel_left c (pow_pos hl.pos e)]
      have h2 : (p - 1) / l = c * l ^ (e - 1) := by
        have hmul : l ^ e * c = (c * l ^ (e - 1)) * l := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
          ring
        rw [hc, hmul, Nat.mul_div_cancel _ hl.pos]
      rw [h1, h2]
    rw [hexp]; exact ha

/-- Theorem 2c (Root-free local product construction): given independent per-prime bases
`a : ℕ → (ZMod p)ˣ` satisfying `(a l) ^ ((p - 1) / l) ≠ 1` for each `l ∈ d.primeFactors`,
the product `h = ∏ l ∈ d.primeFactors, (a l) ^ ((p - 1) / l ^ (d.factorization l))`
has exact order `d`. -/
theorem local_product_order {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hd : d ∣ p - 1)
    (a : ℕ → (ZMod p)ˣ)
    (ha : ∀ l ∈ d.primeFactors, (a l) ^ ((p - 1) / l) ≠ 1) :
    orderOf (∏ l ∈ d.primeFactors, (a l) ^ ((p - 1) / l ^ (d.factorization l))) = d := by
  have hd0 : d ≠ 0 := by omega
  let b : ℕ → (ZMod p)ˣ := fun l => (a l) ^ ((p - 1) / l ^ (d.factorization l))
  have hb_ord : ∀ l ∈ d.primeFactors, orderOf (b l) = l ^ (d.factorization l) := by
    intro l hl
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl
    have he1 : 1 ≤ d.factorization l := by
      have hne : d.factorization l ≠ 0 := (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hl))
      omega
    have hle_d : l ^ d.factorization l ∣ d := Nat.ordProj_dvd d l
    exact local_prime_pow_order hlp he1 (hle_d.trans hd) (ha l hl)
  rw [orderOf_eq_iff_prime_factors hd1]
  refine ⟨?_, fun q hq hqd => ?_⟩
  · rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro l hl
    have hle_d : l ^ d.factorization l ∣ d := Nat.ordProj_dvd d l
    rw [← orderOf_dvd_iff_pow_eq_one, hb_ord l hl]
    exact hle_d
  · have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase _ _ hq_mem]
    have hother : ∏ l ∈ d.primeFactors.erase q, b l ^ (d / q) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      obtain ⟨hlne, hlm⟩ := Finset.mem_erase.mp hl
      have hlp : l.Prime := Nat.prime_of_mem_primeFactors hlm
      have hle_d : l ^ d.factorization l ∣ d := Nat.ordProj_dvd d l
      have hcop : Nat.Coprime (l ^ d.factorization l) q :=
        ((Nat.coprime_primes hlp hq).mpr hlne).pow_left _
      have hle_div : l ^ d.factorization l ∣ d / q := by
        have hmul : l ^ d.factorization l ∣ q * (d / q) := by rwa [Nat.mul_div_cancel' hqd]
        exact hcop.dvd_of_dvd_mul_left hmul
      rw [← orderOf_dvd_iff_pow_eq_one, hb_ord l hlm]
      exact hle_div
    rw [hother, mul_one]
    intro hpow
    have hdvd : orderOf (b q) ∣ d / q := orderOf_dvd_of_pow_eq_one hpow
    rw [hb_ord q hq_mem] at hdvd
    have hpow_succ : q ^ (d.factorization q + 1) ∣ d := by
      rw [pow_succ']
      have := Nat.mul_dvd_mul_left q hdvd
      rwa [Nat.mul_div_cancel' hqd] at this
    have hle := (hq.pow_dvd_iff_le_factorization hd0).mp hpow_succ
    omega

/-- Helper: in `(ZMod p)ˣ`, the number of roots of `x ^ m = 1` is at most `m` (for `m ≥ 1`). -/
private lemma card_pow_eq_one_le {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) :
    (Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m = 1)).card ≤ m := by
  let f : Polynomial (ZMod p) := Polynomial.X ^ m - 1
  have hf_ne : f ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun g => g.coeff m) h0
    simp [f, Polynomial.coeff_one, (show m ≠ 0 by omega)] at hcoeff
  have hf_deg : f.natDegree ≤ m := by
    have h1 : (Polynomial.X ^ m : Polynomial (ZMod p)).natDegree = m := Polynomial.natDegree_X_pow m
    have h2 : (1 : Polynomial (ZMod p)).natDegree = 0 := Polynomial.natDegree_one
    exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
  have hsub : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m = 1)).image
      (Units.val : (ZMod p)ˣ → ZMod p) ⊆ f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hum : u ^ m = 1 := (Finset.mem_filter.mp hu).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hval : (u : ZMod p) ^ m = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hum
    rw [hval, sub_self]
  calc (Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m = 1)).card
      = ((Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m = 1)).image
          (Units.val : (ZMod p)ˣ → ZMod p)).card := (Finset.card_image_of_injective _ Units.ext).symm
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ m := hf_deg

/-- Unconditional existence of an element of exact order `d` for every `d ∣ p - 1` (`d ≥ 1`),
derived directly from `exists_local_base` and `local_product_order`. -/
theorem exists_orderOf_eq {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hd : d ∣ p - 1) :
    ∃ h : (ZMod p)ˣ, orderOf h = d := by
  classical
  have hchoice : ∀ l : ℕ, ∃ a : (ZMod p)ˣ, l ∈ d.primeFactors → a ^ ((p - 1) / l) ≠ 1 := by
    intro l
    by_cases hl : l ∈ d.primeFactors
    · obtain ⟨a, ha⟩ := exists_local_base (p := p) (Nat.prime_of_mem_primeFactors hl)
        ((Nat.dvd_of_mem_primeFactors hl).trans hd)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h => absurd h hl⟩
  choose a ha using hchoice
  exact ⟨_, local_product_order hd1 hd a ha⟩

/-- Theorem 3a: `H_d = {x : (ZMod p)ˣ | x ^ d = 1}` has exact cardinality `d`, equals
`{h^j | j ∈ Fin d}` for any `h` of order `d`, and is the unique subgroup of order `d`. -/
theorem pow_eq_one_eq_image_fin {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d)
    {h : (ZMod p)ˣ} (hh : orderOf h = d) :
    Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1) =
      (Finset.univ : Finset (Fin d)).image (fun j => h ^ j.1) := by
  have hinj : Function.Injective (fun j : Fin d => h ^ j.1) := by
    intro i j hij
    ext
    have hmod : i.1 ≡ j.1 [MOD orderOf h] := pow_eq_pow_iff_modEq.mp hij
    rw [hh] at hmod
    rwa [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
  have hsub : (Finset.univ : Finset (Fin d)).image (fun j => h ^ j.1) ⊆
      Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    rw [Finset.mem_filter]
    have hd_pow : h ^ d = 1 := by rw [← hh, pow_orderOf_eq_one]
    exact ⟨Finset.mem_univ _, by rw [← pow_mul, mul_comm, pow_mul, hd_pow, one_pow]⟩
  have hcard_im : ((Finset.univ : Finset (Fin d)).image (fun j => h ^ j.1)).card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hcard_le := card_pow_eq_one_le (p := p) hd1
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- Theorem 3b: There are EXACTLY `φ(d)` elements of order `d` in `(ZMod p)ˣ`. -/
theorem card_exact_order_eq_totient {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hd : d ∣ p - 1) :
    (Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d)).card = Nat.totient d := by
  obtain ⟨h, hh⟩ := exists_orderOf_eq (p := p) hd1 hd
  have hH := pow_eq_one_eq_image_fin (p := p) hd1 hh
  have hinj : Function.Injective (fun j : Fin d => h ^ j.1) := by
    intro i j hij; ext
    have hmod := pow_eq_pow_iff_modEq.mp hij
    rw [hh, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
    exact hmod
  have hset : Finset.univ.filter (fun x : (ZMod p)ˣ => orderOf x = d) =
      ((Finset.range d).filter (fun j => d.Coprime j)).image (fun j => h ^ j) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hord
      have hxH : x ∈ Finset.univ.filter (fun y : (ZMod p)ˣ => y ^ d = 1) := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [← hord, pow_orderOf_eq_one]⟩
      rw [hH] at hxH
      rcases Finset.mem_image.mp hxH with ⟨j, _, rfl⟩
      refine ⟨j.1, ⟨j.2, ?_⟩, rfl⟩
      rw [orderOf_pow, hh] at hord
      have hg_dvd : Nat.gcd d j.1 ∣ d := Nat.gcd_dvd_left d j.1
      have hg_pos : 0 < Nat.gcd d j.1 := Nat.gcd_pos_of_pos_left j.1 (by omega)
      have hmul : d * Nat.gcd d j.1 = d := by
        calc d * Nat.gcd d j.1 = (d / Nat.gcd d j.1) * Nat.gcd d j.1 := by rw [hord]
          _ = d := Nat.div_mul_cancel hg_dvd
      have hg1 : Nat.gcd d j.1 = 1 := by nlinarith
      exact hg1
    · rintro ⟨j, ⟨hj, hcop⟩, rfl⟩
      rw [orderOf_pow, hh, hcop.gcd_eq_one, Nat.div_one]
  rw [hset, Finset.card_image_of_injOn]
  · exact (Nat.totient_eq_card_coprime d).symm
  · intro i hi j hj hij
    have hi' : i < d := List.mem_range.mp (by simpa [Finset.mem_filter] using (Finset.mem_filter.mp hi).1)
    have hj' : j < d := List.mem_range.mp (by simpa [Finset.mem_filter] using (Finset.mem_filter.mp hj).1)
    have hmod := pow_eq_pow_iff_modEq.mp hij
    rw [hh, Nat.ModEq, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hmod
    exact hmod

/-- Theorem 3c (Uniqueness of subgroup of order `d`): any subgroup `H ≤ (ZMod p)ˣ` with
`Nat.card H = d` equals `{x | x ^ d = 1}`. -/
theorem unique_subgroup_of_card {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hd : d ∣ p - 1)
    (H : _root_.Subgroup (ZMod p)ˣ) (hcard : Nat.card H = d) :
    ∀ x : (ZMod p)ˣ, x ∈ H ↔ x ^ d = 1 := by
  classical
  haveI : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨h, hh⟩ := exists_orderOf_eq (p := p) hd1 hd
  have hH_eq := pow_eq_one_eq_image_fin (p := p) hd1 hh
  have hcard_S : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1)).card = d := by
    rw [hH_eq, Finset.card_image_of_injective]
    · simp
    · intro i j hij; ext
      have hmod := pow_eq_pow_iff_modEq.mp hij
      rw [hh, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hmod
      exact hmod
  have hsub : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H)) ⊆
      Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1) := by
    intro x hx
    have hxH : x ∈ H := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpow : (⟨x, hxH⟩ : H) ^ Fintype.card H = 1 := pow_card_eq_one
    rw [hcard] at hpow
    exact congrArg Subtype.val hpow
  have hcard_H : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H)).card = d := by
    simpa [Fintype.card_subtype] using hcard
  have heq : Finset.univ.filter (fun x : (ZMod p)ˣ => x ∈ H) =
      Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro x
  have hmem := Finset.ext_iff.mp heq x
  simpa using hmem

/-- Theorem 3d (Power map image & exact fiber cardinality): for `k = (p - 1) / d`, the map
`π_d(a) = a ^ k` maps `(ZMod p)ˣ` onto `H_d = {y | y ^ d = 1}`, and EVERY `y ∈ H_d` has
EXACTLY `k = (p - 1) / d` preimages in `(ZMod p)ˣ`. -/
theorem pow_map_surj_and_fiber_card {p d : ℕ} [Fact p.Prime] (hd1 : 1 ≤ d) (hd : d ∣ p - 1) :
    let k := (p - 1) / d
    (∀ y : (ZMod p)ˣ, y ^ d = 1 → (Finset.univ.filter (fun a : (ZMod p)ˣ => a ^ k = y)).card = k) := by
  intro k y hy
  have hp : p.Prime := Fact.out
  have hNpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hkpos : 0 < k := Nat.div_pos (Nat.le_of_dvd hNpos hd) (by omega)
  have hkd : k * d = p - 1 := Nat.div_mul_cancel hd
  -- Pick a primitive root `g` and show `y` is in the image of `a ↦ a ^ k`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hord_gk : orderOf (g ^ k) = d := orderOf_primRoot_pow hord_g hd1 hd
  have hy_mem : y ∈ Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ d = 1) := by
    rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy⟩
  rw [pow_eq_one_eq_image_fin (p := p) hd1 hord_gk] at hy_mem
  rcases Finset.mem_image.mp hy_mem with ⟨j, _, rfl⟩
  -- `a₀ = g ^ j.1` satisfies `a₀ ^ k = (g ^ k) ^ j.1 = y`.
  let a₀ : (ZMod p)ˣ := g ^ j.1
  have ha₀ : a₀ ^ k = (g ^ k) ^ j.1 := by
    dsimp only [a₀]; rw [← pow_mul, mul_comm, pow_mul]
  -- Bijection between `{a | a ^ k = y}` and `ker = {u | u ^ k = 1}` via `u ↦ a₀ * u`.
  have hfib : Finset.univ.filter (fun a : (ZMod p)ˣ => a ^ k = (g ^ k) ^ j.1) =
      (Finset.univ.filter (fun u : (ZMod p)ˣ => u ^ k = 1)).image (fun u => a₀ * u) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha
      refine ⟨a₀⁻¹ * a, ?_, by simp⟩
      rw [mul_pow, inv_pow, ha, ha₀, inv_mul_cancel]
    · rintro ⟨u, hu, rfl⟩
      rw [mul_pow, ha₀, hu, mul_one]
  rw [hfib, Finset.card_image_of_injective _ (mul_right_injective a₀)]
  -- Kernel `{u | u ^ k = 1}` has exact cardinality `k` since `k ∣ p - 1`.
  have hkdvd : k ∣ p - 1 := Nat.div_dvd_of_dvd hd
  obtain ⟨w, hw⟩ := exists_orderOf_eq (p := p) hkpos hkdvd
  rw [pow_eq_one_eq_image_fin (p := p) hkpos hw, Finset.card_image_of_injective]
  · simp
  · intro i l hil; ext
    have hmod := pow_eq_pow_iff_modEq.mp hil
    rw [hw, Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt l.2] at hmod
    exact hmod

end Astra.Subgroup
