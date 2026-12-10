import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Q3: Executable Tonelli–Shanks Algorithm and Shortcut Formulas (mod 4 = 3, mod 8 = 5, Atkin)
Formalizes Astra's proof (`blog/astra_showcase/proofs/q03_tonelli_shanks.md`):
- Order characterization for 2-power elements in `ZMod p`.
- Executable recursive `tonelliLoop` and `tonelliShanks : Option (ZMod p)` with well-founded
  termination on `m` and proof that the ACTUAL returned value satisfies `r ^ 2 = a`
  (and returns `none` iff `¬ IsSquare a`).
- Shortcut formulas for `p % 4 = 3`, standard `p % 8 = 5`, and Atkin's single-modpow `p % 8 = 5`.
-/

namespace Astra.TonelliShanks

/-- Helper: in `ZMod p` for an odd prime `p`, `-1 ≠ 1`. -/
lemma neg_one_ne_one_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  have hp : p.Prime := Fact.out
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  have hd : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h2
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2'
  · exact hp.ne_one h1
  · exact hp2 h2'

/-- Lemma (order of 2-power elements): in `ZMod p` (odd prime `p`), `orderOf x = 2 ^ i` (`i ≥ 1`)
iff `x ^ (2 ^ (i - 1)) = -1`. -/
lemma orderOf_eq_two_pow_iff {p i : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hi : 1 ≤ i)
    (x : ZMod p) :
    orderOf x = 2 ^ i ↔ x ^ (2 ^ (i - 1)) = -1 := by
  have hne : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod hp2
  have h2i : 2 ^ (i - 1) * 2 = 2 ^ i := by
    conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
  constructor
  · intro hord
    have hsq : (x ^ (2 ^ (i - 1))) ^ 2 = 1 := by
      rw [← pow_mul, h2i, ← hord, pow_orderOf_eq_one]
    have hne1 : x ^ (2 ^ (i - 1)) ≠ 1 := by
      intro h1
      have hd := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hd
      have hle := Nat.le_of_dvd (pow_pos (by norm_num : 0 < 2) _) hd
      have hlt : 2 ^ (i - 1) < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  · intro hneg
    have hpow1 : x ^ (2 ^ i) = 1 := by
      rw [← h2i, pow_mul, hneg]; ring
    have hd : orderOf x ∣ 2 ^ i := orderOf_dvd_of_pow_eq_one hpow1
    obtain ⟨k, hk, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hki : k = i := by
      by_contra hlt
      have hle : k ≤ i - 1 := by omega
      have h1 : x ^ (2 ^ (i - 1)) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (heq ▸ Nat.pow_dvd_pow 2 hle)
      exact hne (hneg ▸ h1)
    rw [heq, hki]

/-- Euler's criterion for `IsSquare` in `ZMod p` (odd prime `p`). -/
lemma isSquare_iff_euler {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((p - 1) / 2) = 1 := by
  have hp : p.Prime := Fact.out
  have hne : (-1 : ZMod p) ≠ 1 := neg_one_ne_one_zmod hp2
  have hdiv : p / 2 = (p - 1) / 2 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · omega
  have ha_cast : ((a.val : ℤ) : ZMod p) = a := by simp [ZMod.natCast_zmod_val]
  have hcast : ((legendreSym p (a.val : ℤ) : ℤ) : ZMod p) = a ^ ((p - 1) / 2) := by
    rw [← hdiv]; simpa [ha_cast] using legendreSym.eq_pow p (a.val : ℤ)
  conv_lhs => rw [← ha_cast]
  rw [← legendreSym.eq_one_iff p (by rwa [ha_cast])]
  constructor
  · intro h1; rw [← hcast, h1]; simp
  · intro hpow
    rw [← hcast] at hpow
    by_cases hsq : IsSquare (((a.val : ℤ) : ZMod p))
    · exact (legendreSym.eq_one_iff p (by rwa [ha_cast])).mpr hsq
    · have hneg : legendreSym p (a.val : ℤ) = -1 := (legendreSym.eq_neg_one_iff p).mpr hsq
      rw [hneg] at hpow; simp at hpow; exact absurd hpow hne

/-- Executable search for the smallest `i` with `1 ≤ i < m` and `t ^ (2 ^ i) = 1`. -/
def findSmallestExp {p : ℕ} (t : ZMod p) (m : ℕ) : ℕ :=
  ((List.range m).filter fun i => decide (0 < i) && decide (t ^ (2 ^ i) = 1)).headD 0

private lemma findSmallestExp_lt {p : ℕ} (t : ZMod p) {m : ℕ} (hm : 0 < m) :
    findSmallestExp t m < m := by
  unfold findSmallestExp
  cases h : (List.range m).filter (fun i => decide (0 < i) && decide (t ^ (2 ^ i) = 1)) with
  | nil => simpa using hm
  | cons x xs =>
    have hx : x ∈ (List.range m).filter (fun i => decide (0 < i) && decide (t ^ (2 ^ i) = 1)) := by
      rw [h]; exact List.mem_cons_self
    exact List.mem_range.mp (List.mem_of_mem_filter hx)

private lemma findSmallestExp_spec {p : ℕ} (t : ZMod p) {m : ℕ} (hm : 2 ≤ m)
    (ht1 : t ≠ 1) (htm : t ^ (2 ^ (m - 1)) = 1) :
    let i := findSmallestExp t m
    1 ≤ i ∧ i < m ∧ t ^ (2 ^ i) = 1 ∧ t ^ (2 ^ (i - 1)) ≠ 1 := by
  have hmem : m - 1 ∈ (List.range m).filter (fun i => decide (0 < i) && decide (t ^ (2 ^ i) = 1)) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, by simp [show 0 < m - 1 by omega, htm]⟩
  unfold findSmallestExp
  cases hflt : (List.range m).filter (fun i => decide (0 < i) && decide (t ^ (2 ^ i) = 1)) with
  | nil => rw [hflt] at hmem; cases hmem
  | cons i xs =>
    simp only [List.headD_cons]
    have hi_mem : i ∈ (List.range m).filter (fun j => decide (0 < j) && decide (t ^ (2 ^ j) = 1)) := by
      rw [hflt]; exact List.mem_cons_self
    rw [List.mem_filter, List.mem_range] at hi_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_mem
    refine ⟨by omega, hi_mem.1, hi_mem.2.2, ?_⟩
    by_cases hi1 : i = 1
    · subst hi1; simpa using ht1
    · intro hprev
      have hpmem : i - 1 ∈ (List.range m).filter (fun j => decide (0 < j) && decide (t ^ (2 ^ j) = 1)) := by
        rw [List.mem_filter, List.mem_range]
        exact ⟨by omega, by simp [show 0 < i - 1 by omega, hprev]⟩
      have hpw : ((List.range m).filter (fun j => decide (0 < j) && decide (t ^ (2 ^ j) = 1))).Pairwise (· < ·) :=
        List.pairwise_lt_range.filter _
      rw [hflt] at hpmem hpw
      rcases List.mem_cons.mp hpmem with heq | htail
      · omega
      · have := (List.pairwise_cons.mp hpw).1 (i - 1) htail; omega

/-- Executable Tonelli–Shanks main loop terminating strictly on `m`. -/
def tonelliLoop {p : ℕ} (m : ℕ) (r t c : ZMod p) : ZMod p :=
  if hm : m ≤ 1 then r
  else if t = 1 then r
  else
    let i := findSmallestExp t m
    let b := c ^ (2 ^ (m - i - 1))
    tonelliLoop i (r * b) (t * b ^ 2) (b ^ 2)
termination_by m
decreasing_by
  exact findSmallestExp_lt t (by omega)

/-- Loop invariant and exact correctness: the actual returned value satisfies `r ^ 2 = a`. -/
theorem tonelliLoop_spec {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∀ m : ℕ, ∀ r t c : ZMod p,
      1 ≤ m → r ^ 2 = a * t → c ^ (2 ^ (m - 1)) = -1 → t ^ (2 ^ (m - 1)) = 1 →
      (tonelliLoop m r t c) ^ 2 = a := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro r t c hm1 hr hc ht
    rw [tonelliLoop]
    split_ifs with hle ht1
    · have hm_eq : m = 1 := by omega
      subst hm_eq
      simp at ht
      rw [hr, ht, mul_one]
    · rw [hr, ht1, mul_one]
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨hi1, him, hti, hti_prev⟩ := findSmallestExp_spec t hm2 ht1 ht
      set i := findSmallestExp t m
      set b := c ^ (2 ^ (m - i - 1))
      have hsq_t : (t ^ (2 ^ (i - 1))) ^ 2 = 1 := by
        rw [← pow_mul, show 2 ^ (i - 1) * 2 = 2 ^ i by
          conv_rhs => rw [show i = (i - 1) + 1 by omega, pow_succ]]
        exact hti
      have ht_neg : t ^ (2 ^ (i - 1)) = -1 := (sq_eq_one_iff.mp hsq_t).resolve_left hti_prev
      have hb_pow : (b ^ 2) ^ (2 ^ (i - 1)) = -1 := by
        dsimp only [b]
        rw [← pow_mul, ← pow_mul]
        have hexp : 2 ^ (m - i - 1) * (2 * 2 ^ (i - 1)) = 2 ^ (m - 1) := by
          rw [mul_comm 2, ← pow_succ, show i - 1 + 1 = i by omega, ← pow_add,
            show m - i - 1 + i = m - 1 by omega]
        rw [hexp, hc]
      have hr' : (r * b) ^ 2 = a * (t * b ^ 2) := by
        calc (r * b) ^ 2 = r ^ 2 * b ^ 2 := by ring
          _ = a * t * b ^ 2 := by rw [hr]
          _ = a * (t * b ^ 2) := by ring
      have ht' : (t * b ^ 2) ^ (2 ^ (i - 1)) = 1 := by
        rw [mul_pow, ht_neg, hb_pow]; ring
      exact ih i him (r * b) (t * b ^ 2) (b ^ 2) hi1 hr' hb_pow ht'

/-- Executable Tonelli–Shanks algorithm returning `some r` with `r ^ 2 = a` iff `IsSquare a`,
given `p - 1 = 2 ^ s * q` (`q` odd, `s ≥ 1`) and a quadratic nonresidue `z` (`z^((p-1)/2) = -1`). -/
def tonelliShanks (p s q : ℕ) (a z : ZMod p) : Option (ZMod p) :=
  if a = 0 then some 0
  else if a ^ ((p - 1) / 2) ≠ 1 then none
  else some (tonelliLoop s (a ^ ((q + 1) / 2)) (a ^ q) (z ^ q))

/-- Theorem 1: Total correctness of `tonelliShanks` (returns `some r` with `r^2 = a` if `a` is
a square, and `none` otherwise). -/
theorem tonelliShanks_correct {p s q : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hs : 1 ≤ s) (hq : Odd q) (hdecomp : p - 1 = 2 ^ s * q)
    {z : ZMod p} (hz : z ^ ((p - 1) / 2) = -1) (a : ZMod p) :
    (IsSquare a → ∃ r, tonelliShanks p s q a z = some r ∧ r ^ 2 = a) ∧
    (¬ IsSquare a → tonelliShanks p s q a z = none) := by
  have hhalf : q * 2 ^ (s - 1) = (p - 1) / 2 := by
    have h2s : 2 ^ s = 2 ^ (s - 1) * 2 := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ]
    rw [hdecomp, h2s, show 2 ^ (s - 1) * 2 * q = 2 * (q * 2 ^ (s - 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · intro hsq
    unfold tonelliShanks
    by_cases ha0 : a = 0
    · exact ⟨0, by simp [ha0], by simp [ha0]⟩
    · have heul : a ^ ((p - 1) / 2) = 1 := (isSquare_iff_euler hp2 ha0).mp hsq
      simp only [ha0, heul, ne_eq, not_true_eq_false, if_false]
      refine ⟨tonelliLoop s (a ^ ((q + 1) / 2)) (a ^ q) (z ^ q), rfl, ?_⟩
      apply tonelliLoop_spec a s _ _ _ hs
      · rw [← pow_mul]
        have hq2 : (q + 1) / 2 * 2 = q + 1 := by obtain ⟨k, hk⟩ := hq; omega
        rw [hq2, pow_succ']
      · rw [← pow_mul, hhalf, hz]
      · rw [← pow_mul, hhalf, heul]
  · intro hnsq
    unfold tonelliShanks
    have ha0 : a ≠ 0 := by intro h0; exact hnsq ⟨0, by simp [h0]⟩
    have hne1 : a ^ ((p - 1) / 2) ≠ 1 := fun h => hnsq ((isSquare_iff_euler hp2 ha0).mpr h)
    simp [ha0, hne1]

/-- Theorem 2a: Direct square root formula for `p % 4 = 3`: `r = a ^ ((p + 1) / 4)`. -/
theorem sqrt_mod4_eq_3 {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {a : ZMod p} (hsq : IsSquare a) :
    (a ^ ((p + 1) / 4)) ^ 2 = a := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  by_cases ha0 : a = 0
  · subst ha0
    rw [zero_pow (by omega), zero_pow (by norm_num)]
  · have heul : a ^ ((p - 1) / 2) = 1 := (isSquare_iff_euler hp2 ha0).mp hsq
    rw [← pow_mul, show (p + 1) / 4 * 2 = (p - 1) / 2 + 1 by omega, pow_succ, heul, one_mul]

/-- Helper: for `p % 8 = 5`, `(2 : ZMod p) ^ ((p - 1) / 2) = -1`. -/
private lemma two_euler_mod8_eq_5 {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5) :
    (2 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  have hcast : ((legendreSym p 2 : ℤ) : ZMod p) = (2 : ZMod p) ^ ((p - 1) / 2) := by
    rw [← hdiv]; simpa using legendreSym.eq_pow p 2
  have h2leg : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two hp2]
    have hχ : ZMod.χ₈ p = -1 := by
      rw [ZMod.χ₈_nat_eq_if_mod_eight]; simp [hp8, show p % 2 = 1 by omega]
    exact hχ
  rw [← hcast, h2leg]; simp

/-- Theorem 2b: Standard shortcut formula for `p % 8 = 5` (no nonresidue search). -/
def sqrtMod8Eq5 {p : ℕ} (a : ZMod p) : ZMod p :=
  let v := a ^ ((p + 3) / 8)
  if v ^ 2 = a then v else v * (2 : ZMod p) ^ ((p - 1) / 4)

theorem sqrtMod8Eq5_correct {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {a : ZMod p} (hsq : IsSquare a) :
    (sqrtMod8Eq5 a) ^ 2 = a := by
  have hp2 : p ≠ 2 := by omega
  unfold sqrtMod8Eq5
  dsimp only
  split_ifs with hv
  · exact hv
  · by_cases ha0 : a = 0
    · subst ha0
      exfalso; apply hv
      rw [zero_pow (by omega), zero_pow (by norm_num)]
    · have heul : a ^ ((p - 1) / 2) = 1 := (isSquare_iff_euler hp2 ha0).mp hsq
      have hw_sq : (a ^ ((p - 1) / 4)) ^ 2 = 1 := by
        rw [← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega, heul]
      have hv_sq : (a ^ ((p + 3) / 8)) ^ 2 = a * a ^ ((p - 1) / 4) := by
        rw [← pow_mul, show (p + 3) / 8 * 2 = 1 + (p - 1) / 4 by omega, pow_add, pow_one]
      have hw_neg : a ^ ((p - 1) / 4) = -1 := by
        rcases sq_eq_one_iff.mp hw_sq with h1 | hneg
        · exfalso; apply hv; rw [hv_sq, h1, mul_one]
        · exact hneg
      have hj_sq : ((2 : ZMod p) ^ ((p - 1) / 4)) ^ 2 = -1 := by
        rw [← pow_mul, show (p - 1) / 4 * 2 = (p - 1) / 2 by omega]
        exact two_euler_mod8_eq_5 hp8
      rw [mul_pow, hv_sq, hw_neg, hj_sq]; ring

/-- Theorem 2c: Atkin's single-modpow formula for `p % 8 = 5`. -/
def sqrtAtkinMod8Eq5 {p : ℕ} (a : ZMod p) : ZMod p :=
  let b := (2 * a) ^ ((p - 5) / 8)
  let i := 2 * a * b ^ 2
  a * b * (i - 1)

theorem sqrtAtkinMod8Eq5_correct {p : ℕ} [Fact p.Prime] (hp8 : p % 8 = 5)
    {a : ZMod p} (hsq : IsSquare a) :
    (sqrtAtkinMod8Eq5 a) ^ 2 = a := by
  have hp2 : p ≠ 2 := by omega
  unfold sqrtAtkinMod8Eq5
  dsimp only
  by_cases ha0 : a = 0
  · subst ha0; simp
  · have heul : a ^ ((p - 1) / 2) = 1 := (isSquare_iff_euler hp2 ha0).mp hsq
    have h2eul : (2 : ZMod p) ^ ((p - 1) / 2) = -1 := two_euler_mod8_eq_5 hp8
    set b := (2 * a) ^ ((p - 5) / 8)
    set i := 2 * a * b ^ 2
    have hi_sq : i ^ 2 = -1 := by
      have hexp : 2 + (p - 5) / 8 * 4 = (p - 1) / 2 := by omega
      have h1 : i ^ 2 = (2 * a) ^ (2 + (p - 5) / 8 * 4) := by
        dsimp only [i, b]
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
      rw [h1, hexp, mul_pow, h2eul, heul, mul_one]
    calc (a * b * (i - 1)) ^ 2
        = a * a * b ^ 2 * (i ^ 2 - 2 * i + 1) := by ring
      _ = a * a * b ^ 2 * (-1 - 2 * i + 1) := by rw [hi_sq]
      _ = -a * (2 * a * b ^ 2) * i := by ring
      _ = -a * i * i := rfl
      _ = -a * i ^ 2 := by ring
      _ = -a * (-1) := by rw [hi_sq]
      _ = a := by ring

end Astra.TonelliShanks
