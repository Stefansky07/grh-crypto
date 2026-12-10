import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic

/-!
# Q2: Least Quadratic Nonresidue and Executable Prime-Filtered Scan
Formalizes Astra's proof (`blog/astra_showcase/proofs/q02_nonresidue.md`):
- Existence & bounds `2 ≤ n_p ≤ p - 1` via cyclic generator of `(ZMod p)ˣ`.
- `prime_of_least_nonresidue`: the least quadratic nonresidue is prime.
- Executable prime-filtered scan `scanPrimeNonresidue p B : Option ℕ`.
- Exact specification `scanPrimeNonresidue_eq_some_iff` and `scanPrimeNonresidue_eq_none_iff`.
- Explicit bounded witness corollary (e.g. under GRH bound `B`).
-/

namespace Astra.Nonresidue

/-- Global least positive quadratic nonresidue modulo `p`. -/
def IsLeastNonresidue (p : ℕ) [Fact p.Prime] (n : ℕ) : Prop :=
  1 ≤ n ∧ legendreSym p (n : ℤ) = -1 ∧ ∀ m : ℕ, 1 ≤ m → m < n → legendreSym p (m : ℤ) ≠ -1

/-- Helper: `legendreSym p a` is `0`, `1`, or `-1`. -/
private lemma legendreSym_cases {p : ℕ} [Fact p.Prime] (a : ℤ) :
    legendreSym p a = 1 ∨ legendreSym p a = -1 ∨ legendreSym p a = 0 := by
  by_cases h0 : (a : ZMod p) = 0
  · exact Or.inr (Or.inr ((legendreSym.eq_zero_iff p a).mpr h0))
  · by_cases hsq : IsSquare (a : ZMod p)
    · exact Or.inl ((legendreSym.eq_one_iff p h0).mpr hsq)
    · exact Or.inr (Or.inl ((legendreSym.eq_neg_one_iff p).mpr hsq))

/-- Helper: `l ^ ((p - 1) / 2) % p = p - 1` iff `legendreSym p l = -1` for odd prime `p`. -/
lemma euler_neg_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (a : ℕ) :
    a ^ ((p - 1) / 2) % p = p - 1 ↔ legendreSym p (a : ℤ) = -1 := by
  have hp : p.Prime := Fact.out
  have hdiv : p / 2 = (p - 1) / 2 := by
    rcases hp.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp2
    · omega
  have hcast : ((legendreSym p (a : ℤ) : ℤ) : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
    rw [← hdiv]; simpa using legendreSym.eq_pow p (a : ℤ)
  have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hp.ne_one h1
    · exact hp2 h2
  have hne1 : (-1 : ZMod p) ≠ 1 := by
    intro h; apply h2ne; calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  constructor
  · intro hmod
    have hz : ((legendreSym p (a : ℤ) : ℤ) : ZMod p) = -1 := by
      rw [hcast, ← Nat.cast_pow, ← hneg]
      exact (ZMod.natCast_eq_natCast_iff' _ _ p).mpr
        (by rw [hmod, Nat.mod_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one)])
    rcases legendreSym_cases (p := p) (a : ℤ) with h | h | h
    · rw [h] at hz; simp at hz; exact absurd hz.symm hne1
    · exact h
    · rw [h] at hz; simp at hz
  · intro hleg
    have hz : ((a ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [hneg, Nat.cast_pow, ← hcast, hleg, Int.cast_neg, Int.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / 2)) (p - 1) p).mp hz
    rwa [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one)] at hmod

/-- Existence of a quadratic nonresidue in `[2, p - 1]` for every odd prime `p`. -/
theorem exists_nonresidue {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ p - 1 ∧ legendreSym p a = -1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  have hhalf_lt : (p - 1) / 2 < p - 1 := by omega
  have hne1 : u ^ ((p - 1) / 2) ≠ 1 := fun h => by
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hd
    exact absurd (Nat.le_of_dvd hhalf_pos hd) (by omega)
  have hsq : (u ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have hev : (p - 1) / 2 * 2 = p - 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hp2
      · omega
    rw [hev, ← hord, pow_orderOf_eq_one]
  have hval_sq : ((u : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  have hval_ne1 : (u : ZMod p) ^ ((p - 1) / 2) ≠ 1 := fun h =>
    hne1 (Units.ext (by simpa using h))
  have hval_neg : (u : ZMod p) ^ ((p - 1) / 2) = -1 :=
    (sq_eq_one_iff.mp hval_sq).resolve_left hval_ne1
  let a : ℕ := (u : ZMod p).val
  have ha_lt : a < p := ZMod.val_lt _
  have ha_cast : (a : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hleg : legendreSym p a = -1 := by
    apply (euler_neg_one_iff hp2 a).mp
    have hneg : ((p - 1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub]
    have hz : ((a ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, ha_cast, hval_neg, hneg]
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
    rwa [Nat.mod_eq_of_lt (Nat.sub_lt hp.pos zero_lt_one)] at hm
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at hleg; simp at hleg
  have ha1 : a ≠ 1 := by
    intro h1; rw [h1] at hleg; simp at hleg
  exact ⟨a, by omega, by omega, hleg⟩

/-- Theorem 1: The least positive quadratic nonresidue `n_p` is prime. -/
theorem prime_of_least_nonresidue {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hleast : IsLeastNonresidue p n) : n.Prime := by
  rcases hleast with ⟨hn1, hleg, hmin⟩
  have hp : p.Prime := Fact.out
  have hn_ne1 : n ≠ 1 := by
    intro h1; subst h1; simp at hleg
  have hn_lt_p : n < p := by
    obtain ⟨a, ha2, hap, haleg⟩ := exists_nonresidue (p := p) hp2
    by_contra hge
    exact absurd haleg (hmin a (by omega) (by omega))
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun d hd2 hdlt hdvd => ?_⟩
  obtain ⟨e, he⟩ := hdvd
  have he1 : 1 ≤ e := by nlinarith
  have helt : e < n := by nlinarith
  have hd_not_p : ¬ (p ∣ d) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have he_not_p : ¬ (p ∣ e) := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hd_nz : legendreSym p d ≠ 0 := by
    intro h0
    have hz : (d : ZMod p) = 0 := by simpa using (legendreSym.eq_zero_iff p d).mp h0
    exact hd_not_p ((ZMod.natCast_zmod_eq_zero_iff_dvd d p).mp hz)
  have he_nz : legendreSym p e ≠ 0 := by
    intro h0
    have hz : (e : ZMod p) = 0 := by simpa using (legendreSym.eq_zero_iff p e).mp h0
    exact he_not_p ((ZMod.natCast_zmod_eq_zero_iff_dvd e p).mp hz)
  have hd_one : legendreSym p d = 1 := by
    rcases legendreSym_cases (p := p) (d : ℤ) with h | h | h
    · exact h
    · exact absurd h (hmin d (by omega) hdlt)
    · exact absurd h hd_nz
  have he_one : legendreSym p e = 1 := by
    rcases legendreSym_cases (p := p) (e : ℤ) with h | h | h
    · exact h
    · exact absurd h (hmin e he1 helt)
    · exact absurd h he_nz
  have hmul : legendreSym p n = legendreSym p d * legendreSym p e := by
    rw [he, Nat.cast_mul, legendreSym.mul]
  rw [hd_one, he_one, mul_one] at hmul
  omega

/-- Computable primality test via `Nat.minFac`. -/
def isPrimeBool (n : ℕ) : Bool := decide (2 ≤ n) && (n.minFac == n)

lemma isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact Nat.prime_def_minFac.symm

/-- Executable prime-filtered bounded scan returning the first prime `l ≤ B` with
`l ^ ((p - 1) / 2) % p = p - 1`. -/
def scanPrimeNonresidue (p B : ℕ) : Option ℕ :=
  (List.range (B + 1)).find? fun l =>
    isPrimeBool l && (l ^ ((p - 1) / 2) % p == p - 1)

private lemma find?_eq_some_iff_sorted {P : ℕ → Bool} :
    ∀ {l : List ℕ} {n : ℕ}, l.Pairwise (· < ·) →
      (l.find? P = some n ↔ n ∈ l ∧ P n = true ∧ ∀ m ∈ l, m < n → P m = false)
  | [], _, _ => by simp
  | a :: t, n, hpw => by
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨halt, hpt⟩
    simp only [List.find?]
    cases hPa : P a
    · rw [find?_eq_some_iff_sorted hpt]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨hnt, hPn, hprev⟩
        refine ⟨Or.inr hnt, hPn, fun m hm hmn => ?_⟩
        rcases hm with rfl | hmt
        · exact hPa
        · exact hprev m hmt hmn
      · rintro ⟨rfl | hnt, hPn, hprev⟩
        · simp [hPa] at hPn
        · exact ⟨hnt, hPn, fun m hmt hmn => hprev m (Or.inr hmt) hmn⟩
    · simp only [Option.some.injEq, List.mem_cons]
      constructor
      · rintro rfl
        refine ⟨Or.inl rfl, hPa, fun m hm hma => ?_⟩
        rcases hm with rfl | hmt
        · omega
        · exact absurd (halt m hmt) (by omega)
      · rintro ⟨rfl | hnt, _, hprev⟩
        · rfl
        · have := hprev a (Or.inl rfl) (halt n hnt)
          simp [hPa] at this

/-- Theorem 2a: Exact specification of `scanPrimeNonresidue`: returning `some n` is
equivalent to `n` being the global least positive quadratic nonresidue AND `n ≤ B`. -/
theorem scanPrimeNonresidue_eq_some_iff {p B n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    scanPrimeNonresidue p B = some n ↔ IsLeastNonresidue p n ∧ n ≤ B := by
  unfold scanPrimeNonresidue
  rw [find?_eq_some_iff_sorted List.pairwise_lt_range]
  simp only [List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true, isPrimeBool_eq_true_iff,
    beq_iff_eq, euler_neg_one_iff hp2]
  constructor
  · rintro ⟨hnB, ⟨hnP, hleg⟩, hprev⟩
    refine ⟨⟨hnP.one_le, hleg, fun m hm1 hmn => ?_⟩, hnB⟩
    by_contra hm_leg
    classical
    have hex : ∃ a : ℕ, 1 ≤ a ∧ legendreSym p (a : ℤ) = -1 := ⟨m, hm1, hm_leg⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_le : k ≤ m := Nat.find_min' hex ⟨hm1, hm_leg⟩
    have hk_least : IsLeastNonresidue p k :=
      ⟨hk_spec.1, hk_spec.2, fun j hj1 hjk hjl => Nat.find_min hex hjk ⟨hj1, hjl⟩⟩
    have hk_prime : k.Prime := prime_of_least_nonresidue hp2 hk_least
    have hfail := hprev k (by omega) (by omega)
    have htrue : (isPrimeBool k && (k ^ ((p - 1) / 2) % p == p - 1)) = true := by
      simp only [Bool.and_eq_true, isPrimeBool_eq_true_iff, beq_iff_eq, euler_neg_one_iff hp2]
      exact ⟨hk_prime, hk_spec.2⟩
    rw [htrue] at hfail; cases hfail
  · rintro ⟨hleast, hnB⟩
    have hnP : n.Prime := prime_of_least_nonresidue hp2 hleast
    refine ⟨hnB, ⟨hnP, hleast.2.1⟩, fun m _ hmn => ?_⟩
    cases hb : (isPrimeBool m && (m ^ ((p - 1) / 2) % p == p - 1)) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, isPrimeBool_eq_true_iff, beq_iff_eq,
        euler_neg_one_iff hp2] at hb
      exact absurd hb.2 (hleast.2.2 m hb.1.one_le hmn)

/-- Theorem 2b: `scanPrimeNonresidue p B = none` iff no quadratic nonresidue lies in `[1, B]`. -/
theorem scanPrimeNonresidue_eq_none_iff {p B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    scanPrimeNonresidue p B = none ↔ ∀ a : ℕ, 1 ≤ a → a ≤ B → legendreSym p (a : ℤ) ≠ -1 := by
  constructor
  · intro hnone a ha1 haB haleg
    classical
    have hex : ∃ m : ℕ, 1 ≤ m ∧ legendreSym p (m : ℤ) = -1 := ⟨a, ha1, haleg⟩
    let k := Nat.find hex
    have hk_spec := Nat.find_spec hex
    have hk_le : k ≤ a := Nat.find_min' hex ⟨ha1, haleg⟩
    have hk_least : IsLeastNonresidue p k :=
      ⟨hk_spec.1, hk_spec.2, fun j hj1 hjk hjl => Nat.find_min hex hjk ⟨hj1, hjl⟩⟩
    have hsome := (scanPrimeNonresidue_eq_some_iff (B := B) hp2).mpr ⟨hk_least, by omega⟩
    rw [hnone] at hsome
    cases hsome
  · intro hno
    cases hres : scanPrimeNonresidue p B with
    | none => rfl
    | some n =>
      obtain ⟨hleast, hnB⟩ := (scanPrimeNonresidue_eq_some_iff hp2).mp hres
      exact absurd hleast.2.1 (hno n hleast.1 hnB)

/-- Corollary (GRH / explicit witness bound): given any bound `B` containing a quadratic
nonresidue, `scanPrimeNonresidue p B` returns `some n` where `n` is the global least
quadratic nonresidue. -/
theorem scanPrimeNonresidue_of_bound {p B : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hbound : ∃ a : ℕ, 1 ≤ a ∧ a ≤ B ∧ legendreSym p (a : ℤ) = -1) :
    ∃ n, scanPrimeNonresidue p B = some n ∧ IsLeastNonresidue p n := by
  cases hres : scanPrimeNonresidue p B with
  | none =>
    obtain ⟨a, ha1, haB, haleg⟩ := hbound
    exact absurd haleg ((scanPrimeNonresidue_eq_none_iff hp2).mp hres a ha1 haB)
  | some n =>
    exact ⟨n, rfl, ((scanPrimeNonresidue_eq_some_iff hp2).mp hres).1⟩

end Astra.Nonresidue
