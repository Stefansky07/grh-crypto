import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic

/-!
# Q4: Primitive Root Existence, Prime-Factor Criterion, and Executable Bounded Scan
Formalizes Astra's proof (`blog/astra_showcase/proofs/q04_primitive_root.md`):
- `orderOf_mul_coprime`: product of commuting elements of coprime orders.
- `exists_primitive_root`: unconditional existence of a primitive root in `[1, p - 1]`
  (covering `p = 2` as well).
- `orderOf_eq_sub_one_iff`: bidirectional prime-factor criterion for `orderOf a = p - 1`.
- Executable `scanPrimitiveRoot p factors B : Option ℕ` with exact iff specifications for
  `some g` (global least positive primitive root) and `none`, plus bounded & unconditional corollaries.
-/

namespace Astra.PrimitiveRoot

/-- Positive integer `a` represents a primitive root modulo `p`. -/
def IsPrimRootNat (p a : ℕ) : Prop :=
  (a : ZMod p) ≠ 0 ∧ orderOf (a : ZMod p) = p - 1

/-- Global least positive integer representing a primitive root modulo `p`. -/
def IsLeastPrimRoot (p g : ℕ) : Prop :=
  1 ≤ g ∧ IsPrimRootNat p g ∧ ∀ m : ℕ, 1 ≤ m → m < g → ¬ IsPrimRootNat p m

/-- Lemma: In a commutative monoid, coprime orders multiply. -/
theorem orderOf_mul_coprime {M : Type*} [CommMonoid M] {x y : M}
    (hcop : Nat.Coprime (orderOf x) (orderOf y)) :
    orderOf (x * y) = orderOf x * orderOf y :=
  (Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hcop

/-- Theorem 1 (Existence): Every prime `p` has a primitive root represented in `[1, p - 1]`. -/
theorem exists_primitive_root {p : ℕ} [Fact p.Prime] :
    ∃ g : ℕ, 1 ≤ g ∧ g ≤ p - 1 ∧ IsPrimRootNat p g := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_u : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  let g : ℕ := (u : ZMod p).val
  have hg_lt : g < p := ZMod.val_lt _
  have hg_cast : (g : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val _
  have hg_ne0 : (g : ZMod p) ≠ 0 := by rw [hg_cast]; exact u.ne_zero
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this, Nat.cast_zero] at hg_ne0
    exact hg_ne0 rfl
  have hord_g : orderOf (g : ZMod p) = p - 1 := by
    rw [hg_cast, ← Units.coeHom_apply, orderOf_injective (Units.coeHom (ZMod p)) Units.ext u, hord_u]
  exact ⟨g, hg_pos, by omega, hg_ne0, hord_g⟩

/-- Theorem 2 (Bidirectional prime-factor criterion): for nonzero `a : ZMod p`,
`orderOf a = p - 1` iff `a ^ ((p - 1) / l) ≠ 1` for every prime `l ∣ p - 1`. -/
theorem orderOf_eq_sub_one_iff {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    orderOf a = p - 1 ↔ ∀ l : ℕ, l.Prime → l ∣ p - 1 → a ^ ((p - 1) / l) ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hNpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  constructor
  · intro hord l hl hld hpow
    have hd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hd
    have hdiv_pos : 0 < (p - 1) / l := Nat.div_pos (Nat.le_of_dvd hNpos hld) hl.pos
    have hdiv_lt : (p - 1) / l < p - 1 := Nat.div_lt_self hNpos hl.one_lt
    exact absurd (Nat.le_of_dvd hdiv_pos hd) (by omega)
  · intro hall
    have htdvd : orderOf a ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    have htpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos htdvd hNpos
    by_contra hne
    have hlt : orderOf a < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd hNpos htdvd) hne
    have hq_gt1 : 1 < (p - 1) / orderOf a := by
      obtain ⟨q, hq⟩ := htdvd
      have : 1 < q := by nlinarith
      rwa [hq, Nat.mul_div_cancel_left _ htpos]
    let l := ((p - 1) / orderOf a).minFac
    have hlp : l.Prime := Nat.minFac_prime (by omega)
    have hlq : l ∣ (p - 1) / orderOf a := Nat.minFac_dvd _
    have hld : l ∣ p - 1 := hlq.trans (Nat.div_dvd_of_dvd htdvd)
    have ht_div : orderOf a ∣ (p - 1) / l := by
      obtain ⟨c, hc⟩ := hlq
      refine ⟨c, ?_⟩
      have hmul : orderOf a * (l * c) = p - 1 := by
        rw [← hc, Nat.mul_div_cancel' htdvd]
      exact Nat.div_eq_of_eq_mul_left hlp.pos (show p - 1 = (orderOf a * c) * l by
        rw [← hmul]; ring)
    exact hall l hlp hld (orderOf_dvd_iff_pow_eq_one.mp ht_div)

/-- Executable primality-factor check for `a` being a primitive root mod `p`. -/
def isPrimRootBool (p : ℕ) (factors : List ℕ) (a : ℕ) : Bool :=
  decide (a % p ≠ 0) && factors.all fun l => a ^ ((p - 1) / l) % p != 1

lemma isPrimRootBool_eq_true_iff {p : ℕ} [Fact p.Prime] {factors : List ℕ}
    (hfac : ∀ l, l ∈ factors ↔ l.Prime ∧ l ∣ p - 1) (a : ℕ) :
    isPrimRootBool p factors a = true ↔ IsPrimRootNat p a := by
  have hp : p.Prime := Fact.out
  unfold isPrimRootBool IsPrimRootNat
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  have hnz : a % p ≠ 0 ↔ (a : ZMod p) ≠ 0 := by
    rw [not_iff_not, ZMod.natCast_zmod_eq_zero_iff_dvd, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨ha, hall⟩
    have ha' : (a : ZMod p) ≠ 0 := hnz.mp ha
    refine ⟨ha', (orderOf_eq_sub_one_iff ha').mpr fun l hl hld hpow => ?_⟩
    have hmem : l ∈ factors := (hfac l).mpr ⟨hl, hld⟩
    apply hall l hmem
    have hcast : ((a ^ ((p - 1) / l) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      simpa using hpow
    have hmod := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / l)) 1 p).mp hcast
    rwa [Nat.mod_eq_of_lt hp.one_lt] at hmod
  · rintro ⟨ha', hord⟩
    refine ⟨hnz.mpr ha', fun l hmem hmod => ?_⟩
    obtain ⟨hl, hld⟩ := (hfac l).mp hmem
    have hpow : (a : ZMod p) ^ ((p - 1) / l) = 1 := by
      rw [← Nat.cast_pow]
      have hcast := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / l)) 1 p).mpr
        (by rw [hmod, Nat.mod_eq_of_lt hp.one_lt])
      simpa using hcast
    exact (orderOf_eq_sub_one_iff ha').mp hord l hl hld hpow

/-- Executable ascending bounded scan in `[1, min B (p - 1)]` for the least primitive root. -/
def scanPrimitiveRoot (p : ℕ) (factors : List ℕ) (B : ℕ) : Option ℕ :=
  (List.range (min B (p - 1) + 1)).find? fun a =>
    decide (1 ≤ a) && isPrimRootBool p factors a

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

/-- Theorem 3a: Exact specification of `scanPrimitiveRoot`: returning `some g` is equivalent to
`g` being the global least positive primitive root AND `g ≤ B`. -/
theorem scanPrimitiveRoot_eq_some_iff {p B g : ℕ} [Fact p.Prime] {factors : List ℕ}
    (hfac : ∀ l, l ∈ factors ↔ l.Prime ∧ l ∣ p - 1) :
    scanPrimitiveRoot p factors B = some g ↔ IsLeastPrimRoot p g ∧ g ≤ B := by
  unfold scanPrimitiveRoot
  rw [find?_eq_some_iff_sorted List.pairwise_lt_range]
  simp only [List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true, decide_eq_true_eq,
    isPrimRootBool_eq_true_iff hfac]
  constructor
  · rintro ⟨hg_min, ⟨hg1, hg_prim⟩, hprev⟩
    refine ⟨⟨hg1, hg_prim, fun m hm1 hmg hm_prim => ?_⟩, le_trans hg_min (min_le_left _ _)⟩
    have hfail := hprev m (by omega) hmg
    have htrue : (decide (1 ≤ m) && isPrimRootBool p factors m) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimRootBool_eq_true_iff hfac]
      exact ⟨hm1, hm_prim⟩
    rw [htrue] at hfail; cases hfail
  · rintro ⟨hleast, hgB⟩
    have hg_le_p : g ≤ p - 1 := by
      obtain ⟨r, hr1, hrp, hrprim⟩ := exists_primitive_root (p := p)
      by_contra hgt
      exact absurd hrprim (hleast.2.2 r hr1 (by omega))
    refine ⟨le_min hgB hg_le_p, ⟨hleast.1, hleast.2.1⟩, fun m _ hmg => ?_⟩
    cases hb : (decide (1 ≤ m) && isPrimRootBool p factors m) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, isPrimRootBool_eq_true_iff hfac] at hb
      exact absurd hb.2 (hleast.2.2 m hb.1 hmg)

/-- Theorem 3b: `scanPrimitiveRoot` returns `none` iff no primitive root lies in `[1, B]`. -/
theorem scanPrimitiveRoot_eq_none_iff {p B : ℕ} [Fact p.Prime] {factors : List ℕ}
    (hfac : ∀ l, l ∈ factors ↔ l.Prime ∧ l ∣ p - 1) :
    scanPrimitiveRoot p factors B = none ↔ ∀ a : ℕ, 1 ≤ a → a ≤ B → ¬ IsPrimRootNat p a := by
  constructor
  · intro hnone a ha1 haB haprim
    classical
    have hex : ∃ m : ℕ, 1 ≤ m ∧ IsPrimRootNat p m := ⟨a, ha1, haprim⟩
    let g := Nat.find hex
    have hg_spec := Nat.find_spec hex
    have hg_le : g ≤ a := Nat.find_min' hex ⟨ha1, haprim⟩
    have hg_least : IsLeastPrimRoot p g :=
      ⟨hg_spec.1, hg_spec.2, fun j hj1 hjg hjprim => Nat.find_min hex hjg ⟨hj1, hjprim⟩⟩
    have hsome := (scanPrimitiveRoot_eq_some_iff (B := B) hfac).mpr ⟨hg_least, by omega⟩
    rw [hnone] at hsome; cases hsome
  · intro hno
    cases hres : scanPrimitiveRoot p factors B with
    | none => rfl
    | some g =>
      obtain ⟨hleast, hgB⟩ := (scanPrimitiveRoot_eq_some_iff hfac).mp hres
      exact absurd hleast.2.1 (hno g hleast.1 hgB)

/-- Theorem 3c (GRH / explicit bound): under any witness bound `B` containing a primitive root,
`scanPrimitiveRoot` returns `some g` where `g` is the global least positive primitive root. -/
theorem scanPrimitiveRoot_of_bound {p B : ℕ} [Fact p.Prime] {factors : List ℕ}
    (hfac : ∀ l, l ∈ factors ↔ l.Prime ∧ l ∣ p - 1)
    (hbound : ∃ b : ℕ, 1 ≤ b ∧ b ≤ B ∧ IsPrimRootNat p b) :
    ∃ g, scanPrimitiveRoot p factors B = some g ∧ IsLeastPrimRoot p g := by
  cases hres : scanPrimitiveRoot p factors B with
  | none =>
    obtain ⟨b, hb1, hbB, hbprim⟩ := hbound
    exact absurd hbprim ((scanPrimitiveRoot_eq_none_iff hfac).mp hres b hb1 hbB)
  | some g =>
    exact ⟨g, rfl, ((scanPrimitiveRoot_eq_some_iff hfac).mp hres).1⟩

/-- Unconditional corollary: with `B = p - 1`, `scanPrimitiveRoot` always returns the global
least positive primitive root (including `p = 2`, returning `some 1`). -/
theorem scanPrimitiveRoot_unconditional {p : ℕ} [Fact p.Prime] {factors : List ℕ}
    (hfac : ∀ l, l ∈ factors ↔ l.Prime ∧ l ∣ p - 1) :
    ∃ g, scanPrimitiveRoot p factors (p - 1) = some g ∧ IsLeastPrimRoot p g :=
  scanPrimitiveRoot_of_bound hfac exists_primitive_root

end Astra.PrimitiveRoot
