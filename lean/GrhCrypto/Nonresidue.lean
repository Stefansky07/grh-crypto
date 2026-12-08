import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Least quadratic non-residues

The GRH bound is deliberately not assumed here. Instead, `BoundedNonresidue`
takes the existence of a non-residue at most `B` as an explicit hypothesis.
The `Nat.find` construction models the terminating prime-candidate scan.
-/

namespace Nonresidue

open ZMod

def IsNonresidue (p n : ℕ) [Fact p.Prime] : Prop := legendreSym p (n : ℤ) = -1

def BoundedNonresidue (p B n : ℕ) [Fact p.Prime] : Prop :=
  2 ≤ n ∧ n ≤ B ∧ IsNonresidue p n ∧
    ∀ m : ℕ, 2 ≤ m → m < n → ¬ IsNonresidue p m

theorem exists_bounded_nonresidue {p B : ℕ} [Fact p.Prime]
    (h : ∃ n : ℕ, 2 ≤ n ∧ n ≤ B ∧ IsNonresidue p n) :
    ∃ n : ℕ, BoundedNonresidue p B n := by
  classical
  let n := Nat.find h
  refine ⟨n, ?_⟩
  obtain ⟨hn2, hnB, hns⟩ := Nat.find_spec h
  refine ⟨hn2, hnB, hns, ?_⟩
  intro m hm2 hmn hm
  exact Nat.find_min h hmn ⟨hm2, le_trans hmn.le hnB, hm⟩

theorem bounded_nonresidue_unique {p B n k : ℕ} [Fact p.Prime]
    (hn : BoundedNonresidue p B n) (hk : BoundedNonresidue p B k) : n = k := by
  rcases hn with ⟨hn2, _, hnr, hminn⟩
  rcases hk with ⟨hk2, _, hkr, hmink⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hmink n hn2 hlt hnr
  · exact hminn k hk2 hgt hkr

theorem prime_of_isNonresidue_of_minimal {p n : ℕ} [Fact p.Prime]
    (hn2 : 2 ≤ n) (hn : IsNonresidue p n)
    (hmin : ∀ m : ℕ, 2 ≤ m → m < n → ¬ IsNonresidue p m) : n.Prime := by
  let d := n.minFac
  have hn1 : n ≠ 1 := by omega
  have hd : d.Prime := Nat.minFac_prime hn1
  have hd2 : 2 ≤ d := hd.two_le
  have hdvd : d ∣ n := Nat.minFac_dvd n
  have hnpos : 0 < n := by omega
  have hdpos : 0 < d := hd.pos
  have hdle : d ≤ n := Nat.minFac_le hnpos
  have hns : legendreSym p (n : ℤ) = -1 := hn
  have hdvdZ : ((n / d : ℕ) : ℤ) * (d : ℤ) = (n : ℤ) := by
    have hnat : n / d * d = n := by
      rw [Nat.mul_comm, Nat.mul_div_cancel_left' hdvd]
    exact_mod_cast hnat
  have hfactor : legendreSym p (n / d : ℕ) * legendreSym p d = -1 := by
    rw [← legendreSym.mul p (n / d : ℕ) d, hdvdZ]
    exact hns
  have hrightne : legendreSym p d ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hfactor
    omega
  have hleftne : legendreSym p (n / d : ℕ) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hfactor
    omega
  have hrightZ : (((d : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    exact hrightne ((legendreSym.eq_zero_iff p d).2 hz)
  have hleftZ : (((n / d : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    exact hleftne ((legendreSym.eq_zero_iff p (n / d : ℕ)).2 hz)
  have hleft_cases : legendreSym p (n / d : ℕ) = 1 ∨
      legendreSym p (n / d : ℕ) = -1 :=
    legendreSym.eq_one_or_neg_one p hleftZ
  have hmpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hnpos hdvd) hdpos
  have hmlt : n / d < n := Nat.div_lt_self hnpos (by omega : 1 < d)
  have hdne : legendreSym p d = -1 := by
    rcases (show n / d = 1 ∨ 2 ≤ n / d by omega) with hm1 | hm2
    · have hone : legendreSym p (n / d : ℕ) = 1 := by
        rw [hm1]
        exact legendreSym.at_one p
      rw [hone, one_mul] at hfactor
      exact hfactor
    · have hleft_not : legendreSym p (n / d : ℕ) ≠ -1 :=
        hmin (n / d) hm2 hmlt
      rcases hleft_cases with hone | hminus
      · rw [hone, one_mul] at hfactor
        exact hfactor
      · exact (hleft_not hminus).elim
  have hdn : d = n := by
    rcases lt_or_eq_of_le hdle with hdlt | hdn
    · exact False.elim (hmin d hd2 hdlt hdne)
    · exact hdn
  rw [← hdn]
  exact hd

/-- The minimal non-residue in `[2, B]` is prime. -/
theorem prime_of_bounded_nonresidue {p B n : ℕ} [Fact p.Prime]
    (hn : BoundedNonresidue p B n) : n.Prime :=
  prime_of_isNonresidue_of_minimal hn.1 hn.2.2.1 hn.2.2.2

/-- Explicit existence within a real bound implies termination of the bounded scan. -/
theorem scan_terminates_of_existence {p B : ℕ} [Fact p.Prime]
    (h : ∃ m : ℕ, 2 ≤ m ∧ m ≤ B ∧ IsNonresidue p m) :
    ∃ n : ℕ, BoundedNonresidue p B n ∧ n.Prime := by
  obtain ⟨n, hn⟩ := exists_bounded_nonresidue h
  exact ⟨n, hn, prime_of_bounded_nonresidue hn⟩

/-- GRH is used only as an explicit existence hypothesis. -/
theorem minimal_nonresidue_lt_log_sq {p n : ℕ} [Fact p.Prime]
    (hn2 : 2 ≤ n) (hn : IsNonresidue p n)
    (hmin : ∀ m : ℕ, 2 ≤ m → m < n → ¬ IsNonresidue p m)
    (hGRH : ∃ m : ℕ, 2 ≤ m ∧ (m : ℝ) < (Real.log p) ^ 2 ∧ IsNonresidue p m) :
    (n : ℝ) < (Real.log p) ^ 2 := by
  obtain ⟨m, hm2, hmB, hm⟩ := hGRH
  obtain ⟨k, hk⟩ := exists_bounded_nonresidue
    (p := p) (B := m) ⟨m, hm2, le_rfl, hm⟩
  have hnm : n ≤ m := le_of_not_gt (fun hmn => hmin m hm2 hmn hm)
  have hkn : k = n := bounded_nonresidue_unique hk
    ⟨hn2, hnm, hn, hmin⟩
  rw [← hkn]
  exact lt_of_le_of_lt (by exact_mod_cast hk.2.1) hmB

end Nonresidue
