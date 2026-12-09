import GrhCrypto.NTT
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Higher roots over prime fields

The Euler criterion identifies prime-power residues without any GRH hypothesis.
The discrete-log representation is supplied by a primitive root, whose existence
is unconditional for the multiplicative group of a prime field.
-/

namespace KthRoot

/-- The prime residue criterion, including the forward implication. -/
theorem prime_residue_iff {p ℓ : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) (hℓ : ℓ.Prime) (hdvd : ℓ ∣ p - 1) :
    (∃ x : ZMod p, x ^ ℓ = a) ↔ a ^ ((p - 1) / ℓ) = 1 := by
  obtain ⟨g, hg⟩ := NTT.exists_primitive_root p Fact.out
  have hp : p.Prime := Fact.out
  have hprim : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    rw [← hg]
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.orderOf g)
  have hprod : p - 1 = ℓ * ((p - 1) / ℓ) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hf : 0 < (p - 1) / ℓ :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd) hℓ.pos
  letI : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  obtain ⟨i, hi, hai⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one hprim
    (ZMod.pow_card_sub_one_eq_one ha)
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ≠ 0 := by
      intro hx
      apply ha
      simp [hx, hℓ.ne_zero]
    calc
      (x ^ ℓ) ^ ((p - 1) / ℓ) = x ^ (ℓ * ((p - 1) / ℓ)) :=
        (pow_mul x ℓ ((p - 1) / ℓ)).symm
      _ = x ^ (p - 1) := by rw [Nat.mul_div_cancel' hdvd]
      _ = 1 := ZMod.pow_card_sub_one_eq_one hx
  · intro hres
    have hdvd_i : ℓ ∣ i := by
      have hres' : ((g : ZMod p) ^ i) ^ ((p - 1) / ℓ) = 1 := by
        have hcomm : ((g : ZMod p) ^ i) ^ ((p - 1) / ℓ) =
            ((g : ZMod p) ^ ((p - 1) / ℓ)) ^ i := by
          calc
            ((g : ZMod p) ^ i) ^ ((p - 1) / ℓ) =
                (g : ZMod p) ^ (i * ((p - 1) / ℓ)) :=
              (pow_mul (g : ZMod p) i ((p - 1) / ℓ)).symm
            _ = (g : ZMod p) ^ (((p - 1) / ℓ) * i) := by rw [Nat.mul_comm]
            _ = ((g : ZMod p) ^ ((p - 1) / ℓ)) ^ i :=
              pow_mul (g : ZMod p) ((p - 1) / ℓ) i
        calc
          ((g : ZMod p) ^ i) ^ ((p - 1) / ℓ) = a ^ ((p - 1) / ℓ) :=
            congrArg (fun y : ZMod p => y ^ ((p - 1) / ℓ)) hai
          _ = 1 := hres
      have hd : p - 1 ∣ i * ((p - 1) / ℓ) := by
        rw [← hprim.pow_eq_one_iff_dvd]
        have hflat : (g : ZMod p) ^ (i * ((p - 1) / ℓ)) = 1 := by
          calc
            (g : ZMod p) ^ (i * ((p - 1) / ℓ)) = ((g : ZMod p) ^ i) ^ ((p - 1) / ℓ) :=
              pow_mul (g : ZMod p) i ((p - 1) / ℓ)
            _ = 1 := hres'
        exact hflat
      have hd' : ℓ * ((p - 1) / ℓ) ∣ i * ((p - 1) / ℓ) := hprod ▸ hd
      exact (Nat.mul_dvd_mul_iff_right hf).mp hd'
    obtain ⟨j, rfl⟩ := hdvd_i
    refine ⟨(g : ZMod p) ^ j, ?_⟩
    calc
      ((g : ZMod p) ^ j) ^ ℓ = (g : ZMod p) ^ (j * ℓ) := by rw [pow_mul]
      _ = (g : ZMod p) ^ (ℓ * j) := by rw [Nat.mul_comm]
      _ = a := hai

end KthRoot
