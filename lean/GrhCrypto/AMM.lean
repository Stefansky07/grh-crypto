import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace AMM

variable {G : Type*} [CommGroup G]

/-- A reference decoder for a single order-q discrete logarithm. -/
def digit [DecidableEq G] (q : ℕ) (u y : G) : ℕ :=
  let hits := (Finset.range q).filter (fun i => u ^ i = y)
  if h : hits.Nonempty then hits.min' h else 0

theorem digit_correct [DecidableEq G] {q i : ℕ} {u : G}
    (hu : IsPrimitiveRoot u q) (hi : i < q) : digit q u (u ^ i) = i := by
  let hits := (Finset.range q).filter (fun j => u ^ j = u ^ i)
  have hn : hits.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, rfl⟩⟩
  have hm := Finset.mem_filter.mp (Finset.min'_mem hits hn)
  exact (dif_pos hn).trans (hu.pow_inj (Finset.mem_range.mp hm.1) hi hm.2)

/-- For an order-q base the first matching giant block is s / W, and
its unique baby exponent is s % W, including an incomplete final block. -/
theorem bsgs_digit_spec {q W s : ℕ} {u : G} (hu : IsPrimitiveRoot u q)
    (hW : 0 < W) (hWq : W ≤ q) (hs : s < q) :
    (∀ j < W, u ^ s / u ^ (s / W * W) = u ^ j ↔ j = s % W) ∧
    (∀ i < s / W, ∀ j < W, u ^ s / u ^ (i * W) ≠ u ^ j) := by
  have hmod := Nat.mod_lt s hW
  have hsplit : s % W + s / W * W = s := by
    simpa [Nat.mul_comm] using Nat.mod_add_div s W
  have hc : u ^ s / u ^ (s / W * W) = u ^ (s % W) := by
    apply div_eq_iff_eq_mul.mpr
    rw [← pow_add, hsplit]
  constructor
  · intro j hj
    rw [hc]
    constructor
    · intro he
      exact (hu.pow_inj (hmod.trans_le hWq) (hj.trans_le hWq) he).symm
    · rintro rfl
      rfl
  · intro i hi j hj he
    have hle := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hi)
    have hlt : j + i * W < s := by
      rw [Nat.succ_mul] at hle
      omega
    have hpow := div_eq_iff_eq_mul.mp he
    rw [← pow_add] at hpow
    exact hlt.ne (hu.pow_inj hs (hlt.trans hs) hpow).symm

/-- Strip the low digit, divide the residual by its contribution, and recurse
with the q-th power of the base. The order of the base is q^h. -/
def digitLog (decode : G → G → ℕ) (q : ℕ) : ℕ → G → G → ℕ
  | 0, _, _ => 0
  | h + 1, b, y =>
    let j := decode (b ^ (q ^ h)) (y ^ (q ^ h))
    j + q * digitLog decode q h (b ^ q) (y / b ^ j)

theorem digitLog_correct {decode : G → G → ℕ} {q : ℕ} (hq : 0 < q)
    (hd : ∀ {u : G} {i : ℕ}, IsPrimitiveRoot u q → i < q → decode u (u ^ i) = i)
    (h : ℕ) {b : G} (hb : IsPrimitiveRoot b (q ^ h)) {s : ℕ} (hs : s < q ^ h) :
    digitLog decode q h b (b ^ s) = s := by
  induction h generalizing b s with
  | zero => simp_all [digitLog]
  | succ h ih =>
    have hu := hb.pow (pow_pos hq _) (pow_succ q h)
    have hb' := hb.pow (pow_pos hq _) (pow_succ' q h)
    have split := Nat.mod_add_div s q
    have hrem : b ^ s / b ^ (s % q) = (b ^ q) ^ (s / q) := by
      conv_lhs => lhs; rw [← split, pow_add, pow_mul]
      simp
    have hprobe : (b ^ s) ^ (q ^ h) = (b ^ (q ^ h)) ^ (s % q) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      conv_lhs => rw [← split, pow_add, pow_mul, hu.pow_eq_one, one_pow, mul_one]
    have hquot : s / q < q ^ h := (Nat.div_lt_iff_lt_mul hq).2 (by simpa [pow_succ] using hs)
    simp only [digitLog, hprobe, hd hu (Nat.mod_lt _ hq), hrem, ih hb' hquot]
    exact split

/-- The AMM update uses g = c^f, q*x = 1 + f*w, and T = next log. -/
def update (r g : G) (x w T : ℕ) := r ^ x / g ^ (w * T)

theorem update_spec {r g : G} {q f w x T : ℕ}
    (hx : q * x = 1 + f * w) (hr : r ^ f = g ^ (q * T)) :
    (update r g x w T) ^ q = r ∧ (update r g x w T) ^ f = g ^ T := by
  constructor
  · rw [update, div_pow, div_eq_iff_eq_mul, ← pow_mul, Nat.mul_comm x q, hx, pow_add, pow_one,
        pow_mul, hr, ← pow_mul, ← pow_mul]
    congr 2; ring
  · rw [update, div_pow, div_eq_iff_eq_mul, ← pow_mul, Nat.mul_comm x f, pow_mul, hr,
        ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    calc
      q * T * x = T * (q * x) := by ring
      _ = T + w * T * f := by rw [hx]; ring

/-- At depth e the current projection is g^(q^e*t). -/
def liftRoot (q x w t : ℕ) (g : G) : ℕ → G → G
  | 0, r => r
  | e + 1, r => liftRoot q x w t g e (update r g x w (q ^ e * t))

theorem liftRoot_spec {q f x w t : ℕ} {g : G} (hx : q * x = 1 + f * w)
    (e : ℕ) {r : G} (hr : r ^ f = g ^ (q ^ e * t)) :
    (liftRoot q x w t g e r) ^ (q ^ e) = r ∧
    (liftRoot q x w t g e r) ^ f = g ^ t := by
  induction e generalizing r with
  | zero => simpa [liftRoot] using hr
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc] at hr
    obtain ⟨hroot, hproj⟩ := update_spec hx hr
    obtain ⟨hiter, hlast⟩ := ih hproj
    exact ⟨by simpa only [liftRoot, pow_succ q e, pow_mul, hiter] using hroot, hlast⟩

/-- Projecting a q-nonresidue gives the full q-primary order. -/
theorem nonresidue_order {p q f v : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    {c : (ZMod p)ˣ} (hn : p - 1 = f * q ^ (v + 1))
    (hc : c ^ ((p - 1) / q) ≠ 1) : IsPrimitiveRoot (c ^ f) (q ^ (v + 1)) := by
  have he : (p - 1) / q = f * q ^ v := by
    rw [hn, pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ hq.out.pos]
  have ho : orderOf (c ^ f) = q ^ (v + 1) := by
    apply orderOf_eq_prime_pow
    · rwa [← pow_mul, ← he]
    · rw [← pow_mul, ← hn, ZMod.units_pow_card_sub_one_eq_one]
  rw [← ho]
  exact IsPrimitiveRoot.orderOf _

/-- e is the requested number of extractions, h the number of log digits. -/
def primePowerRoot [DecidableEq G] (q f e h x w : ℕ) (a c : G) : G :=
  let g := c ^ f
  let t := digitLog (digit q) q h (g ^ (q ^ e)) (a ^ f)
  liftRoot q x w t g e a

theorem primePowerRoot_correct {p q f v e h x w : ℕ} [Fact p.Prime] [hq : Fact q.Prime]
    (a c : (ZMod p)ˣ) (hn : p - 1 = f * q ^ (v + 1)) (hs : v + 1 = e + h)
    (hc : c ^ ((p - 1) / q) ≠ 1) (ha : a ^ ((p - 1) / q ^ e) = 1)
    (hx : q * x = 1 + f * w) :
    (primePowerRoot q f e h x w a c) ^ (q ^ e) = a := by
  have hg := nonresidue_order hn hc
  have hb := hg.pow (pow_pos hq.out.pos _) (by rw [hs, pow_add])
  letI : NeZero (q ^ h) := ⟨(pow_pos hq.out.pos h).ne'⟩
  have he : (p - 1) / q ^ e = f * q ^ h := by
    rw [hn, hs, pow_add, Nat.mul_comm (q ^ e), ← Nat.mul_assoc,
      Nat.mul_div_cancel _ (pow_pos hq.out.pos _)]
  obtain ⟨s, hbound, hrep⟩ := hb.eq_pow_of_mem_rootsOfUnity
    ((mem_rootsOfUnity _ _).mpr (show (a ^ f) ^ (q ^ h) = 1 by rwa [← pow_mul, ← he]))
  have hlog : digitLog (digit q) q h ((c ^ f) ^ (q ^ e)) (a ^ f) = s := by
    rw [← hrep]
    exact digitLog_correct hq.out.pos (fun hu hi => digit_correct hu hi) h hb hbound
  simp only [primePowerRoot, hlog]
  exact (liftRoot_spec (r := a) (g := c ^ f) (t := s) hx e (by rw [pow_mul, hrep])).1

/-- Apply one local extractor per prime-power factor, in the supplied order. -/
def extractFactors (extract : ℕ → G → G) : List ℕ → G → G
  | [], a => a
  | Q :: rest, a => extractFactors extract rest (extract Q a)

/-- With n = m * product(parts), a^m = 1 suffices for every subsequent
Euler test, regardless of which valid root the preceding call chose. -/
theorem extractFactors_correct (extract : ℕ → G → G) (parts : List ℕ)
    {a : G} {n m : ℕ} (hn : n = m * parts.prod) (ha : a ^ m = 1)
    (hparts : ∀ Q ∈ parts, 0 < Q)
    (localRoot : ∀ Q ∈ parts, ∀ y : G, y ^ (n / Q) = 1 → (extract Q y) ^ Q = y) :
    (extractFactors extract parts a) ^ parts.prod = a := by
  induction parts generalizing a m with
  | nil => simp [extractFactors]
  | cons Q rest ih =>
    have hQ := hparts Q (by simp)
    have hsplit : n = m * rest.prod * Q := by rw [hn, List.prod_cons]; ring
    have hd : n / Q = m * rest.prod := by rw [hsplit, Nat.mul_div_cancel _ hQ]
    have hroot := localRoot Q (by simp) a (by rw [hd, pow_mul, ha, one_pow])
    have hn' : n = (Q * m) * rest.prod := by rw [hsplit]; ring
    have hnext : (extract Q a) ^ (Q * m) = 1 := by rw [pow_mul, hroot, ha]
    have htail := ih hn' hnext (fun R hR => hparts R (List.mem_cons_of_mem _ hR))
      (fun R hR => localRoot R (List.mem_cons_of_mem _ hR))
    simpa only [extractFactors, List.prod_cons, Nat.mul_comm Q rest.prod, pow_mul, htail]
      using hroot

/-- Remove the part of k/d invertible modulo (p-1)/d. -/
theorem exponentLift_correct {r a : G} {d m k₀ s l : ℕ}
    (hr : r ^ d = a) (ha : a ^ m = 1) (hs : s * k₀ = 1 + m * l) :
    (r ^ s) ^ (d * k₀) = a := by
  rw [← pow_mul, show s * (d * k₀) = d * (s * k₀) by ring, pow_mul, hr, hs,
    pow_add, pow_one, pow_mul, ha, one_pow, mul_one]

end AMM
