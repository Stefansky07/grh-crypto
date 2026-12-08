import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tonelli–Shanks 单步更新的正确性

对非零平方剩余 `a`，写 `p - 1 = 2^s * q`（`q` 为奇数），取非剩余 `z`，令

    m = s,   c = z^q,   t = a^q,   r = a^((q+1)/2)

算法维护三个不变量：

    (I1)  r ^ 2 = a * t
    (I2)  orderOf c = 2 ^ m
    (I3)  t ^ (2 ^ (m - 1)) = 1

当 `t ≠ 1` 时，取使 `t ^ (2 ^ i) = 1` 的最小 `i`，令 `b = c ^ (2 ^ (m - i - 1))`，
更新 `(r, t, c, m) ↦ (r * b, t * b ^ 2, b ^ 2, i)`。

本文件证明：

* `exists_min_i`：这样的 `i` 存在，且 `1 ≤ i < m`。
  `i < m` 正是 `m - i - 1` 在 `ℕ` 减法下有意义的原因：
  由 `1 ≤ i` 与 `i ≤ m - 1` 得 `2 ≤ m`，故 `i + 1 ≤ m`。
* `pow_two_pow_pred_eq_neg_one`：阶为 `2^i` 的元素，其 `2^(i-1)` 次幂是 `-1`。
* `tonelli_step`：三个不变量在一次更新后全部保持。
* `tonelli_step'`：把上面三者合起来，即文档中的「② 单步更新」。

全部在单位群 `(ZMod p)ˣ` 中进行，从而自动排除 0。

在本目录运行 `lake build TonelliShanks` 可编译证明和算例。
-/

namespace TonelliShanks

variable {p : ℕ} [Fact p.Prime]

/-! ### 小工具 -/

/-- `2 ≠ 0` in `ZMod p`，只要 `p ≠ 2`。 -/
lemma two_ne_zero (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp h
  have hp : Nat.Prime p := Fact.out
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact hp.ne_one h1
  · exact hp2 h2

/-- `-1 ≠ 1` in `ZMod p`，只要 `p ≠ 2`。 -/
lemma neg_one_ne_one (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  intro h
  apply two_ne_zero hp2
  calc (2 : ZMod p) = 1 - (-1) := by ring
    _ = 1 - 1 := by rw [h]
    _ = 0 := sub_self 1

/-- `-1 ≠ 1` in `(ZMod p)ˣ`。 -/
lemma neg_one_ne_one_units (hp2 : p ≠ 2) : (-1 : (ZMod p)ˣ) ≠ 1 := by
  intro h
  apply neg_one_ne_one hp2
  simpa using congrArg Units.val h

/-- `2^(i-1) * 2 = 2^i`，当 `1 ≤ i`。这是把「升一次平方」和「升一次幂」对上的关键。 -/
lemma two_pow_pred_mul_two {i : ℕ} (hi : 1 ≤ i) : 2 ^ (i - 1) * 2 = 2 ^ i := by
  calc 2 ^ (i - 1) * 2 = 2 ^ (i - 1) * 2 ^ 1 := by rw [pow_one]
    _ = 2 ^ (i - 1 + 1) := by rw [← pow_add]
    _ = 2 ^ i := by rw [Nat.sub_add_cancel hi]

/-- 单位群中的 `y ^ 2 = 1` 只有两个解 `1` 和 `-1`。

一般交换群里不成立（可能有多个对合元），但 `(ZMod p)ˣ` 来自整环，
所以可以搬回 `ZMod p` 用 `sq_eq_one_iff`。 -/
lemma sq_eq_one_iff_units (y : (ZMod p)ˣ) : y ^ 2 = 1 ↔ y = 1 ∨ y = -1 := by
  constructor
  · intro h
    have h' : (y : ZMod p) ^ 2 = 1 := by simpa using congrArg Units.val h
    rcases sq_eq_one_iff.mp h' with h1 | h1
    · left;  ext; simpa using h1
    · right; ext; simpa using h1
  · rintro (rfl | rfl) <;> simp

/-! ### 最小 `i` 的存在性与 `i < m` -/

/-- 不变量 (I3) 与 `t ≠ 1` 一起，保证存在 `i` 满足 `1 ≤ i < m`、
`t ^ (2^i) = 1` 且 `i` 最小。 -/
lemma exists_min_i {t : (ZMod p)ˣ} {m : ℕ} (hm : 1 ≤ m)
    (hinv3 : t ^ (2 ^ (m - 1)) = 1) (ht : t ≠ 1) :
    ∃ i, 1 ≤ i ∧ i < m ∧ t ^ (2 ^ i) = 1 ∧ ∀ j < i, t ^ (2 ^ j) ≠ 1 := by
  classical
  have hex : ∃ i, t ^ (2 ^ i) = 1 := ⟨m - 1, hinv3⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  · by_contra h
    have h0 : Nat.find hex = 0 := by omega
    have hs := Nat.find_spec hex
    rw [h0, pow_zero, pow_one] at hs
    exact ht hs
  · have hle : Nat.find hex ≤ m - 1 := Nat.find_min' hex hinv3
    omega

/-! ### 阶为 `2^i` 的元素 -/

/-- 阶恰为 `2^i` 的元素，其 `2^(i-1)` 次幂必为 `-1`。

理由：它的平方是 `1`，所以只能是 `1` 或 `-1`；若是 `1` 则阶整除 `2^(i-1)`，
与阶为 `2^i` 矛盾。 -/
lemma pow_two_pow_pred_eq_neg_one {x : (ZMod p)ˣ} {i : ℕ} (hi : 1 ≤ i)
    (hx : orderOf x = 2 ^ i) : x ^ (2 ^ (i - 1)) = -1 := by
  have hsq : (x ^ (2 ^ (i - 1))) ^ 2 = 1 := by
    rw [← pow_mul, two_pow_pred_mul_two hi, ← hx, pow_orderOf_eq_one]
  rcases (sq_eq_one_iff_units _).mp hsq with h1 | h1
  · exfalso
    have hdvd : orderOf x ∣ 2 ^ (i - 1) := orderOf_dvd_iff_pow_eq_one.mpr h1
    rw [hx] at hdvd
    have hlt : 2 ^ (i - 1) < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hle : 2 ^ i ≤ 2 ^ (i - 1) := Nat.le_of_dvd (by positivity) hdvd
    omega
  · exact h1

/-! ### 单步更新保持三个不变量 -/

/-- **单步更新**。设 `b = c ^ (2^(m-i-1))`，更新 `(r, t, c, m) ↦ (r*b, t*b^2, b^2, i)`，
则三个不变量在新状态下全部成立。 -/
theorem tonelli_step {a r t c : (ZMod p)ˣ} {m i : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i < m)
    (hinv1 : r ^ 2 = a * t)
    (hinv2 : orderOf c = 2 ^ m)
    (ht : t ^ (2 ^ i) = 1)
    (hmin : ∀ j < i, t ^ (2 ^ j) ≠ 1) :
    let b := c ^ (2 ^ (m - i - 1))
    (r * b) ^ 2 = a * (t * b ^ 2) ∧
    orderOf (b ^ 2) = 2 ^ i ∧
    (t * b ^ 2) ^ (2 ^ (i - 1)) = 1 := by
  intro b
  -- b 的阶：orderOf b = 2^m / gcd(2^m, 2^(m-i-1)) = 2^m / 2^(m-i-1) = 2^(i+1)
  have hordb : orderOf b = 2 ^ (i + 1) := by
    change orderOf (c ^ (2 ^ (m - i - 1))) = 2 ^ (i + 1)
    rw [orderOf_pow, hinv2]
    have hdvd : 2 ^ (m - i - 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    rw [Nat.gcd_eq_right hdvd]
    have hm_eq : m - i - 1 + (i + 1) = m := by omega
    have hpow : 2 ^ m = 2 ^ (m - i - 1) * 2 ^ (i + 1) := by
      rw [← pow_add, hm_eq]
    rw [hpow, Nat.mul_div_right _ (by positivity)]
  -- b^2 的阶：orderOf (b^2) = 2^(i+1) / gcd(2^(i+1), 2) = 2^(i+1) / 2 = 2^i
  have hordb2 : orderOf (b ^ 2) = 2 ^ i := by
    rw [orderOf_pow, hordb]
    have hdvd : 2 ∣ 2 ^ (i + 1) := ⟨2 ^ i, by rw [pow_succ]; ring⟩
    rw [Nat.gcd_eq_right hdvd]
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    rw [hpow, Nat.mul_div_right _ (by positivity)]
  refine ⟨?_, hordb2, ?_⟩
  · -- (I1) 保持：(r b)^2 = r^2 b^2 = a t b^2 = a (t b^2)
    rw [mul_pow, hinv1]
    simp only [mul_assoc]
  · -- (I3) 保持：(t b^2)^(2^(i-1)) = (-1)(-1) = 1
    have ht1 : t ^ (2 ^ (i - 1)) = -1 := by
      have hsq : (t ^ (2 ^ (i - 1))) ^ 2 = 1 := by
        rw [← pow_mul, two_pow_pred_mul_two hi1, ht]
      rcases (sq_eq_one_iff_units _).mp hsq with h1 | h1
      · exact absurd h1 (hmin (i - 1) (by omega))
      · exact h1
    have hb1 : (b ^ 2) ^ (2 ^ (i - 1)) = -1 :=
      pow_two_pow_pred_eq_neg_one hi1 hordb2
    rw [mul_pow, ht1, hb1, neg_one_mul, neg_neg]

/-- **② 单步更新**（文档中的 Lean 目标 ②）：满足三个不变量且 `t ≠ 1` 时，
存在 `i` 使 `1 ≤ i < m`，且更新后的状态仍满足三个不变量。 -/
theorem tonelli_step' {a r t c : (ZMod p)ˣ} {m : ℕ}
    (hm : 1 ≤ m)
    (hinv1 : r ^ 2 = a * t)
    (hinv2 : orderOf c = 2 ^ m)
    (hinv3 : t ^ (2 ^ (m - 1)) = 1)
    (ht1 : t ≠ 1) :
    ∃ i, 1 ≤ i ∧ i < m ∧
      (let b := c ^ (2 ^ (m - i - 1))
       (r * b) ^ 2 = a * (t * b ^ 2) ∧
       orderOf (b ^ 2) = 2 ^ i ∧
       (t * b ^ 2) ^ (2 ^ (i - 1)) = 1) := by
  obtain ⟨i, hi1, hi2, ht, hmin⟩ := exists_min_i hm hinv3 ht1
  exact ⟨i, hi1, hi2, tonelli_step hi1 hi2 hinv1 hinv2 ht hmin⟩

/-! ### 具体算例 `p = 41, a = 5`

最小非剩余 `z = 3`；`p - 1 = 2^3 * 5`，故 `s = 3, q = 5`。
初始 `m = 3, c = 3^5 = 38, t = 5^5 = 9, r = 5^3 = 2`；
两轮更新后 `t` 依次变为 `40, 1`，`m` 依次变为 `2, 1`，最终 `r = 28`。 -/

example : (3 : ZMod 41) ^ 20 = -1 := by decide
example : (2 : ZMod 41) ^ 20 = 1 := by decide
example : (5 : ZMod 41) ^ 5 = 9 := by decide
example : (5 : ZMod 41) ^ 3 = 2 := by decide
example : (28 : ZMod 41) ^ 2 = 5 := by decide
example : (13 : ZMod 41) ^ 2 = 5 := by decide

end TonelliShanks
