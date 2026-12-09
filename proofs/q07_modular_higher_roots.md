# M7：有限素数域上的模高次根

## 结论与证据边界

- [文献] Adleman–Manders–Miller（AMM）给出有限域取根的素数幂修正算法；
  原文 Theorem III 在显式 ERH 假设下讨论确定性多项式时间抽取。
- [证明] 本模块在**完整素因子分解**与**显式非剩余搜索成功**的前提下，给出一个根；
  再枚举阶为 `gcd(k,p-1)` 的核，列出全部根。
- [Lean] `prime_residue_iff` 证明素数 \(\ell\mid p-1\) 的欧拉判别，不假设 GRH。
- [实验] 22,176 个小域穷举案例与 1,200 个随机案例通过 SymPy 对照；
  15 项专项测试通过。实验不是证明。
- [开放] 完整 AMM 修正不变量、核枚举的形式化，以及解析数论搜索界均未形式化。

## 1. 输入与无根必要条件

设 \(p\) 为奇素数，\(n=p-1\)，\(k\ge1\)，且调用者提供 \(n\) 的完整素因子分解。
非零剩余类构成阶 \(n\) 的循环群 \(G\)。令

\[
d=\gcd(k,n),\qquad k_0=k/d,\qquad \gcd(k_0,n/d)=1.
\]

若 \(x^k=a\)，则 \(a^{n/d}=x^{k(n/d)}=(x^n)^{k_0}=1\)。
因此 \(a^{n/d}\ne1\) 是无根的**充分**证据；反向成立，但需构造。
代码在每次本原根搜索之前执行该检查，以减少成本。

零单独处理：只有 \(a=0\) 时有根，唯一根为 0。
若 \(n\mid k\)，非零 \(a\) 有根当且仅当 \(a=1\)，此时有 \(n\) 个根。

## 2. 循环群坐标与本原根

取原根 \(g\)。由欧拉定理与 `NTT.exists_primitive_root`，
每个非零元唯一写成 \(g^i\pmod n\)。于是

\[
a=g^i\text{ 是 }k\text{ 次幂}\iff n\mid ki
\iff d\mid i.
\]

存在性只需 \(d\mid i\)；全部根数为 \(d\)。这不是单独的高效抽取算法：
在不知道原根或离散对数时不能直接用它。

## 3. 素数幂修正

对每个 \(q^{v_q}\parallel n\)，令 \(e_q=\min(v_q(k),v_q(n))\)。
需依次构造 \(r\)，使已处理素数幂满足 \(r^{q^{e_q}}=a\)，
并保持此前分量的根等式。

固定一个分量，简记 \(e=e_q\)、\(Q=q^e\)、\(m=v_q(n)\)。取一个 \(q\)-非剩余 \(c\)。
令

\[
f=\frac{n}{q^m},\quad z\equiv-f^{-1}\pmod q,\quad
x=\frac{1+z}{q},\quad b=g^{fq},\quad u=a^f.
\]

则 \(b\) 的阶为 \(q^{m-1}\)，且 \(z\) 被 \(f\) 整除、\(1+z\) 被 \(q\) 整除。
在认证子群内用 BSGS 求 \(t\) 使 \(u=b^t\)；无解即无 \(q^e\) 次根。
初始化 \(r=a\)。每步使用

\[
r\leftarrow r^x g^{-zt},\qquad t\leftarrow\lfloor t/q\rfloor.
\]

由 \(g^{-zqt}=(g^{fq})^{-t}=u^{-1}\)，得到

\[
(r^xg^{-zt})^q=r^{1+z}g^{-zqt}=ru^{-1}.
\]

故每步把 \(r^q=u\) 更新为 \((r')^q=r\)。重复 \(e\) 次即得 \(r^Q=a\)。
这里 BSGS 的阶与子群来自显式素因子分解，不使用 GRH。
各分量通过中国剩余定理的指数兼容性复合；实现最后验证 \(r^Q=a\)。

## 4. 提升为原指数的根

此时 \(r^d=a\)。因为 \(\gcd(k_0,n/d)=1\)，取

\[
s\equiv k_0^{-1}\pmod{n/d},\qquad x_0=r^s.
\]

于是 \(x_0^k=r^{k_0s}=r^{1+j(n/d)}=a(r^d)^j=a\)。
实现保存 \(k\) 的原值，因此 `k > p-1` 与整除 `p-1` 的情形一致。
返回的 `root_count` 是群论根数，不是搜索成本估计。

## 5. 全部根

一个根为 \(x_0\)。全部根恰为 \(x_0h\)，其中 \(h^d=1\)，组成阶 \(d\) 的核。
对每个需要的 \(q\)，非剩余 \(c\) 给出的生成元分量为

\[
h_q=c^{(n/q^{v_q})q^{v_q-e_q}}.
\]

必须先截短再取各分量乘积；直接使用完整 \(q\)-幂阶分量可能不在核内。
实现枚举 \(d\) 个倍数，并断言元素互异且每个元素满足原等式。
输入很大时枚举成本为 \(O(d)\)，没有声称全部枚举是多项式时间。

## 6. 成本、预算与证书边界

- `Counter` 分别记录模幂、符号评估、候选数、修正步数与域乘法。
  BSGS 的批量标量调用按一次模幂计数；其内部等价标量幂没有展开。
- 非剩余顺序策略扫描**所有整数**，不是只扫描素数；随机策略从 \(1,\dots,p-1\) 取样。
- 顺序 `limit` 或随机 `max_trials` 耗尽抛出错误。预算耗尽既不是无根证明，
  也不是“不存在非剩余”的证明。
- \(p\ge2^{64}\) 时要求 `assume_prime=True`；大于等于 \(2^{64}\) 的素因子还要求
  调用者提供 `factor_primality_certificate` 并返回 `True`。回调是信任接口，
  不是本模块内完成的素性证明。
- 对 \(q\)-非剩余搜索，GRH 下的解析界最多用于说明搜索长度的期望/理论界；
  本实现没有把任何解析界硬编码为证书。

## 7. Lean 覆盖与开放项

[Lean] `KthRoot.prime_residue_iff`：
对素数 \(\ell\mid p-1\) 与非零 \(a\)，证明

\[
(\exists x,\ x^\ell=a)\iff a^{(p-1)/\ell}=1.
\]

正向用费马小定理；反向把 \(a\) 写成本原根的幂，
用本原根判别把 \(a^{(p-1)/\ell}=1\) 化为 \(p-1\mid i((p-1)/\ell)\)，
消去正因子 \((p-1)/\ell\) 得 \(\ell\mid i\)，再显式取根。
只依赖有限域循环群与本原根存在性，没有 GRH 假设。

[开放] 以下内容没有 Lean 证明，也没有证明洞：
一般复合 \(k\) 的 AMM 修正不变量、最终指数逆元提升、全部根枚举，
以及 Python 可执行函数的全部返回行为。按本轮止损要求保留一个完整核心引理。

## 8. 实验复现

正式基准：固定 seed 2026，19 行、每行重复 300 次，云端约 8.03 秒。
包含 11 个高次根案例与 8 个最小非剩余案例；根案例先取见证 \(x\)，
再令 \(a=x^k\bmod p\)，避免随机输入几乎总无根而测不到修正过程。
结果与机器、Python、提交信息在 `benchmarks/results/kth_root/`。

```bash
.venv/bin/python -m pytest tests/test_kth_root.py -q
.venv/bin/python benchmarks/scripts/bench_kth_root.py
scripts/e2e.sh
```

## 9. 文献

1. [文献] Leonard M. Adleman, Kenneth L. Manders, Gary L. Miller,
   “On Taking Roots in Finite Fields,” *FOCS 1977*, pp. 175–178.
   Theorem III 在显式 ERH 假设下给出所有 \(n\) 次根或无根答案的确定性多项式时间抽取。
   本文的循环群 gcd 准则不是该文中的编号定理，未作此误引。
   DOI: https://doi.org/10.1109/SFCS.1977.18
   作者页面：https://www.cs.cmu.edu/~glmiller/Publications/b2hd-AMM77.html
   PDF：https://www.cs.cmu.edu/~glmiller/Publications/AMM77.pdf

2. [文献] Eric Bach, “Explicit bounds for primality testing and related problems,”
   *Mathematics of Computation* 55(191), 1990, pp. 355–380.
   Theorem 3 给出 ERH 下最小特征非剩余界。
   DOI: https://doi.org/10.1090/S0025-5718-1990-1023756-8
   出版方页面：https://www.ams.org/mcom/1990-55-191/S0025-5718-1990-1023756-8/S0025-5718-1990-1023756-8.pdf
   [开放] 出版方 PDF 返回 HTTP 403；精确定理措辞、对数底与常见常数写法
   \(3(\log q)^2\) 未独立逐字核对，故不将其作为已核对的数值界使用。

## 10. 非目标

不证明 GRH，不形式化解析数论，不声称优于文献，不面向生产密码学、
侧信道防护或常量时间实现。
