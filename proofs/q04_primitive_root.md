# Q4：有限素数域中的最小原根

## 问题

给定素数 \(p\) 与 \(p-1\) 的完整不同素因子集合
\(\mathcal L(p)\)，令 \(r=|\mathcal L(p)|=\omega(p-1)\)，求最小原根
\(g(p)\)。本研究比较逐素因子检查、共享幂与批量幂三种判定策略的模幂次数，
并加入随机化基线。核心无条件事实是：对 \(g\not\equiv0\pmod p\)，
\[
g\text{ 是原根}\iff
\forall \ell\in\mathcal L(p),\quad
 g^{(p-1)/\ell}\not\equiv1\pmod p. \tag{1}
\]
本模块不证明 GRH，不把解析数论界当作无条件定理，也不声称改进文献上界。

## 文献与显式常数

[文献] Victor Shoup，*Searching for Primitive Roots in Finite Fields*，
*Mathematics of Computation* **58** (1992), 369–380，Theorem 3（p. 4）。
在 ERH 下，对奇素数 \(p\)，令 \(r=\omega(p-1)\)，则
\[
 g(p)=O\!\left(r^4(\log r+1)^4(\log p)^2\right). \tag{2}
\]
这里 \(g(p)\) 明确是最小原根；该文没有给出数值绝对常数，也没有明确规定所用
对数的底。因此本模块只按原文的量级引用，不自行添加常数或阈值。来源：
<https://www.shoup.net/papers/primroots.pdf>；
DOI <https://doi.org/10.1090/S0025-5718-1992-1106981-9>。

[文献] Yuan Wang，*On the least primitive root of a prime*，原载
*Acta Mathematica Sinica* **9** (1959), 432–441；英译文 *Sci. Sinica* **10**
(1961), 1–14；重印于 *Selected Papers of Wang Yuan*（World Scientific, 2005），
印刷页 109–122，Theorem 2；证明见印刷页 119。该定理在“grand Riemann
hypothesis”下直接讨论最小正原根 \(g(p)\)，其中 \(m=\omega(p-1)\) 为不同素因子数。
本次可核对原文的 OCR 把指数与下标丢失为 `g(p) = O(m log2 p)`，不能可靠恢复
精确指数。Shoup 引言明确转述 Wang 的结果为：存在正整数
\(x=O(r^6(\log p)^2)\)，且 \(x\bmod p\) 是原根。这是已核对的 Shoup 转述，
仍不是从 Wang 原文独立核对的公式。DOI：
<https://doi.org/10.1142/9789812701190_0010>；Zentralblatt 记录：
<https://zbmath.org/0147.29702>、<https://zbmath.org/0103.02801>、
<https://zbmath.org/03264169>。

[开放] Wang 原文的精确公式、对数底、绝对常数及数值阈值仍未可靠核对。
这一引用缺口不妨碍把 Shoup Theorem 3 作为直接、可核对的最小原根上界。

[文献] Eric Bach，*Explicit bounds for primality testing and related problems*，
*Mathematics of Computation* **55** (1997), 1721–1739。Lemma 2.5 [ERH]
（p. 1723）给出：若素数 \(q\mid p-1\)，最小 \(q\) 次幂非剩余是素数且不超过
\(2(\log p)^2\)。Theorem 3.2 [ERH]（p. 1723）构造含原根的集合 \(S\)，满足
\[
 |S|=O\!\left(\frac{(\log p)^4}{(\log\log p)^3}\right).
\]
这些是候选集或非剩余界，不是直接的最小原根界，不能与 (2) 混同。原文可访问副本：
<https://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.192.6002&rep=rep1&type=pdf>；
DOI <https://doi.org/10.1090/S0025-5718-97-00890-9>。本次同样未核实其数值绝对
常数与对数底约定。Bach 后来的 \(g(p)=O(\log p(\log\log p)^2)\) 表述在该文中
是猜想性讨论，不作为定理。

## 正确性推导

[证明] 设 \(p\) 为素数。由有限域的乘法群结构，
\(\mathbb F_p^\times\) 是 \(p-1\) 阶循环群。设 \(d\) 是 \(g\) 的阶，则
\(d\mid p-1\)。若 \(g\) 不是原根，则 \(d<p-1\)。取一个以重数
\(v_\ell=\max\{a:\ell^a\mid p-1\}\) 整除 \(p-1\)、却不整除 \(d\) 的素因子
\(\ell\)。于是
\[
 g^{(p-1)/\ell}=1,
\]
因为 \(d\mid(p-1)/\ell\)。所以原根必须通过全部检查。

反之，若每个素因子 \(\ell\) 都通过检查，而 \(d<p-1\)，则存在 \(\ell\) 使
\(d\mid(p-1)/\ell\)，从而 \(g^{(p-1)/\ell}=1\)，矛盾。因此 \(d=p-1\)，即 (1)。
零不可能是原根：若 \(0^{p-1}=1\)，则 \(0\) 是单位，矛盾。\(p=2\) 时
\(\mathbb F_2^\times=\{1\}\)，最小原根为 \(1\)，没有需要检查的素因子。
## 实现与接口保证

[证明] `make_context(p, prime_factors)` 验证输入是 \(2\) 或奇素数，验证所给因子
互异、均为素数、整除剩余 cofactor，并除尽每个因子的全部幂；最终 cofactor 必须为
\(1\)。因此缺少因子、重复因子或伪素数因子都会被拒绝，而不会静默产生错误判定。
因子排序后，`failed_factor` 与指数向量具有确定性。

[证明] \(p<2^{64}\) 时，素性由 `common.primality.is_prime_64` 精确验证；该函数采用
Sorenson–Webster 前 12 个素数底数，其范围证书见
[`q01_miller_rabin.md`](q01_miller_rabin.md)。\(p\ge2^{64}\) 时必须显式传入
`assume_prime=True`。对不小于 \(2^{64}\) 的 \(p-1\) 素因子，还必须提供
`factor_primality_certificate` 回调。两个接口分别承担素性与分解的证书责任；
`assume_prime=True` 不认证 \(p-1\) 的分解。

[证明] `check_candidate` 假定已经构造好 `PrimitiveRootContext`，只负责判定，不把
候选计入 `Counter.candidates`；`least_primitive_root` 每测试一个候选增加一次计数。
因此可以预先构造上下文并在搜索外聚合成本。`SearchResult.candidates` 始终是本次
搜索的候选数，而不是调用者计数器可能已有的累计值。

[证明] `least_primitive_root` 按正整数 \(1,2,\ldots\) 扫描；未传 `limit` 时至多
扫描到 \(p-1\)，传入时扫描至 min(limit, p-1)。找到的首个原根由递增顺序与 (1)
保证最小。预算耗尽抛 `RuntimeError`，不声称不存在原根。默认完整扫描不是显式 GRH 界，
也不承诺运行时间。`primitive_root_with_bound` 要求调用者提供 `certificate(p, bound)`；
只有该回调通过后才允许按 `bound` 扫描。此回调是外部证书接口，本模块不证明 ERH，
也不证明回调所述命题。

[证明] 随机化基线 `sample_primitive_root` 从 \(\{1,\ldots,p-1\}\) 不放回抽样，
最多进行 `max_draws` 次随机抽取。重复抽取不增加候选或模幂计数，去重集合使用
\(O(\text{max_draws})\) 内存，不构造 \(O(p)\) 的候选列表。返回值只保证是某个原根，
不保证最小。耗尽抛异常，不是原根不存在的证明。\(p=2\) 时返回 \(1\)，只计一个
候选、不做模幂。

### 模幂次数与批量语义

[证明] 对正整数指数 \(e\)，二进制平方乘算法的平方次数为
\(\operatorname{bitlength}(e)-1\)，乘法次数为 \(\operatorname{popcount}(e)-1\)。
\(e=0\) 时返回 \(1\)，不进行平方或乘法，但仍记录一次标量模幂调用。

[证明] `per_factor` 按排序后的素因子依次计算 \(g^{(p-1)/\ell}\)，遇到 \(1\) 立即
停止。完整通过使用 \(r\) 次标量调用。`shared_power` 先计算
\[
 R=\prod_{\ell\in\mathcal L(p)}\ell,\qquad
 h=g^{(p-1)/R},
\]
再计算 \(h^{R/\ell}=g^{(p-1)/\ell}\)。完整通过使用 \(r+1\) 次调用，不减少调用数；
第二阶段指数较小。若 \(h=1\)，则首个因子即失败。`batch` 只构造一次共享表
\(g^{2^j}\)，一次性算出全部 \(r\) 个幂；记录一次批量调用，同时用
`scalar_exponentiations=r` 明确记录其代表的 \(r\) 个标量幂。它不做提前退出。

[证明] 令 \(E=\max_\ell\operatorname{bitlength}((p-1)/\ell)\)。一次批量调用共享表的
平方次数为 \(E-1\)；每个非零输出需要 \(\operatorname{popcount}(e)-1\) 次乘法，
所以总乘法次数为
\[
 \sum_{\ell\in\mathcal L(p)}
 \left(\operatorname{popcount}((p-1)/\ell)-1\right).
\]
批量结果在数学上等于对应标量幂，但“一次调用”不能被解释为“一次标量模幂”。
## Lean 实现

[Lean] [`PrimitiveRoot.lean`](../lean/GrhCrypto/PrimitiveRoot.lean) 以
`IsPrimitiveRoot (g : ZMod p) (p - 1)` 表示原根。核心定理
`PrimitiveRoot.passes_prime_factor_test_iff` 接收 `[Fact p.Prime]`、非零假设和
`CompletePrimeFactors`，证明对完整有限素因子集逐项检查当且仅当 \(g\) 为原根。
其证明使用费马小定理及 `orderOf_eq_of_pow_and_pow_div_prime`，再由
`IsPrimitiveRoot.orderOf` 得到原根结构。反向用
`IsPrimitiveRoot.pow_ne_one_of_pos_of_lt` 与 `Nat.div_lt_self`。

[Lean] `passes_prime_factor_test_iff_isPrimitiveRoot` 把清单换成
`(p - 1).primeFactors`，通过 `Nat.prime_of_mem_primeFactors`、
`Nat.mem_primeFactors_of_ne_zero` 和 `Nat.dvd_of_mem_primeFactors` 验证完整性。
`not_isPrimitiveRoot_zero` 排除零；`exists_bounded_primitive_root` 只用显式存在界，
不包含 GRH 假设。

[开放] 独立的存在性定理已缩小交付：素数域原根存在性依赖 Mathlib 的循环群
结果，但本轮未完成单位代表元到自然数见证的 Lean 接口转换。Python 的有界扫描
正确性不依赖这条未交付引理；完整存在性证明留给后续审阅。

[Lean] 这些定理没有把 GRH 界作为公理，也没有形式化 Python 的扫描循环、成本
计数器或外部证书回调。它们覆盖数学判定准则、零的排除和显式界，不形式化解析
数论或 Python 可执行程序。完整构建与公理审计结果记录在 `docs/progress.md`；
不允许 `sorry`、`admit` 或自定义 `axiom`。

## 实验与复现

[实验] 固定 seed 2026，基准包含 13 个固定输入及 16/32/64 位各 12 个种子输入，
共 49 个素数域；每个输入运行逐因子、共享幂、批量幂和随机化四种策略，得到
196 行。数据在 [`benchmarks/results/primitive_root/`](../benchmarks/results/primitive_root/)。
随机化行返回某个原根而非最小原根，故不与确定性扫描的最小性混同。

[实验] 汇总中固定输入的逐因子、共享幂、批量调用数分别为 374、643、282，
对应标量等价幂数为 374、643、1286；36 个种子输入分别为 250、333、119，
对应标量等价幂数为 250、333、512。共享幂的调用优势只在批量接口层面出现，
不能据此声称标量模幂更少。49 个随机化行共抽取 152 个候选，返回的不是最小原根。
计时为单次有限样本，仅作成本模型核对。

[实验] 完整通过一个候选时，`per_factor` 使用 \(r\) 次标量调用，
`shared_power` 使用 \(r+1\) 次，`batch` 记录一次批量调用及 \(r\) 个标量等价幂。
有限样本计时不构成渐近性能定理。候选数、调用数、平方次数、乘法次数分别记录；
不会把一次批量调用误报为一次标量模幂。

[证明] 最小性来自正整数候选的递增扫描与准则 (1)，不来自 GRH。显式外部
`certificate(p, bound)` 通过只是允许调用者按该界搜索，并不证明界本身。
预算耗尽抛 `RuntimeError`，不判不存在。

复现命令（在云端仓库根目录）：

```bash
.venv/bin/python -m pytest -q
.venv/bin/python -m pytest -q tests/test_primitive_root.py tests/test_primitive_root_sampling.py
(cd lean && lake build)
.venv/bin/python scripts/check_lean_axioms.py
.venv/bin/python benchmarks/scripts/bench_primitive_root.py --output benchmarks/results/primitive_root
bash scripts/e2e.sh
```

[Lean] 本次完整 `lake build` 通过；公理审计覆盖 26 个公开定理/引理声明，
每个声明只依赖允许的 `propext`、`Classical.choice`、`Quot.sound`。
源码扫描未发现 `sorry`、`admit` 或自定义 `axiom`。Python 全量测试为
**302 passed**，其中 M4 专项为 **37 passed**。

## 最终回答

[证明] 给定完整的不同素因子分解，逐素因子准则 (1) 正确、无条件地判定原根；
递增扫描返回真正的最小原根，随机化基线返回某个原根，批量策略减少共享平方
而不减少标量等价指数数。M4 已交付 Python、测试、基准、证明文档和 Lean 定理。

[开放] Wang 原文的精确指数、对数底与常数仍待可靠核对；Shoup 的 ERH 界没有
可核对的数值绝对常数。本模块未证明 GRH、未形式化解析数论，也未改进文献界。
Python 可执行循环、外部证书接口与成本计数器不属于 Lean 定理的陈述范围。
