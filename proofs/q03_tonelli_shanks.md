# Q3：Tonelli-Shanks 模平方根优化

## 问题

给定奇素数 \(p\) 与 \(a\in\mathbb F_p\)，判断 \(a\) 是否为二次剩余，并在有解时
计算一个规范根。能否用确定性的二次非剩余搜索降低一般 Tonelli–Shanks 路径的开销？
分别分析非剩余搜索、求根更新，以及 Cipolla、Atkin 快捷路径。

## 文献与显式复杂度

[文献] Menezes–van Oorschot–Vanstone，*Handbook of Applied Cryptography*，
Chapter 3，§3.5.1：

- Algorithm 3.34 是 Tonelli–Shanks；Fact 3.35 给出随机选择非剩余时期望
  \(O((\lg p)^4)\) 位运算，小 \(s=v_2(p-1)\) 时 \(O((\lg p)^3)\)。
- Algorithm 3.36 处理 \(p\equiv3\pmod4\)，Algorithm 3.37 处理
  \(p\equiv5\pmod8\)，Fact 3.38 给出 \(O((\lg p)^3)\) 位运算。
- Algorithm 3.39 是 Cipolla，Fact 3.40 给出期望 \(O((\lg p)^3)\) 位运算。
- Note 3.5 将 Algorithm 3.34 的思想归于 Tonelli（1891），Algorithm 3.39
  归于 Cipolla（1903）。来源：<https://cacr.uwaterloo.ca/hac/about/chap3.pdf>，
  印刷页 99–101、126（§3.5 与 Notes）。

[文献] Lamzouri–Li–Soundararajan，Corollary 1.1：Dirichlet GRH 下，素数
\(q\ge5\) 的最小二次非剩余小于 \((\log q)^2\)。来源：
<https://arxiv.org/abs/1309.3595>。代码使用严格整数界
\(B=\operatorname{bitlength}(p)^2>(\log p)^2\)。这是搜索输入的显式条件界，
不是 Tonelli–Shanks 正确性的前提。

## 推导

[证明] 写 \(p-1=2^s q\)，\(q\) 为奇数。对非零平方 \(a\)，欧拉证书给出
\(a^{2^{s-1}q}=1\)；对二次非剩余 \(z\) 给出
\(z^{2^{s-1}q}=-1\)。初始化
\[
r=a^{(q+1)/2},\qquad c=z^q,\qquad t=a^q
\]
满足
\[
r^2=at,\qquad \operatorname{ord}(c)=2^s,\qquad
t^{2^{m-1}}=1,\quad m=s.
\]
若 \(t\ne1\)，取最小 \(1\le i<m\) 使 \(t^{2^i}=1\)，并令
\(b=c^{2^{m-i-1}}\)。更新 \(r\leftarrow rb,\ t\leftarrow tb^2,\
c\leftarrow b^2,\ m\leftarrow i\) 保持三个不变量，且 \(m\) 严格下降。
因此至多 \(s-1\) 轮后 \(t=1\)，此时 \(r^2=a\)。

[证明] Atkin 公式是同一初始化在 \(s=1,2\) 的特例。若
\(p\equiv3\pmod4\)，\(r=a^{(p+1)/4}\)；若 \(p\equiv5\pmod8\)，先算
\(r=a^{(p+3)/8}\)，若 \(r^2\ne a\) 则乘
\(2^{(p-1)/4}\)。两式都不需要搜索非剩余；\(s=2\) 时也不需要欧拉符号测试。

[证明] Cipolla 在 \(\mathbb F_p[\omega]/(\omega^2-b)\) 中计算
\(\beta=(t+\omega)^n\)，其中 \(b=t^2-a\) 为非剩余，\(n=(p+1)/2\)。
由 \(\omega^p=-\omega\) 得 \((t+\omega)^p=t-\omega\)，故
\(\beta^2=\alpha^{p+1}=t^2-b=a\)，其中 \(\alpha=t+\omega\)。又
\[
\beta^p=\alpha^{np}=\alpha^{n(p+1)-n}=a^n\beta^{-1}
=a^{n-1}\beta=\beta,
\]
最后一步用欧拉证书 \(a^{(p-1)/2}=1\) 与 \(n-1=(p-1)/2\)。
写 \(\beta=x+y\omega\)，Frobenius 给出 \(x-y\omega=x+y\omega\)，故
\(2y\omega=0\)。因为 \(p\) 为奇数且 \(\omega\ne0\)，所以 \(y=0\)，
从而 \(x^2=a\)。存在这样的 \(t\) 是无条件事实：平方映射在
\(\mathbb F_p\) 上至多二对一，故 \(\sum_t\chi(t^2-a)=-1\)，必有非剩余值。

[证明] 给定有效非剩余后，Tonelli–Shanks 无条件正确。GRH 只保证确定性搜索
在 \(B\) 内找到非剩余。令 \(n\) 为到首个非剩余（含）的候选数，则仅素数扫描至多
\(\pi(B)\) 次符号评估，逐整数扫描至多 \(B\) 次。随机策略每次以概率 \(1/2\) 抽到
非剩余，固定 \(T\) 次仍可能全部失败，不能替代确定性最坏情形保证。

[开放] Cipolla 的顺序参数搜索不能直接套用「最小二次非剩余小于
\((\log p)^2\)」：被搜索的是序列 \(t^2-a\) 的非剩余位置，而不是整数
\(2,3,\ldots\) 中的非剩余。本模块没有证明该顺序搜索的 GRH 多项式上界。
Cipolla 的期望多项式界来自随机选 \(t\)，与本实现的确定性顺序搜索应分开陈述。

## 实现与接口保证

[证明] Python 实现验证奇素数（\(p<2^{64}\) 用确定性 Miller–Rabin），输入归约到
\(0\le a<p\)，返回 \(\min(r,p-r)\)，无解返回 `None`。输入 \(a\) 的平方性先由
勒让德符号判定；Cipolla 的二次系数在结束时必须为零。调用者提供 `nonresidue`
或 Cipolla `parameter` 时会先验证其证书，无效证书抛 `ValueError`，不会进入
可能不终止的更新循环。`assume_prime=True` 是调用者显式承担的素数证书接口，
程序本身不验证该证书。

[证明] `modular_sqrt(..., cipolla=False)` 是调度器：\(p\equiv3\pmod4\) 或
\(p\equiv5\pmod8\) 自动走 Atkin；其他情形默认走 Tonelli–Shanks。显式调用
`tonelli_shanks_sqrt` 或 `cipolla_sqrt` 可强制一般算法，便于基准比较。
`Counter` 是聚合计数，因此基准另外拆分搜索阶段与求根阶段，而不是把聚合计数
误标为单独成本。Cipolla 的一次二元指数运算计为一次模幂，二次域乘法不单独计数。

## Lean 实现

[Lean] `TonelliShanks.tonelli_shanks_correct` 证明三个不变量下的强归纳正确性；
`tonelli_initial_invariants` 从欧拉证书建立初始状态；
`tonelli_shanks_of_square` 与 `tonelli_shanks_of_euler` 给出完整根存在性。
单步引理为 `tonelli_step`、`tonelli_step'`，最小指数存在性为 `exists_min_i`。
实现：[`lean/GrhCrypto/TonelliShanks.lean`](../lean/GrhCrypto/TonelliShanks.lean)。

[Lean] 2026-12-08 完整 `lake build` 通过，19 个声明的 `#print axioms` 仅含
`propext`、`Classical.choice`、`Quot.sound`。这些定理没有 GRH 假设，也没有把
解析数论界形式化；结论是根的存在性与算法状态更新，不是某一 Python 可执行函数的
返回规格。Advisor 已按 Lean 卡点触发审阅，见
[`docs/advisor-log.md`](../docs/advisor-log.md)。

## 实验

[实验] 固定 seed 2026，16/32/64 位各取 \(v_2(p-1)=1,2,3,4\) 的 20 个素数，
共 240 个输入；对每个输入取固定平方，比较逐整数、仅素数、随机非剩余搜索的
Tonelli–Shanks、Cipolla 与可用时的 Atkin，共 1080 行。下表为总耗时中位数（µs），
括号内为符号评估次数；搜索阶段与求根阶段的分项数据在 CSV 中。

| 位数 | \(v_2\) | TS 整数 | TS 素数 | TS 随机 | Cipolla | Atkin |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 1 | 14.44 (2) | 24.67 (2) | 16.93 (2) | 8.41 (2) | 2.66 (1) |
| 16 | 2 | 14.93 (2) | 23.93 (2) | 18.53 (3) | 11.82 (3) | 2.31 (0) |
| 16 | 3 | 17.86 (5) | 24.16 (4) | 17.26 (2) | 12.20 (4) | — |
| 16 | 4 | 18.36 (4) | 24.52 (3.5) | 17.34 (3) | 11.31 (4) | — |
| 32 | 1 | 40.22 (2.5) | 85.74 (2.5) | 38.19 (2.5) | 26.99 (2) | 8.74 (1) |
| 32 | 2 | 33.68 (2) | 77.45 (2) | 42.92 (3) | 47.78 (3) | 7.63 (0) |
| 32 | 3 | 53.17 (5) | 75.67 (4) | 36.67 (2) | 47.24 (4) | — |
| 32 | 4 | 43.56 (4) | 72.91 (3.5) | 37.26 (2) | 43.15 (3) | — |
| 64 | 1 | 77.05 (3) | 236.56 (3) | 74.75 (2) | 52.43 (2) | 18.74 (1) |
| 64 | 2 | 61.48 (2) | 202.76 (2) | 74.25 (2) | 109.69 (4) | 12.75 (0) |
| 64 | 3 | 95.02 (5) | 247.44 (4) | 75.93 (3) | 94.63 (4) | — |
| 64 | 4 | 107.35 (5) | 231.59 (4) | 94.82 (3) | 109.86 (4) | — |

[实验] 在本组输入上，仅素数候选减少了最坏符号评估次数的上界，却因每次调用
`small_primes(B)` 重新筛到 \(B\) 而比逐整数扫描慢；这是实现开销，不能推广为
「仅素数策略更慢」的算法结论。64 位、\(v_2=3,4\) 时，逐整数扫描的总耗时中位数
为 95.02/107.35 µs，Cipolla 为 94.63/109.86 µs，随机 Tonelli–Shanks 为
75.93/94.82 µs。Cipolla 的求根阶段只有一次二元指数运算，但其参数搜索需要更多
勒让德符号，故并非所有 \(v_2\) 分组都占优。Atkin 在可用分组中始终最快。

[开放] 这些是单次墙钟计时的有限样本，不是严格性能定理；没有实现筛法缓存、
共享幂或生产级大整数运算。实验支持「非剩余搜索与求根更新应分开度量」和
「调度器选择快捷路径」的工程判断，不证明优于文献的新复杂度。

原始数据：[`summary.csv`](../benchmarks/results/modular_sqrt/summary.csv)；
元数据：[`meta.json`](../benchmarks/results/modular_sqrt/meta.json)。
环境为 Python 3.13.5、SymPy 1.14.0、Xeon Platinum 8573C，输入 SHA-256
`00a82ad99f2ae866bed59bff86e06d2890d0384ff4d5130c6366f7274c282b69`。
基准在 M2 提交前运行，`commit` 为干净基线 `022bc7d`，工作树如实标记
`git_dirty: true`；提交后可用同一命令复现。

## 最终回答

[文献] [证明] [Lean] 能给出一个无条件正确、确定性且有显式搜索上界的实现：
GRH 只用于保证在 \(B=\operatorname{bitlength}(p)^2\) 内找到二次非剩余；
给定有效非剩余后，Tonelli–Shanks 至多 \(s-1\) 轮终止并产生根。
\(s=1,2\) 的 Atkin 公式无需搜索，通常应作为默认快捷路径。
[实验] 本组样本中随机 Tonelli–Shanks 搜索成本较低，Cipolla 在部分大 \(v_2\)
分组有竞争力，但没有证据声称新的复杂度改进。
[开放] 尚未证明 Cipolla 顺序参数搜索的 GRH 多项式界；Lean 未形式化解析数论，
也未把 Python 可执行函数的全部返回行为形式化。

## 复现

```bash
.venv/bin/python benchmarks/scripts/bench_modular_sqrt.py \
  --bits 16 32 64 --v2 1 2 3 4 --samples 20 \
  --output benchmarks/results/modular_sqrt
```

`--smoke` 使用 16 位、\(v_2=1,2,3\) 各两个输入；输出目录中的 `meta.json`
记录实际命令、seed、输入哈希、提交号与 `git_dirty`。计时仅作相对比较。
