# Q2：最小二次非剩余搜索

## 问题

给定奇素数 \(p\)，记 \(n(p)=\min\{n\ge 2:(n/p)=-1\}\)。
能否利用 GRH 的显式上界设计确定性搜索，并减少逐个整数计算勒让德符号的开销？

## 文献最佳已知界

[文献] **Dirichlet GRH 下**，Lamzouri–Li–Soundararajan 的 Corollary 1.1：
若素数 \(q\ge5\)，则 \(n(q)<(\log q)^2\)。其 Theorem 1.1 对
\(\mathbb Z/q\mathbb Z\) 的真子群 \(H\) 给出最小外部素数
\(\ell\le(\log q+B(q))^2\)，其中
\[
A(q)=\max\left(0,2\log\log q-\frac85-\sum_{r\mid q}\frac{\log r}{r-1}\right),\quad
B(q)=\max\left(0,2\log\log q+3+
\frac{2\omega(q)(\log\log q)^2}{\log q}-2A(q)\right).
\]
Corollary 1.1 还使用了对 \(q<3000\) 的直接计算。来源：
[arXiv:1309.3595](https://arxiv.org/abs/1309.3595)，Theorem 1.1、Corollary 1.1；
期刊 [DOI:10.1090/S0025-5718-2015-02925-1](https://doi.org/10.1090/S0025-5718-2015-02925-1)。
2017 年勘误修正 Lemma 6.1 对 Theorems 1.2/1.3 的影响，不改变 Corollary 1.1：
[DOI:10.1090/mcom/3261](https://doi.org/10.1090/mcom/3261)。

[文献] 历史背景：LLS 论文第 1 页转述 Bach 的 ERH 结果：若 \(H\) 是
\((\mathbb Z/q\mathbb Z)^\times\) 的真子群，且所有 \(1\le n<x\) 都属于 \(H\)，
则 \(x<2(\log q)^2\)。取平方子群得到 GRH 下 \(n(p)<2(\log p)^2\)。
这里采用已核对的 LLS 转述，不声称已逐页核验 Bach 原文；后者 AMS PDF
访问返回 403，故不引用其未经核验的定理编号或更细的模数范围。来源同上 Theorem 1.1
引言：[arXiv:1309.3595](https://arxiv.org/abs/1309.3595)。

[文献] 无条件地，Burgess 的 Theorem 2 给出
\(n(p)\ll_\varepsilon p^{1/(4\sqrt e)+\varepsilon}\)，不是显式有效常数。
来源：[Mathematika 4 (1957), 106–112,
DOI:10.1112/S0025579300001157](https://doi.org/10.1112/S0025579300001157)。

## 推导

[证明] 若 \(d\) 是 \(n(p)\) 的真因子，写 \(n(p)=dm\)，则勒让德符号的乘法性给出
\((d/p)(m/p)=-1\)，故至少一个因子为非剩余；该因子严格小于 \(n(p)\)，矛盾。因此 \(n(p)\) 为素数。
只扫描素数不会漏掉最小解，并把至多 \(B\) 次符号评估降为至多
\(\pi(B)-\pi(1)\) 次；由无条件素数定理，当 \(B=O((\log p)^2)\) 时为
\(O((\log p)^2/\log\log p)\) 次，而非 \(O((\log p)^2)\) 次。

[证明] 代码默认界取 \(B=\lceil\log_2 p\rceil^2\)。设 \(b=\lceil\log_2p\rceil\)，
则 \(\log p<b\)，故 \(B>(\log p)^2\)；这是严格整数界，不依赖浮点舍入。
若调用者给出显式界 `limit`，扫描在其耗尽时抛错，不把失败误报为不存在非剩余。

[开放] 没有证明仅凭 GRH 上界能进一步把最坏情形降到
\(O((\log p)^{2-\delta})\) 次符号评估。只扫素数是对候选空间的改进，
不是这种次二次符号算法。随机采样平均约两次成功，但不保证返回最小非剩余，
也不保证固定试验次数内成功。
## Lean 实现

[Lean] `Nonresidue.exists_bounded_nonresidue` 用 `Nat.find` 从显式存在假设构造
区间 `[2,B]` 内的最小非剩余；`Nonresidue.scan_terminates_of_existence` 同时证明
其存在与素性。`Nonresidue.prime_of_bounded_nonresidue` 将上一节乘法性证明形式化。
`Nonresidue.minimal_nonresidue_lt_log_sq` 把「存在非剩余小于 `(log p)^2`」作为显式
前提，证明最小非剩余满足该实界；没有把 GRH 写成公理。
实现：[`lean/GrhCrypto/Nonresidue.lean`](../lean/GrhCrypto/Nonresidue.lean)。

## 实验

[实验] 固定 seed 2026，16/32/64 位各取 20 个 SymPy `nextprime` 生成的素数，
对比逐整数、仅素数候选与均匀随机搜索。仅素数扫描的符号评估 p95 分别为
2、3、4 次；逐整数为 2、4、6 次。确定性结果的中位数均为 2，
其与 `(log p)^2` 的比值中位数分别约 0.01786、0.00427、0.00103。
随机搜索的中位数符号评估为 1、1、1.5 次，但不保证最小性或固定次数内成功。
这些样本很小且典型最小值为 2，不能证明最坏情形改进。
原始数据见 [`benchmarks/results/nonresidue/summary.csv`](../benchmarks/results/nonresidue/summary.csv)，
元数据见 [`meta.json`](../benchmarks/results/nonresidue/meta.json)（Python 3.13.5、
SymPy 1.14.0、Xeon Platinum 8573C、输入 SHA-256
`95c9c5531032a72686645dc13753c54137ca0b504ea07447b5815a3f2a2547b7`）。
基准在 M1 提交前的干净基线 `e903996` 上运行，但工作树含 M1 未提交文件，故元数据如实标为
`git_dirty: true`；提交后可用同一命令复现。

## 最终回答

[文献] [证明] [Lean] [实验] 在 Dirichlet GRH 下，最小二次非剩余存在严格小于
`(log p)^2` 的显式界，代码用更保守的严格整数 `bit_length(p)^2` 实现确定性有界扫描。
最小非剩余必为素数，所以只扫素数候选不会漏解；其最坏符号评估次数为
`O((log p)^2/log log p)`，相对逐整数扫描是候选空间的改进。
[开放] 本模块没有证明或实现最坏情形次二次的符号算法；现有结果不能回答为「能」。
随机采样是低成本基线，不是确定性最小解保证。
[开放] 解析数论界本身未形式化；Python 中大于等于 2^64 的输入需要调用者提供素数证书
（`assume_prime=True`），接口不会自行验证该证书。
## 复现与结果

[实验] 在云端仓库根目录运行：

```bash
.venv/bin/python benchmarks/scripts/bench_nonresidue.py \
  --samples 20 --bits 16 32 64 --output benchmarks/results/nonresidue
```

输出目录中的 `meta.json` 固定记录 seed、输入哈希、提交号与 `git_dirty`。
首次完整基准在 M1 提交前运行，`commit` 为干净基线 `e903996`，工作树为
`git_dirty: true`；这是运行状态的真实记录，不冒充已提交代码。
脚本只做算法计数与单次墙钟计时，计时样本较小，不作严格性能结论。
