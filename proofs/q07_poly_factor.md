# Q07 有限域多项式分解：文献、推导与实验

## 问题与结论

给定 \(\mathbb F_p[x]\) 中的多项式 \(f\)，计算其不可约因子及重数。本文实现无平方因子分解（SFF）、不同次数分解（DDF）与等次数分解（EDF）。**精确的字典序 EDF 确定且完备，但最坏情况是指数搜索；固定种子的随机 EDF 是 Las Vegas 算法，成功概率来自穷举比较，而不是 GRH。** Evdokimov 的 GRH 准多项式结果给出更强的理论上界，本项目没有复现其代数群算法。

## 算法与正确性

### 无平方因子分解 \([证明]\)

写 \(f=\prod_i h_i^i\)，其中各 \(h_i\) 首一、平方自由且两两互素。令 \(c=\gcd(f,f')\)、\(w=f/c\)。在 \(p\nmid i\) 时，\(h_i\) 在 \(w\) 中恰出现一次而在 \(c\) 中恰出现 \(i-1\) 次；故
\[
y_i=\gcd(w,c),\qquad z_i=w/y_i
\]
恰含重数为 \(i\) 的因子。迭代 \(w\leftarrow y_i\)、\(c\leftarrow c/y_i\)。循环结束后，剩余 \(c\) 是指数均被 \(p\) 整除的 \(p\) 次幂；在特征 \(p\) 中系数本身也是 \(p\) 次幂，因为 \(a^p=a\) 对 \(a\in\mathbb F_p\) 成立。取多项式 \(p\) 次根并把重数乘 \(p\)，递归即可。导数为零的输入由 \(c=f\) 进入此分支，不会死循环。

### 不同次数分解 \([证明]\)

对平方自由 \(f\)，令 \(x^{(p^d)}\bmod f=h_d\)。由有限域理论，\(\deg\gcd(h_d-x,f)\) 等于所有次数整除 \(d\) 的不可约因子的总次数。依次取 gcd 并从剩余多项式除去，在 \(d=1,2,\ldots\) 时得到每个次数类。实现把 \(h_d\) 对新的剩余多项式取模，保持后续 Frobenius 幂计算有效；循环条件 \(2d\le\deg f_{\rm rem}\) 保证只需提取到最小可能剩余因子次数。

### 等次数分解 \([证明]\)

设首一平方自由 \(g\) 是 \(r\) 个互异不可约 \(d\) 次因子的乘积，\(R=\mathbb F_p[x]/(g)\)。对候选 \(h\in R\)，计算
\[
T(h)=h+h^p+\cdots+h^{p^{d-1}}.
\]
\(T(h)\) 在每个 \(d\) 次域的剩余类中是常数。对不同因子取模后，\(T(h)-1\) 的 gcd 若给出非平凡真因子，就完成一次拆分。枚举全部 \(p^{\deg g}\) 个剩余类时，存在一个能分离任意给定因子对的候选，因此确定性版本完备；随机版本重复采样同一分裂过程，不计失败概率的墙钟时间，也不宣称输入无关的最坏情况界。输入必须平方自由且次数被 \(d\) 整除，实现显式检查这些前提。

完整分解按 SFF 分组保留重数，再对每组执行 DDF 与 EDF。测试不仅比较 SymPy 因子表，还把所有因子按重数乘回原多项式。

## 文献定位

- **Berlekamp (1967), “Factoring polynomials over finite fields”**, Bell System Technical Journal 46:1853–1859. DOI: [10.1002/j.1538-7305.1967.tb01174.x](https://doi.org/10.1002/j.1538-7305.1967.tb01174.x)。大域核方法；本实现采用 Frobenius/trace 路线而非完整 Berlekamp 矩阵算法。
- **Cantor–Zassenhaus (1981), “A fast algorithm for factoring polynomials over finite fields”**, SIAM J. Comput. 10:576–580. DOI: [10.1137/0210041](https://doi.org/10.1137/0210041)。随机多项式时间分解；本文的 EDF 是标准 trace 分裂策略，不声称逐字复现原文的所有优化。
- **Evdokimov (1994), “Efficient factorization of polynomials over finite fields”**, SIAM J. Comput. 23:795–803. DOI: [10.1137/S0097539792221877](https://doi.org/10.1137/S0097539792221877)。在广义黎曼猜想下，对一般有限域多项式得到 \(\operatorname{poly}(n^{\log n},\log |k|)\) 的确定性准多项式时间算法。[开放] 未核实原文每个定理编号、常数与群论构造细节，未实现此算法。
- **Rónyai (1988), “Factoring polynomials over finite fields”**, J. Algorithms 9:378–388. DOI: [10.1016/0196-6774(88)90027-3](https://doi.org/10.1016/0196-6774(88)90027-3)；**Rónyai (1992), “Galois groups and factoring polynomials over finite fields”**, SIAM J. Comput. 21:911–923. DOI: [10.1137/0405026](https://doi.org/10.1137/0405026)。小次数及交换 Galois 群等特殊情形的 GRH 确定性结果。[开放] 原初假设与精确范围以原文为准。
- **Huang (1991), “Factorization of polynomials over finite fields and factorization of primes in algebraic number fields”**, J. Algorithms 12:464–469. DOI: [10.1016/0196-6774(91)90004-H](https://doi.org/10.1016/0196-6774(91)90004-H)。GRH 下特殊多项式的确定性分解；[开放] 未复核其全部技术条件。
- **SymPy `factor_list` 文档**：<https://docs.sympy.org/latest/modules/polys/domainmatrix.html>（仅作独立交叉验证）。

## 实验

运行 `PYTHONPATH=/workspace/grh-crypto-b /workspace/grh-crypto/.venv/bin/pytest -q tests/test_poly_factor.py`，5 个测试通过，覆盖 \(p=2,3,5,7\) 的至多六次首一非零常数项多项式、重数、DDF/EDF 次数、确定性与种子 2026 随机版本的一致性、乘回验证及非法输入。

`benchmarks/scripts/bench_poly_factor.py` 在 8 组参数上交替执行确定性与随机分解，以固定种子生成输入，并把两种输出及重数乘回结果作为断言。最终运行使用 `--seconds 25`：`steady_state_repeats` 与实测 `workload_seconds=13.86` 秒记录在 `benchmarks/results/poly_factor/meta.json`；候选数与模幂调用数记录在 `summary.csv`。计时只适用于该云端环境，不是复杂度定理。

## Lean 与最终回答

`lean/GrhCrypto/PolyFactor.lean` 已验证 2 个无条件引理：

- `GRH.PolyFactor.derivative_pow_char`：特征 \(p\) 下 \(f^p\) 的导数为零，解释 SFF 的 \(p\) 次根分支；
- `GRH.PolyFactor.adjoinRoot_liftHom_root_pow`：根诱导同态保持生成元的幂，是剩余类中 Frobenius/trace 计算的代数基础。

两定理的 `#print axioms` 均只含 `propext`、`Classical.choice`、`Quot.sound`。**[文献]** GRH 下已有一般准多项式确定性分解及若干特殊情形多项式时间结果；**[证明]** 本文实现的是经典 SFF/DDF/EDF 的精确参考路线；**[实验]** 确定性与随机候选开销对照；**[开放]** 未实现 Evdokimov/Rónyai/Huang 的确定性 GRH 算法，也未形式化完整分解算法。因此本项目不能据此声称在一般情形下改进了已知的确定性复杂度。
