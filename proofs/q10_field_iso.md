# Q10：有限域显式同构与 GRH 的作用

## 结论

- [文献] Lenstra（1991）Theorem 1.2 给出有限域同构的确定性多项式时间算法，不依赖 GRH。
- [文献] Allombert 与 Narayanan 的后续工作改进了实际算法与特定复杂度界；本文只依据可核查的综述说明其关系，未核实原文全部条件。
- [证明] 给定两个次数相同的不可约首一多项式 $f,g\in\mathbb F_p[X]$，在 $L=\mathbb F_p[Y]/(g)$ 中找到 $f$ 的根 $\alpha$，则 $X\mapsto\alpha$ 诱导 $K=\mathbb F_p[X]/(f)\to L$ 的环同态；因为两边基域均为 $\mathbb F_p$、次数相同且 $f$ 不可约，该映射是双射。
- [证明] 独立寻找反向根通常不能保证两个映射互为逆映射。本实现枚举 $K$ 中 $g$ 的根 $\beta$，并选取满足 $\alpha(\beta)=\bar X$ 者，因此 $Y\mapsto\beta$ 给出的映射与正向映射互逆。
- [开放] 基本有限域同构问题在 Lenstra 之后已有无条件确定性多项式时间算法，所以 GRH 不再提供“从指数时间到多项式时间”的改进空间。是否在常数、实现或特殊变体上仍有 GRH 相关优势，需要针对具体算法另行分析。

## 文献

1. [文献] H. W. Lenstra, Jr., *Finding Isomorphisms Between Finite Fields*, Mathematics of Computation 56(193), 1991, pp. 329–347. Theorem 1.2；DOI: [10.1090/S0025-5718-1991-1052099-2](https://doi.org/10.1090/S0025-5718-1991-1052099-2)；作者公开 PDF：[Lenstra 1991b](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1991b/art.pdf#page=3)。
2. [文献] Brieulle, De Feo, Doliskani, Flori, Schost, *Computing isomorphisms and embeddings of finite fields*，综述 Lenstra、Allombert、Rains、Narayanan 等路线。PDF：[ffisom.pdf](https://doliskani.net/jake/pdfs/ffisom.pdf)；出版记录：[McMaster Experts](https://experts.mcmaster.ca/scholarly-works/3996872)。
3. [开放] 未独立核实 Allombert、Narayanan 原文的完整书目信息、定理编号与全部技术假设，因此不把这些细节作为本模块结论。

## 构造与正确性

[证明] 设 $\pi_f:K\to\mathbb F_p[X]$ 为取余映射，$\bar X$ 为 $X$ 在 $K$ 中的像。若 $\alpha\in L$ 满足 $f(\alpha)=0$，则 $\varphi(a)=\pi_g(a(\alpha))$ 定义良好。它保持加法与乘法，并由 $\varphi(\bar X)=\alpha$ 确定。由于 $K,L$ 均有 $p^n$ 个元素，$\varphi$ 是单射当且仅当是满射。

[证明] 对逆映射，取 $\beta\in K$ 满足 $g(\beta)=0$ 且 $\alpha(\beta)=\bar X$。定义 $\psi(b)=\pi_f(b(\beta))$。于是
$$\psi(\varphi(\bar X))=\alpha(\beta)=\bar X.$$
因为 $\bar X$ 生成 $K$，所以 $\psi\circ\varphi=\mathrm{id}_K$。于是 $\varphi$ 单射；由 $K,L$ 元素数相同可知 $\varphi$ 双射，故 $\psi=\varphi^{-1}$，也有 $\varphi\circ\psi=\mathrm{id}_L$。这解释了为什么不能把两个独立找到的根直接拼成互逆映射。

[证明] 一次域 $n=1$ 时，两个商环都同构于 $\mathbb F_p$。若 $f=X-a$、$g=X-b$，则正向根为 $a$，反向根为 $b$，两个由求值诱导的映射都固定基域标量。因此代码直接取两个根，不套用高次域的 $\alpha(\beta)=\bar X$ 配对条件，也不把商环生成元坐标与标量 $1$ 混为一谈。对高次域，根配对条件为 $\alpha(\beta)=\bar X$。

## Lean 核验

[Lean] `lean/GrhCrypto/FieldIso.lean` 包含：

1. `GRH.FieldIso.ringEquiv_of_card_eq`：由 Mathlib `FiniteField.ringEquivOfCardEq` 得到等基数有限域的环同构；该定义是 `noncomputable`，因为 Mathlib 使用选择构造。
2. `GRH.FieldIso.adjoinRoot_liftHom_root`：`AdjoinRoot.liftHom` 将商环生成元映到给定根。

[Lean] `lake build GrhCrypto.FieldIso` 成功；分别运行 `#print axioms`，两者均只依赖 `propext`、`Classical.choice`、`Quot.sound`。

## 实验与复现

[实验] `pytest -q tests/test_field_iso.py` 覆盖小域不可约多项式对、SymPy 不可约性交叉验证、加法与乘法保持、单位逆以及双向 round-trip。

```sh
PYTHONPATH=/workspace/grh-crypto-b \
  /workspace/grh-crypto/.venv/bin/pytest -q tests/test_field_iso.py

PYTHONPATH=/workspace/grh-crypto-b \
  /workspace/grh-crypto/.venv/bin/python \
  benchmarks/scripts/bench_field_iso.py --seconds 15 \
  --out benchmarks/results/field_iso
```

[实验] 基准固定种子 `2026`，结果写入 `benchmarks/results/field_iso/{summary.csv,meta.json}`，元数据包含实测 workload、重复次数、命令、Python 版本、提交号与 CPU。10 组参数的实测 workload 为 15.12 秒。这里测试的是显式穷举构造，不是 Lenstra 的多项式时间算法；不得把小规模实验耗时解释为复杂度定理。

[开放] 当前求根采用 \(p^n\) 规模穷举，只用于小域验证与基准；生产规模应采用文献中的多项式时间同构算法。未实现 Allombert 或 Narayanan 路线，也未核实其全部原文条件。
