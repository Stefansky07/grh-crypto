# Worker B 进度

## M8 / Q08 不可约多项式（已验收）

- [证明] 实现稀疏 \(\mathbb F_p[x]\) 算术、Rabin 与 Ben–Or 不可约判定、字典序确定性构造与固定种子随机构造。
- [实验] `pytest -q tests/test_irreducible.py`：24 passed；穷举 `p ∈ {2,3,5,7}`、`1 ≤ n ≤ 5` 的首一多项式，与 SymPy 交叉验证。
- [实验] 固定种子 2026 的 13 组基准写入 `benchmarks/results/irreducible/{summary.csv,meta.json}`。
- [Lean] `GrhCrypto.Irreducible` 构建成功，3 个引理均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [开放] 未形式化完整 Rabin 判定，未核实 Adleman–Lenstra 原初条件与显式常数；随机构造是启发式而非 GRH 确定性算法。

## M9 / Q07 多项式分解（已验收）

- [证明] 实现 SFF、DDF、EDF、完整分解与重数保留接口；确定性候选为穷举，随机候选使用固定种子 2026。
- [实验] `pytest -q tests/test_poly_factor.py`：5 passed；覆盖小域穷举、SymPy 交叉验证、因子乘回、重数与边界输入。
- [实验] `benchmarks/results/poly_factor/{summary.csv,meta.json}`：8 组参数，实测 workload 13.86 秒。
- [Lean] `GrhCrypto.PolyFactor` 构建成功，2 个引理均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [开放] 未实现 Evdokimov GRH 准多项式算法，也未形式化完整 SFF/DDF/EDF；未核实 Rónyai/Huang 原文全部条件与定理编号。

## M10 / Q10 有限域显式同构（已验收）

- [证明] 实现由不可约多项式给出的等次有限域之间的显式根诱导同构；高次域通过配对根保证双向逆映射，一次域直接取两个多项式的根并固定基域标量。
- [实验] `pytest -q tests/test_field_iso.py`：3 passed；覆盖小域不可约多项式对、SymPy 交叉验证、加法与乘法保持、单位逆及双向 round-trip。
- [实验] `benchmarks/results/field_iso/{summary.csv,meta.json}`：固定种子 2026，10 组参数，实测 workload 15.12 秒。
- [Lean] `GrhCrypto.FieldIso` 构建成功；等基数有限域环同构定义与根诱导同态引理均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [开放] 实现是穷举构造，不是 Lenstra 的无条件确定性多项式时间算法；未形式化完整显式同构算法，Allombert/Narayanan 原文细节未独立核实。
