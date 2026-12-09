# Worker B 进度

## M8 / Q08 不可约多项式（已验收）

- [证明] 实现稀疏 \(\mathbb F_p[x]\) 算术、Rabin 与 Ben–Or 不可约判定、字典序确定性构造与固定种子随机构造。
- [实验] `pytest -q tests/test_irreducible.py`：24 passed；穷举 `p ∈ {2,3,5,7}`、`1 ≤ n ≤ 5` 的首一多项式，与 SymPy 交叉验证。
- [实验] 固定种子 2026 的 13 组基准写入 `benchmarks/results/irreducible/{summary.csv,meta.json}`。
- [Lean] `GrhCrypto.Irreducible` 构建成功，3 个引理均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。
- [开放] 未形式化完整 Rabin 判定，未核实 Adleman–Lenstra 原初条件与显式常数；随机构造是启发式而非 GRH 确定性算法。
