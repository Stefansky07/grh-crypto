# TechStack

## 1. 语言与框架

| 用途 | 选型 | 版本 / 说明 |
| --- | --- | --- |
| 参考实现与实验 | Python | 3.13（云端 `/usr/bin/python3`），虚拟环境 `.venv/` |
| 大整数加速（可选） | `gmpy2` | 仅用于大规模实验；参考实现保持纯 Python 可运行 |
| 交叉验证 | `sympy` | 素性、因子分解、有限域多项式结果核对，**不**作为被测实现 |
| 测试 | `pytest`、`hypothesis` | 单元测试 + 性质测试 |
| 数据与绘图 | `numpy`、`pandas`、`matplotlib` | 实验汇总与图表 |
| 形式化验证 | Lean 4 `v4.19.0` + Mathlib | Mathlib 固定在 `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| 文献 | arXiv / DOI / 作者主页 | 每条引用记录 URL 与定理编号 |

云端 Lean 工具链位于 `/workspace/scratch/lean-4.19.0.yfSbeOAD/lean-4.19.0-linux/bin`，使用前加入 `PATH`。

## 2. 目录结构约定

```text
grh-crypto/
├── RESEARCH_PLAN.md  PRD.md  TechStack.md  REPORT.md
├── pyproject.toml
├── common/            # 公共工具：模幂计数、符号、筛法、分解接口、多项式算术
├── nonresidue/        # Q2  M1
├── modular_sqrt/      # Q3  M2
├── primality/         # Q1  M3
├── primitive_root/    # Q4  M4
├── generator/         # Q5  M5
├── prime_search/      # Q6  M6（等差数列素数搜索）
├── ntt/               # Q6  M6（单位根与变换）
├── kth_root/          # Q9  M7
├── irreducible/       # Q8  M8
├── poly_factor/       # Q7  M9
├── field_iso/         # Q10 M10
├── tests/             # pytest，文件名 test_<模块>.py
├── benchmarks/
│   ├── scripts/       # 实验脚本 bench_<模块>.py
│   ├── results/       # 提交的结果摘要（CSV、PNG、元数据 JSON）
│   └── _runs/         # 原始运行输出（git 忽略）
├── proofs/            # qXX_<主题>.md：文献、推导、结论
├── lean/              # 统一 Lake 工程
│   ├── lakefile.toml  lean-toolchain  lake-manifest.json
│   └── GrhCrypto/     # 每题一个文件，如 Nonresidue.lean、TonelliShanks.lean
├── docs/advisor-log.md
└── scripts/e2e.sh
```

- 每个算法目录是一个 Python 包（含 `__init__.py`），对外暴露纯函数；所有函数接受可选的 `counter` 参数用于统计模幂/符号评估次数。
- 现有 `lean/tonelli/` 迁移为 `lean/GrhCrypto/TonelliShanks.lean`，迁移后删除旧工程目录。

## 3. 数据存储

- 无数据库。实验输入由固定种子的生成器产生，参数写入 `benchmarks/results/<实验>/meta.json`（提交号、命令、Python/Lean 版本、CPU、种子、重复次数）。
- 汇总数据以 CSV 提交；原始大文件放 `benchmarks/_runs/` 不入库。
- 文献元数据写在各自 `proofs/qXX_*.md` 的「参考文献」小节。

## 4. 测试方案

- **单元测试**：每个模块覆盖正确输出、边界输入（$p=2,3$、零、非剩余、无解、$v_2(p-1)$ 很大、Carmichael 数、强伪素数）。
- **交叉验证**：小范围穷举核对最小性（最小非剩余、最小原根、最小见证），与 `sympy` 结果比对。
- **性质测试**：`hypothesis` 生成随机素数与输入，检查 $x^2\equiv a$、$x^k\equiv a$、阶的精确性、NTT 往返、多项式分解乘回原式、同构保持加法与乘法。
- **Lean 检查**：`lake build` 成功；脚本扫描源码禁止 `sorry`/`admit`/自定义 `axiom`，并对主要定理执行 `#print axioms`。
- **e2e**：`scripts/e2e.sh` 依次执行 Python 依赖检查 → `pytest -q` → `lake build` → 公理检查 → 每个实验脚本的 `--smoke` 小规模运行，任一步失败即退出非零。

## 5. 运行与构建命令

```bash
# 云端登录
ssh agent@grh-crypto-cloud
cd /workspace/grh-crypto

# Python 环境
python3 -m venv .venv && . .venv/bin/activate
pip install -e '.[dev]'

# 测试
pytest -q

# Lean
export PATH=/workspace/scratch/lean-4.19.0.yfSbeOAD/lean-4.19.0-linux/bin:$PATH
cd lean && lake exe cache get && lake build

# 实验（示例）
python benchmarks/scripts/bench_nonresidue.py --bits 64 256 512 1024 --seed 2026

# 端到端
bash scripts/e2e.sh

# 推送
git push origin HEAD:main
```
