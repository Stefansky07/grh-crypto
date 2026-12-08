# grh-crypto

研究密码学中用于公开参数生成和有限域运算的确定性基础数论算法。项目从文献中的搜索界出发，实现参考算法、验证输出，并在可复现输入上比较确定性搜索与随机化基线。

**项目状态**　M0 基础设施与 M1 最小二次非剩余模块已完成；其余模块按 `RESEARCH_PLAN.md` 推进。当前进度见 [`docs/progress.md`](docs/progress.md)。

## GRH 的范围与证明状态

本项目默认使用 **Dirichlet GRH**，即对 Dirichlet 特征对应的 $L$ 函数，临界带 $0<\Re(s)<1$ 内的零点都满足 $\Re(s)=1/2$。每个算法注明具体依赖的定理和输入前提。核查日期为 2026 年 12 月 8 日。

2026 年 11 月 20 日，Levent Alpöge 公布了用 Lean 写成的证明，覆盖经典黎曼猜想及 Dirichlet GRH。MIT 的 Andrew V. Sutherland 公布了独立检查记录。本仓库仍把 GRH 界作为显式假设，不把该公告当作形式化依赖，也不声称证明 GRH。一般数域的 Dedekind ζ 函数、一般 Hecke $L$ 函数和自守 $L$ 函数不在本项目范围内。 [Alpöge 公告](https://alpo.ge/remark.pdf) · [MIT 验证记录](https://math.mit.edu/~drew/grh/)

Clay 数学研究所于 2026 年 12 月 4 日就经典黎曼猜想的公告发表声明，表示将继续跟进理解和评估过程。本文沿用「在 Dirichlet GRH 下」的条件式表述。 [Clay 数学研究所声明](https://www.claymath.org/news/millennium-prize-problems-update/)

## 目录

| 目录 | 研究任务 |
| --- | --- |
| [`common/`](common/) | 计数算术、素性与符号工具。 |
| [`primality/`](primality/) | Miller 强伪素数测试的确定性底数范围。 |
| [`nonresidue/`](nonresidue/) | 奇素数模下的最小二次非剩余搜索。 |
| [`modular_sqrt/`](modular_sqrt/) | Tonelli–Shanks、Cipolla 与快捷路径。 |
| [`primitive_root/`](primitive_root/) | 给定 `p−1` 分解的原根搜索。 |
| [`generator/`](generator/) | 指定阶的素域子群生成元。 |
| [`prime_search/`](prime_search/) | 指定互素剩余类中的最小素数。 |
| [`ntt/`](ntt/) | NTT 友好素数与本原单位根。 |
| [`benchmarks/`](benchmarks/) | 可复现输入、对照算法与测量结果。 |
| [`proofs/`](proofs/) | 定理来源、推导与结论标签。 |
| [`tests/`](tests/) | 正确性验证与边界用例。 |

## 快速验证

```bash
.venv/bin/python -m pytest -q
scripts/e2e.sh
```

`e2e.sh` 在云端固定 Lean 4.19.0/Mathlib 环境中执行测试、构建、公理审计和基准冒烟实验。首个完整实验与文献结论见 [`proofs/q02_least_nonresidue.md`](proofs/q02_least_nonresidue.md)。

项目采用 [MIT 许可证](LICENSE)。
