# grh-crypto

研究密码学中用于公开参数生成和有限域运算的确定性基础数论算法。项目从文献中的搜索界出发，计划实现参考算法、验证输出，并在可复现的输入上比较确定性搜索与随机化基线。

**项目状态**　研究框架已初始化。算法实现、自动化测试与基准实验均待完成。

## GRH 的范围与证明状态

本项目默认使用 **Dirichlet GRH**，即对 Dirichlet 特征对应的 $L$ 函数，临界带 $0<\Re(s)<1$ 内的零点都满足 $\Re(s)=1/2$。每个算法都注明具体依赖的定理和输入前提。核查日期为 2026 年 12 月 8 日。

2026 年 11 月 20 日，Levent Alpöge 公布了用 Lean 写成的证明，覆盖经典黎曼猜想及 Dirichlet GRH。MIT 的 Andrew V. Sutherland 公布了独立检查记录，核对了定理陈述并用多个内核验证。该次核查的范围为黎曼 ζ 函数和所有 Dirichlet 特征的 $L$ 函数。一般数域的 Dedekind ζ 函数、一般 Hecke $L$ 函数和自守 $L$ 函数需要另行核对各自的结论。 [Alpöge 公告](https://alpo.ge/remark.pdf) · [MIT 验证记录](https://math.mit.edu/~drew/grh/)

Clay 数学研究所于 2026 年 12 月 4 日就经典黎曼猜想的公告发表声明，表示将继续跟进理解和评估过程。本文沿用原论文的「在 Dirichlet GRH 下」表述，以标明结论的数学依赖。 [Clay 数学研究所声明](https://www.claymath.org/news/millennium-prize-problems-update/)

## 目录

| 目录 | 研究任务 |
| --- | --- |
| [`primality/`](primality/) | 研究 Miller 强伪素数测试的确定性底数范围，并比较随机底数和无条件的 AKS 判定。 |
| [`nonresidue/`](nonresidue/) | 寻找奇素数模下的最小二次非剩余，验证候选搜索范围。 |
| [`modular_sqrt/`](modular_sqrt/) | 实现奇素数模下的 Tonelli–Shanks，单独测量寻找非剩余和求根的成本。 |
| [`primitive_root/`](primitive_root/) | 在给定 `p−1` 素因子分解时搜索素域乘法群原根。 |
| [`generator/`](generator/) | 在给定阶的素域子群中寻找生成元，并验证其精确阶。 |
| [`prime_search/`](prime_search/) | 搜索指定互素剩余类中的最小素数，以及给定位长的素数。 |
| [`ntt/`](ntt/) | 搜索适合数论变换的素数与单位根，验证卷积。 |
| [`benchmarks/`](benchmarks/) | 基准输入、对照算法、测量指标与复现计划。 |
| [`proofs/`](proofs/) | 定理来源、适用范围与算法依赖。 |
| [`tests/`](tests/) | 正确性验证计划与边界用例。 |

首个实验计划实现最小二次非剩余和 Tonelli–Shanks，在相同素数上比较候选数、求根耗时和预计算的影响。详见[基准测试计划](benchmarks/README.md)。

项目采用 [MIT 许可证](LICENSE)。
