# GRH 与显式数论算法：研究汇总报告

## 1. 范围、证据规则与总览

本报告对应 M0–M11，回答 `RESEARCH_PLAN.md` 中的十个研究问题。
代码、测试、Lean 工程与正式基准的唯一事实来源是云端仓库
`agent@grh-crypto-cloud:/workspace/grh-crypto`。本报告审阅基线为提交 `4f25033`。

证据标签严格区分五类：

- **[文献]**：已发表文献中的结论，给出 URL/DOI/arXiv 与可定位的定理号；原文访问受限时明确写出缺口。
- **[证明]**：本项目的纸面推导，或可由所给推导核验的算法正确性；不等于 Lean 验证。
- **[Lean]**：Mathlib 中由 Lean 核验的定理，必须给出定理名；不把定义计入定理数。
- **[实验]**：有限样本、计时和交叉验证，不是定理，也不支持无条件外推。
- **[开放]**：未解决、未独立核实或未形式化的内容，说明具体缺口。

**[证明] 全局边界**：本项目不证明 GRH、ERH 或 Dirichlet GRH，不把解析假设偷换为无条件结论。
外部素性证书、完整因子分解证书和显式搜索界证书是调用者提供的信任接口，不是模块内完成的证明。
随机采样不保证最小性，也不保证固定次数成功；预算耗尽不是不存在性证明。
各 Python 模块不是恒定时间或抗侧信道实现，也不面向生产密码学。

| 问题 | 模块/正式 proof | 结论摘要 | 核心交付与验证 |
| --- | --- | --- | --- |
| Q1 确定性 Miller–Rabin | M3 / `proofs/q01_miller_rabin.md` | 64 位内采用已核对的有限底数集；更强 ERH 界有明确假设与核验缺口 | 128 条数据；3 条 Lean 定理 |
| Q2 最小二次非剩余 | M1 / `proofs/q02_least_nonresidue.md` | 最小非剩余必为素数；GRH 的 \((\log p)^2\) 界是文献条件结论 | 180 条数据；6 条 Lean 定理 |
| Q3 模平方根 | M2 / `proofs/q03_tonelli_shanks.md` | 给定有效非剩余，Tonelli–Shanks 无条件正确；GRH 只进入非剩余搜索 | 基线提交 28 条 smoke 数据；历史正式运行 240 输入、1080 条汇总样本 |
| Q4 最小原根 | M4 / `proofs/q04_primitive_root.md` | 素因子测试正确判定原根；最小性来自递增扫描，外部界证书只保证区间内有解 | 196 条数据；4 条 Lean 定理 |
| Q5 指定阶子群生成元 | M5 / `proofs/q05_subgroup_generator.md` | 原根取幂构造精确阶元素；直接扫描无条件终止但不高效保证最小性 | 64 输入（176 条实测、80 条跳过占位）；4 条 Lean 定理 |
| Q6 NTT 友好素数 | M6 / `proofs/q06_ntt_friendly_prime.md` | 精确阶根支持 NTT；负循环卷积要求本原 \(2m\) 阶根 | 6 条数据；4 条 Lean 定理；负循环卷积折回缺陷已修复（2026-12-12） |
| Q7 多项式分解 | M9 / `proofs/q07_poly_factor.md` | 实现经典 SFF/DDF/EDF；随机版是 Las Vegas，不是 GRH 确定性算法 | 5 项测试、8 组基准；2 条 Lean 定理 |
| Q8 不可约多项式 | M8 / `proofs/q08_irreducible_poly.md` | Rabin/Ben–Or 判定；字典序构造最坏穷举，随机构造无固定预算成功保证 | 24 项测试、13 组基准；3 条 Lean 定理 |
| Q9 模高次根 | M7 / `proofs/q07_modular_higher_roots.md` | 完整分解与搜索成功前提下构造一根并枚举全部根；枚举本身需 d 次乘法，总成本另计验证与排序 | 19 条基准数据；历史 22,176 穷举 + 1,200 随机记录未独立复核；1 条 Lean 定理 |
| Q10 有限域显式同构 | M10 / `proofs/q10_field_iso.md` | 根配对给出显式互逆映射；Lenstra 已有无条件多项式时间算法 | 3 项测试、10 组基准；1 条 Lean 定理 |

**[实验] 统一验收**：`4f25033` 上 `pytest -q` 为 **374 passed**；Lean `lake build` 通过；
`check_lean_axioms.py` 审计 **41 条声明**，仅依赖 `propext`、`Classical.choice`、`Quot.sound`；
10 个基准脚本 `--smoke` 全部通过。完整 `scripts/e2e.sh` 已在该提交通过。
M11 只改文档，不把这些历史结果冒充本次重新运行的输出。

**[开放] 文件命名**：仓库恰好有 10 份 proof，但 `q07` 被“多项式分解”和“模高次根”复用，
没有字面 `q09_*.md`。上表按研究问题编号组织并给出真实路径；本报告不改名历史文件。

## 2. 逐题回答

### Q1：如何为 \(2^{64}\) 以内的整数给出确定性的 Miller–Rabin 素性判定？

- **[文献]** Sorenson–Webster Theorem 1.1 给出
  \(\psi_{12}=318665857834031151167461\)、
  \(\psi_{13}=3317044064679887385961981\)。因此前 12 个素数底数
  \(2,3,5,7,11,13,17,19,23,29,31,37\) 足以判定 \(0\le n<2^{64}\)。
- **[文献]** Bach 的 \(2(\ln n)^2\) 是 ERH 下对**所有整数底数**的界，不是仅素数底数界。
  原文 PDF 返回 HTTP 403，精确定理号、对数底与常数未独立逐字核对。
- **[证明]** 每个素数通过强测试；任何测试失败都是合数证书。只有调用者显式提供并认证
  “区间内每个合数均有见证”的界，扫描耗尽才能判素。实现排除会直接通过的零残差底数 \(n\)。
- **[Lean]** `MillerRabin.prime_strongProbablePrime`、`strong_witness_composite`、
  `bounded_test_correct` 分别覆盖素数通过、见证正确性和显式界下的扫描等价性。
- **[实验]** 固定种子 2026，32/64 位各 60 个半素数及 8 个固定强伪素数，共 128 行。
  随机半素数的最小见证全为 2，说明该样本存在选择偏差，不能推广为典型分布。
- **[开放]** 一般跳过规则、仅素数底数的 ERH 界、Bach 原文精确措辞和 Sinclair 七底数原始证明
  与端点未核实。Sinclair 网站仅是定位入口，不作为已验证定理引用。

### Q2：如何找到并证明最小二次非剩余？

- **[文献]** Lamzouri–Li–Soundararajan (2015) Theorem 1.1、Corollary 1.1：在 Dirichlet GRH 下，对素数 \(q\ge5\)，
  最小二次非剩余 \(n(q)<(\log q)^2\)。2017 年勘误不改变该推论。
- **[文献]** Burgess Theorem 2 给出无条件
  \(n(p)\ll_\varepsilon p^{1/(4\sqrt e)+\varepsilon}\)，常数非显式，不能直接用作固定扫描预算。
- **[证明]** 固定奇素数模数 \(p\)。若最小非剩余 \(u=ab\) 且 \(1<a,b<u\)，由
  \((a/p)(b/p)=-1\) 可知至少一个因子是非剩余，矛盾；故 \(u\) 为素数。
  从小到大只扫描素数不会漏掉最小非剩余，发现后即得最小性证书。
  若 Dirichlet GRH 给出 \(B=O((\log p)^2)\)，只扫素数把符号评估次数降为
  \(O((\log p)^2/\log\log p)\)；未证明固定 \(\delta>0\) 的 \(O((\log p)^{2-\delta})\)
  符号算法或相应总运行时间改进。
- **[Lean]** `Nonresidue.minimal_nonresidue_lt_log_sq` 把一个显式 GRH 存在性假设作为输入，
  推出已找到最小非剩余小于该界；解析界本身不是 Lean 定理的结论。
  其余五条覆盖有界证书、唯一性、见证素性和扫描终止。
- **[实验]** 固定种子 2026，16/32/64 位各 20 个素数，共 60 个素数输入、180 条数据；
  CSV 策略为 `integer`、`prime_only`、`random` 三种（含表头共 181 行）。
  计时只描述这些输入，不验证 Burgess 常数或 GRH 界。
- **[开放]** 本项目没有形式化 Legendre 符号计算或次二次算法；Bach 原刊关于最小特征
  非剩余的精确定理号和常数也未独立核对。

### Q3：如何无条件实现模平方根，并明确 GRH 的作用位置？

- **[证明]** 给定模 \(p\) 的有效二次非剩余 \(z\)，Tonelli–Shanks 的状态不变量收敛，
  至多 \(s-1\) 轮，其中 \(p-1=2^s q\)、\(q\) 为奇数。结论无条件；
  确定性**找到** \(z\) 才可使用 GRH 解析界。
- **[文献]** HAC Algorithm 3.34 与 Fact 3.35 给出基本算法；
  Algorithm 3.36 给出 \(p\equiv3\pmod4\) 的捷径；Algorithm 3.37 与 Fact 3.38 给出
  \(p\equiv5\pmod8\) 的 Atkin 型路径；Algorithm 3.39 与 Fact 3.40 给出 Cipolla 算法。
  §3.12 的 Note 3.5 说明 §3.5 的历史归属。
- **[Lean]** `TonelliShanks.tonelli_shanks_of_square` 在平方见证、分解和非剩余方程显式给定下
  得到平方根；`tonelli_initial_invariants` 需要奇素数、\(s\ge1\)、奇 \(q\)、相应 \(q\ne0\) 及两个欧拉方程，
  但不同时要求乘积分解；`tonelli_shanks_of_euler` 把 \(q\ne0\) 传给初始化，
  乘积分解假设 \(_hprod\) 未实际使用。
  另外 10 条引理覆盖状态更新、最小指数、阶与收敛。
- **[实验]** 固定种子 2026，16/32/64 位、\(v_2(p-1)=1,2,3,4\) 各 20 个素数，
  共 240 个输入。提交内 `summary.csv` 为 28 条 smoke 数据（含表头 29 行），
  `meta.json` 也记录 `--smoke`；历史正式运行有 240 输入、1080 条汇总样本的日志支持，
  但完整逐行正式 CSV 未随基线提交，不能称其已入库。
- **[开放]** Cipolla 顺序参数搜索的 GRH 多项式界、解析数论以及 Python 函数全部返回行为的
  形式化尚未完成。基准未把有限样本计时写成复杂度改进。

### Q4：如何找到最小原根，哪些步骤依赖 GRH？

- **[文献]** Shoup Theorem 3 在 ERH 下给出最小原根
  \(g(p)=O(r^4(\log r+1)^4(\log p)^2)\)，其中 \(r\) 为 \(p-1\) 的不同素因子数。
  已核对该渐近界；原文未给出已核对的数值绝对常数。
- **[证明]** 对非零 \(g\) 和认证为完整的素因子集 \(S\)，
  \(g\) 是原根当且仅当对所有 \(\ell\in S\) 有 \(g^{(p-1)/\ell}\ne1\)。
  顺序扫描返回最小原根；随机采样只返回某个原根，不保证最小性。
  完整分解或外部显式界证书是输入，不由本模块证明。
- **[Lean]** `PrimitiveRoot.passes_prime_factor_test_iff` 与
  `passes_prime_factor_test_iff_isPrimitiveRoot` 给出判定等价性；
  `not_isPrimitiveRoot_zero` 排除零；`exists_bounded_primitive_root` 在显式界内给出最小性。
- **[实验]** 13 个固定输入加 16/32/64 位各 12 个素数，共 49 个输入；四策略合计 196 条数据，
  其中 147 条随机化。
  批量共享平方减少实际共享计算，但每行标量等价指数数没有减少；文档中的批量调用数
  不用于声称渐近或实测改进。
- **[开放]** Wang 原文可定位，但 OCR 丢失指数/下标，精确公式未核实；Shoup 数值常数未核对；
  独立原根存在性的自然数见证接口尚未形式化。未声称优于文献。

### Q5：如何构造指定阶 \(d\mid p-1\) 的子群生成元？

- **[证明]** 精确阶判据为
  \(\operatorname{ord}(x)=d\iff x^d=1\land\forall\text{素数 }\ell\mid d,\ x^{d/\ell}\ne1\)。
  若 \(g\) 是原根，则 \(x=g^{(p-1)/d}\) 的阶恰为 \(d\)。
  直接扫描候选并作素因子测试会终止，因为精确阶元素共有 \(\varphi(d)>0\) 个；
  终止性不提供高效最小性或最小候选的解析界。
- **[Lean]** `Subgroup.exact_order_of_pow_and_tests` 覆盖判据的充分方向；
  `orderOf_primitive_root_power` 与 `order_eq_of_primitive_root` 覆盖取幂阶；
  `isOfFinOrder_residue` 用费马小定理给出有限阶见证。
- **[实验]** 固定种子 2026，4 个固定输入加 16/32/64 位各 20 个素数，共 64 输入、256 条数据；
  其中 176 条实测、80 条跳过占位（空结果、`0.0` 耗时），不能把占位行当作 20 次测量中位数。
  实测部分约 17.5 秒。原根构造不保证最小；总成本包含原根搜索，
  返回证书成本不包含该搜索。大输入直接扫描因不可控而未伪造计时。
- **[开放]** 一般 \(d\) 的最小候选 GRH 界、逆向判定及独立存在性接口未形式化。
  Shoup 的 ERH 界只直接覆盖最小原根，不能自动当作一般 \(d\) 的定理。

### Q6：如何选择 NTT 友好素数并避免卷积长度错误？

- **[证明]** 若素数 \(p\) 满足 \(N\mid p-1\)，取原根 \(g\) 与
  \(\zeta=g^{(p-1)/N}\)，则 \(\zeta\) 的精确阶为 \(N\)。该根支持相应 NTT；
  长度足够时，补零 NTT 可计算线性卷积。负循环卷积需要本原 \(2m\) 阶根，
  普通 \(m\) 阶根不能替代。
- **[Lean]** `NTT.exists_primitive_root`、`primitive_root_power_order`、
  `isPrimitiveRoot_power`、`exists_exact_order_root` 覆盖原根存在、精确阶和单位根存在性。
- **[实验]** 固定种子 2026，\(N=256,1024\)，顺序扫描、小素数筛、随机采样各一行，共 **6 条数据**。
  六条素数搜索各计时一次；只有顺序策略的两条 NTT 工作负载重复 8 次并取中位数，
  其余四条该字段为空。六条搜索都找到 62 位素数，仅说明这些参数下构造成功。
- **[开放]** Dirichlet GRH 下显式最小素数界和区间素数计数常数未核实；
  递归 NTT 复杂度与 Python 全部返回行为未形式化。Dirichlet GRH 下 \(P(1,N)\le(\varphi(N)\log N)^2\)（\(N>3\)，LLS Corollary 1.2）不等于指定字长区间内素数计数和搜索成本界。顺序与预筛策略按 \(c\) 递增扫描，成功时返回该区间内最小合格素数；
  随机策略没有最小性保证。
- **[实验] 已修复缺陷**（2026-12-12）：负循环卷积应把乘积系数折为 \(c_i-c_{i+m}\)，
  基线 `4f25033` 的实现只保留低 \(m\) 项。反例：\(p=5,m=2,A=B=x\)，正确结果为 \(x^2\equiv4\)，
  旧实现返回零多项式。现已补上折回相减，并增加该反例和满长度输入与朴素折回的对照测试。

### Q7：如何分解有限域多项式，GRH 是否必要？

- **[文献]** Berlekamp、Cantor–Zassenhaus 给出经典分解路线；Rónyai、Evdokimov 与 Huang
  已在相关 GRH/解析假设下研究一般确定性算法。本项目没有实现这些算法。
- **[证明]** Python 实现 SFF、DDF、EDF、完整分解及重数保留。确定性候选为字典序穷举，
  最坏需要指数搜索。独立随机抽样模型下，返回的分裂可验证，未证明固定预算成功概率或
  期望界；实现持续抽样直至成功，没有固定预算。固定 `seed=2026` 只给出一条可复现轨迹，
  不能代替随机模型的期望界，随机性也不是 GRH 的替代品。
- **[Lean]** `GRH.PolyFactor.derivative_pow_char` 证明特征 \(p\) 域中 \(f^p\) 的形式导数为零；
  `adjoinRoot_liftHom_root_pow` 证明根诱导同态保持幂。完整分解未形式化。
- **[实验]** 5 项专项测试覆盖小域穷举、SymPy 交叉验证、乘回、重数和边界输入；
  8 组基准 workload 为 13.86 秒。有限域结果不支持大输入复杂度结论。
- **[开放]** Evdokimov 1994 等原文的全部原始假设、定理号和显式常数未独立核实；
  未实现其 GRH 准多项式算法。SymPy `factor_list` 链接指向的工具文档页未逐项对齐，
  仅作为工具入口，不作为定理引用。

### Q8：如何构造并证明不可约多项式？

- **[文献]** Rabin 与 Ben–Or 给出基于 Frobenius 幂和多项式 gcd 的精确不可约判定。
- **[证明]** 本实现复用该判定。字典序搜索返回给定次数、首一约束下的最小不可约多项式，
  但最坏可能枚举 \(p^n\) 个候选，不是条件多项式时间算法。
  固定种子随机采样最多 10,000 次后显式失败；没有证明固定预算成功概率。
- **[Lean]** `GRH.Irreducible.frobenius_surjective` 证明有限域 Frobenius 满射；
  两条 `GRH.Irreducible.adjoinRoot_liftHom_*` 引理覆盖根诱导同态及其保持性，不要求不可约性。
- **[实验]** 24 项专项测试；对 \(p\in\{2,3,5,7\}\)、\(1\le n\le5\) 的首一多项式穷举，
  合计 23,937 个不同的首一候选（\(\sum_{p\in\{2,3,5,7\}}\sum_{n=1}^5p^n\)）。
  测试循环界为 \(p^{n+1}\)，每个不同候选重复检查 \(p\) 次；13 组基准 workload 为 11.04 秒。
- **[开放]** Adleman–Lenstra 原初解析假设、显式常数及 Shoup 筛法界未独立核实或复现；
  完整 Rabin 判定未形式化。不得把本项目的穷举/随机构造描述为已实现的 GRH 确定性算法。

### Q9：如何求模高次根，并列出全部根？

- **[文献]** Adleman–Manders–Miller Theorem III 在显式 ERH 假设下，对固定指数和素数模数，
  确定性找到一个最小根或报告无根；不是列出全部根，也不是一般有限域结论。
  Theorem IV 允许指数也作为输入，但其界含指数值的线性因子。
- **[证明]** 令奇素数 \(p\)、\(n=p-1\)、\(d=\gcd(k,n)\)。非零 \(a\) 有 \(k\) 次根当且仅当
  \(a^{n/d}=1\)；若 \(a=g^i\)，则有根当且仅当存在 \(j\) 使 \(kj\equiv i\pmod n\)，
  等价于 \(d\mid i\)。根数恰为 \(d\)，不是 \(k\)。若 \(r^d=a\)、\(k_0=k/d\) 且
  \(s\equiv k_0^{-1}\pmod{n/d}\)，则 \((r^s)^k=(r^d)^{sk_0}=a^{sk_0}=a\)，因为 \(a^{n/d}=1\)。
  最后枚举阶为 \(d\) 的核；核分量必须先投影并按实际 \(q\)-指数截短。
- **[Lean]** `KthRoot.prime_residue_iff` 仅覆盖素数 \(\ell\mid p-1\) 的欧拉判别，
  不假设 GRH；一般 AMM 修正、逆元提升与核枚举没有 Lean 证明。
- **[实验]** 据 M7 历史记录，22,176 个小域穷举与 1,200 个随机案例通过 SymPy 对照；
   Advisor 未找到可独立复核的逐案记录或同规模脚本，故只作历史记录，不据此验收。
  当前可核对的 19 行基准中，11 个根案例先取见证 \(x\) 再令 \(a=x^k\)，另有 8 个非剩余案例；
  每行重复 300 次，约 8.03 秒；另有 15 项专项测试。实验不证明解析搜索界或修正不变量。
- **[开放]** 一般复合 \(k\) 的 AMM 素数幂修正尚未给出与 `kth_root/roots.py:77–104` 一致的
  不变量和闭合纸面推导；现有有限样本对照不填补该证明缺口。全部根枚举、Python 返回行为
  及解析搜索界未形式化。取得一根与核生成元后，枚举 \(d\) 个根本身需 \(d\) 次乘法，
  实现另逐根验证幂并排序，总成本不是单纯 \(O(d)\)；无一般多项式时间承诺。
  大于等于 \(2^{64}\) 的输入或素因子证书仍是信任接口。

### Q10：如何给出两个有限域的显式同构？

- **[文献]** Lenstra 1991 Theorem 1.2 已给出无需 GRH 的确定性多项式时间同构算法，
  因此 GRH 不再提供“指数到多项式”的基本改进空间。
- **[证明]** 本实现从不可约多项式出发，通过正向根和反向根配对构造互逆映射，
  而不是简单拼接两个独立根；一次域直接取根并固定基域标量。
  小域构造依赖 \(p^n\) 穷举，不是文献多项式算法。
- **[Lean]** `GRH.FieldIso.adjoinRoot_liftHom_root` 证明根在同态下的像。
  `GRH.FieldIso.ringEquiv_of_card_eq` 是 `noncomputable def`，通过 Mathlib 构造等基数有限域
  的环同构，**不是** 41 条定理之一，也没有形式化本项目的显式算法。
- **[实验]** 3 项专项测试覆盖小域多项式对、SymPy 对照、加法/乘法保持、单位逆和
  双向 round-trip；10 组基准 workload 为 15.12 秒。
- **[开放]** Allombert/Narayanan 原文书目、定理号和技术假设未独立核实；
  Lenstra 的完整算法及其多项式复杂度未形式化。

## 3. 核心指标与复现入口

**[实验] 结果规模**：结果目录共 10 个。以下“数据行”均不含表头；M2 另列物理行数。
  这些是基线提交内的结果，不表示每项功能均无开放缺陷：

| 结果目录 | 规模 | 复现脚本 |
| --- | --- | --- |
| `miller_rabin/` | 128 数据行 | `benchmarks/scripts/bench_miller_rabin.py` |
| `nonresidue/` | 180 数据行 | `benchmarks/scripts/bench_nonresidue.py` |
| `modular_sqrt/` | 28 数据行 smoke 汇总（29 物理行含表头）；历史正式运行 1080 条汇总样本，逐行 CSV 未入库 | `benchmarks/scripts/bench_modular_sqrt.py` |
| `primitive_root/` | 196 数据行 | `benchmarks/scripts/bench_primitive_root.py` |
| `subgroup_generator/` | 64 case × 4 行数据 | `benchmarks/scripts/bench_subgroup_generator.py` |
| `ntt_prime/` | 6 数据行 | `benchmarks/scripts/bench_ntt_prime.py` |
| `poly_factor/` | 8 数据行 | `benchmarks/scripts/bench_poly_factor.py` |
| `irreducible/` | 13 数据行 | `benchmarks/scripts/bench_irreducible.py` |
| `kth_root/` | 19 数据行 | `benchmarks/scripts/bench_kth_root.py` |
| `field_iso/` | 10 数据行 | `benchmarks/scripts/bench_field_iso.py` |

**[实验] 环境**：云端 Python 3.13.5，Lean 4.19.0，Mathlib
`c44e0c8ee63ca166450922a373c7409c5d26b00b`；x86_64，Intel Xeon Platinum 8573C，5 个在线 CPU。
基准元数据分别保存于各目录的 `meta.json` 或 `metadata.json`；部分早期元数据未记录 CPU，
以仓库环境记录补充，不伪造逐目录硬件字段。Q5/Q6/Q9 元数据缺 `command` 字段，
Q5 有 80 条跳过占位；不能据此勾选“全部基准完整且功能已验收”。

在云端仓库根目录运行：

```bash
.venv/bin/python -m pytest -q
(cd lean && lake build)
.venv/bin/python scripts/check_lean_axioms.py
scripts/e2e.sh
```

`e2e.sh` 会执行 pytest、Lean 构建、41 条声明公理审计和 10 个基准 `--smoke`，
冒烟输出写入 `benchmarks/_runs/`，不覆盖正式结果。重跑完整基准请使用上表脚本及其参数，
正式结果提交在 `4f25033`。未承诺不同硬件上复现相同墙钟时间。

## 4. 全部 41 条 Lean 声明

**[Lean] 审计口径**：以下按源码完全限定名列名，共 41 条。审计脚本匹配 `theorem|lemma`，
不统计裸 `def`；全部无 `sorry`/`admit`/自定义 `axiom`，公理依赖仅为允许的三项。
`GRH.FieldIso.ringEquiv_of_card_eq` 是非可计算定义，不计入此表。
两个文件中的短名 `adjoinRoot_liftHom_root` 命名空间不同，不是重复声明。

### M3 / Q1：`MillerRabin.lean`（3）

1. `MillerRabin.prime_strongProbablePrime`：每个素数对任意自然数底数通过强测试。
2. `MillerRabin.strong_witness_composite`：强测试失败推出 \(\neg n.\mathrm{Prime}\)；在 \(n\ge2\) 下即合数。
3. `MillerRabin.bounded_test_correct`：显式全合数见证界下，扫描通过等价于素性。

### M1 / Q2：`Nonresidue.lean`（6）

4. `Nonresidue.exists_bounded_nonresidue`：显式区间内存在非剩余则有界最小证书。
5. `Nonresidue.bounded_nonresidue_unique`：同一区间的有界最小证书见证唯一。
6. `Nonresidue.prime_of_isNonresidue_of_minimal`：无更小非剩余的非剩余 \(n\ge2\) 为素数。
7. `Nonresidue.prime_of_bounded_nonresidue`：有界最小非剩余见证必为素数。
8. `Nonresidue.scan_terminates_of_existence`：存在有界非剩余时扫描得到最小且有素性的见证。
9. `Nonresidue.minimal_nonresidue_lt_log_sq`：以显式 GRH 存在性假设为输入推出最小性上界。

### M2 / Q3：`TonelliShanks.lean`（13）

10. `TonelliShanks.two_ne_zero`：\(p\ne2\) 时 \(2\ne0\)。
11. `TonelliShanks.neg_one_ne_one`：\(p\ne2\) 时 \(-1\ne1\)。
12. `TonelliShanks.neg_one_ne_one_units`：单位群中 \(p\ne2\Rightarrow-1\ne1\)。
13. `TonelliShanks.two_pow_pred_mul_two`：\(i\ge1\) 时 \(2^{i-1}\cdot2=2^i\)。
14. `TonelliShanks.sq_eq_one_iff_units`：素数域单位群中 \(y^2=1\iff y=1\lor y=-1\)。
15. `TonelliShanks.exists_min_i`：非平凡 \(t\) 满足 \(t^{2^{m-1}}=1\) 时有最小中间指数。
16. `TonelliShanks.pow_two_pow_pred_eq_neg_one`：精确阶 \(2^i\) 元素的中间幂为 \(-1\)。
17. `TonelliShanks.tonelli_step`：在显式不变量下，Tonelli–Shanks 一步更新保持正确性。
18. `TonelliShanks.tonelli_step'`：非平凡状态下存在满足更新条件的 \(i\)；最小性另由 `exists_min_i` 提供。
19. `TonelliShanks.tonelli_shanks_correct`：从三个不变量强归纳得到平方根。
20. `TonelliShanks.tonelli_initial_invariants`：奇素数、\(s\ge1\)、奇 \(q\)、\(q\ne0\) 与两个欧拉方程
    保证初始不变量；不同时要求乘积分解。
21. `TonelliShanks.tonelli_shanks_of_square`：平方见证、分解与非剩余方程下得到平方根。
22. `TonelliShanks.tonelli_shanks_of_euler`：两个显式欧拉型方程下得到平方根；
    \(q\ne0\) 传入初始化，乘积分解假设未实际使用。

### M4 / Q4：`PrimitiveRoot.lean`（4）

23. `PrimitiveRoot.passes_prime_factor_test_iff`：认证完整素因子集上的测试等价于原根。
24. `PrimitiveRoot.passes_prime_factor_test_iff_isPrimitiveRoot`：对所有素因子的测试等价于原根。
25. `PrimitiveRoot.not_isPrimitiveRoot_zero`：零不可能是阶为 \(p-1\) 的原根。
26. `PrimitiveRoot.exists_bounded_primitive_root`：显式区间内存在原根则有全局最小原根。

### M5 / Q5：`Subgroup.lean`（4）

27. `Subgroup.isOfFinOrder_residue`：每个非零剩余类有有限乘法阶。
28. `Subgroup.exact_order_of_pow_and_tests`：幂方程及全部素因子测试推出精确阶。
29. `Subgroup.order_eq_of_primitive_root`：原根的 `orderOf` 恰为 \(p-1\)。
30. `Subgroup.orderOf_primitive_root_power`：原根取幂 \((p-1)/d\) 的阶恰为 \(d\)。

### M6 / Q6：`NTT.lean`（4）

31. `NTT.exists_primitive_root`：每个素数域的单位群含阶为 \(p-1\) 的元素。
32. `NTT.primitive_root_power_order`：原根取幂 \((p-1)/n\) 的精确阶为 \(n\)。
33. `NTT.isPrimitiveRoot_power`：同一元素是 ZMod 中的本原 \(n\) 次单位根。
34. `NTT.exists_exact_order_root`：每个 \(n\mid p-1\) 都有精确阶 \(n\) 的单位根。

### M7 / Q9：`KthRoot.lean`（1）

35. `KthRoot.prime_residue_iff`：非零 \(a\) 有素数 \(\ell\mid p-1\) 次根当且仅当
    \(a^{(p-1)/\ell}=1\)。

### M8 / Q8：`Irreducible.lean`（3）

36. `GRH.Irreducible.frobenius_surjective`：有限域上 \(x\mapsto x^p\) 满射。
37. `GRH.Irreducible.adjoinRoot_liftHom_root`：根诱导同态把伴随根送到指定根。
38. `GRH.Irreducible.adjoinRoot_liftHom_preserves`：该同态保持加法与乘法。

### M9 / Q7：`PolyFactor.lean`（2）

39. `GRH.PolyFactor.derivative_pow_char`：特征 \(p\) 下 \(f^p\) 的形式导数为零。
40. `GRH.PolyFactor.adjoinRoot_liftHom_root_pow`：根诱导同态保持幂。

### M10 / Q10：`FieldIso.lean`（1）

41. `GRH.FieldIso.adjoinRoot_liftHom_root`：根诱导同态把伴随根送到给定根。

**[开放] 形式化总边界**：上述定理没有证明 GRH、解析数论界或各 Python 可执行函数的完整
返回规格。Tonelli–Shanks 的核心状态定理较完整，但一般高次根修正、完整多项式分解、
不可约判定、显式同构构造及递归 NTT 复杂度均只部分覆盖或未覆盖。

## 5. 可核对参考文献

以下“已定位/已核对”只指本文实际使用的结论与定理位置，不表示逐字复核全部证明。
“未核实”项保留定位入口，但不作为本报告定理依据。

### 5.1 已定位并用于结论

1. **[文献] Sorenson–Webster (2015), “Strong pseudoprimes to twelve prime bases”**。
   Theorem 1.1：\(\psi_{12}\)、\(\psi_{13}\) 的精确值。
   https://arxiv.org/abs/1509.00864 ；https://doi.org/10.1090/mcom/3134

2. **[文献] Lamzouri–Li–Soundararajan (2015), “Conditional bounds for the least quadratic non-residue and related problems”**。
   Theorem 1.1、Corollary 1.1：Dirichlet GRH 下，素数 \(q\ge5\) 有 \(n(q)<(\log q)^2\)。
   https://arxiv.org/html/1309.3595 ；
   https://doi.org/10.1090/S0025-5718-2015-02925-1 。
   2017 勘误：https://doi.org/10.1090/mcom/3261 ，不改变上述推论。

3. **[文献] Burgess (1957), “The distribution of quadratic residues and non-residues”**。
   Theorem 2：无条件最小二次非剩余 \(p^{1/(4\sqrt e)+\varepsilon}\) 界，常数非显式。
   https://www.cs.umd.edu/~gasarch/TOPICS/res/burgess.pdf#page=2

4. **[文献] Menezes, van Oorschot, Vanstone, Handbook of Applied Cryptography**。
   Algorithm 3.34 与 Fact 3.35：基本算法；Algorithm 3.36：\(p\equiv3\pmod4\)；
   Algorithm 3.37 与 Fact 3.38：\(p\equiv5\pmod8\) 捷径；
   Algorithm 3.39 与 Fact 3.40：Cipolla；§3.12 的 Note 3.5 说明历史归属。
   Chapter 4：素性测试背景。https://cacr.uwaterloo.ca/hac/about/chap3.pdf ；
   https://cacr.uwaterloo.ca/hac/about/chap4.pdf

5. **[文献] Shoup (1992), “Searching for primitive roots in finite fields”**。
   Theorem 3：ERH 下最小原根渐近界。
   https://www.shoup.net/papers/primroots.pdf ；
   https://doi.org/10.1090/S0025-5718-1992-1106981-9

6. **[文献] Adleman–Manders–Miller (1977), “On Taking Roots in Finite Fields”**。
   Theorem III：固定指数/底数与素数模数下，显式 ERH 支持确定性找到一个最小根或报告无根；
   非全部根枚举。Theorem IV 允许指数作为输入，但其界含指数值的线性因子。
   https://doi.org/10.1109/SFCS.1977.18 ；
   https://www.cs.cmu.edu/~glmiller/Publications/b2hd-AMM77.html ；
   https://www.cs.cmu.edu/~glmiller/Publications/AMM77.pdf

7. **[文献] Lenstra Jr. (1991), “Finding isomorphisms between finite fields”**。
   Theorem 1.2：无需 GRH 的确定性多项式时间同构算法。
   https://doi.org/10.1090/S0025-5718-1991-1052099-2 ；
   https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1991b/art.pdf#page=3

8. **[文献] Berlekamp (1967)**。因式分解算法，本文作为经典 SFF/EDF 背景。
   https://doi.org/10.1002/j.1538-7305.1967.tb03174.x

9. **[文献] Cantor–Zassenhaus (1981)**。随机多项式分解算法。
   https://doi.org/10.1090/S0025-5718-1981-0606517-5

10. **[文献] Rabin (1980)**。有限域多项式不可约判定。
    https://doi.org/10.1137/0209024

11. **[文献] Ben-Or (1981)**。有限域多项式不可约判定。
    https://doi.org/10.1109/SFCS.1981.37

### 5.2 可定位但原文条件或常数未完全核实

12. **[开放] Bach (1990), “Explicit bounds for primality testing and related problems”**。
    可定位 ERH 下的显式界；AMS PDF 返回 HTTP 403，精确定理号、对数底与常数未独立核对。
    https://doi.org/10.1090/S0025-5718-1990-1023756-8 ；
    https://www.ams.org/mcom/1990-55-191/S0025-5718-1990-1023756-8/S0025-5718-1990-1023756-8.pdf

13. **[开放] Wang**。最小原根相关文献可定位，但 OCR 丢失指数/下标，精确公式未核实。
    https://doi.org/10.1142/9789812701190_0010 ；
    https://zbmath.org/0147.29702 ；https://zbmath.org/0103.02801 ；
    https://zbmath.org/03264169

14. **[开放] Evdokimov (1994)**。一般条件下有条件确定性准多项式分解结果；
    本文未逐项核对原始假设、定理号和常数。https://doi.org/10.1007/3-540-58691-1_58

15. **[开放] Rónyai (1988, 1992)**。有限域分解相关工作；全部原始条件与定理号未核实。
    https://www.sciencedirect.com/science/article/abs/pii/0196677488900296 ；
    https://doi.org/10.1137/0405026

16. **[开放] Huang (1991)**。有限域算法工作；仅特殊条件下使用，不表述为一般结果。
    原始条件与定理号未核实。https://www.sciencedirect.com/science/article/pii/019667749190015Q

17. **[开放] Adleman–Lenstra (1986)**。不可约多项式构造的原初解析假设与显式常数未核实。
    https://doi.org/10.1145/12130.12166

18. **[开放] Shoup (1990)**。显式不可约多项式与筛法界；完整复现未完成。
    https://www.shoup.net/papers/detirred.pdf 。1994 年条目所用草稿标题未能核对，不作为引用。

19. **[开放] 有限域同构综述/Allombert–Narayanan**。同构综述可作定位入口，
    Allombert/Narayanan 完整书目、定理号和技术假设未核实。
    https://doliskani.net/jake/pdfs/ffisom.pdf ；
    https://experts.mcmaster.ca/scholarly-works/3996872

20. **[开放] Sinclair 七底数实现记录**。https://miller-rabin.appspot.com/ 仅作定位入口；
    原始证明和精确端点未核实，不作为已核对定理引用。

## 6. 最终结论

**[证明] 交付范围**：十题各有 proof 文档，其中已证结论与开放步骤按题列出；
不把全部算法纸面证明或全部基准完整性视为已完成。**[Lean] 已完成**：41 条声明通过构建和公理审计。
**[实验] 已运行**：374 项测试、10 个 smoke 基准及完整 e2e 在 `4f25033` 通过；
审阅后发现的 Q6 折回缺陷已于 2026-12-12 修复并补测试。
**[开放] 未完成**：GRH/ERH 本身、若干文献原始条件与常数、完整解析搜索界、
除核心引理外的完整算法形式化。M11  Advisor 终审结果记录于 `docs/advisor-log.md`。
