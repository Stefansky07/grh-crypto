# Q08 不可约多项式构造：文献、推导与实验

## 问题与边界

给定素数 \(p\) 与 \(n\ge1\)，构造 \(\mathbb F_p[x]\) 中首一、次数 \(n\) 的不可约多项式。本文实现精确的 Rabin/Ben-Or 判定与字典序穷举、随机采样两条构造路线。**随机搜索只是以大概率快速的启发式；未证明最坏情况多项式时间，也不是 GRH 下的确定性算法。** 解析数论与 GRH 不作为 Lean 或 Python 正确性的前提。

## 判定与构造

### Rabin 判定 \([证明]\)

设首一 \(f\) 的次数为 \(n>0\)。则 \(f\) 不可约当且仅当：

1. \(x^{p^n}\equiv x\pmod f\)；
2. 对每个整除 \(n\) 的素数 \(r\)，\(\gcd(x^{p^{n/r}}-x,f)=1\)。

`rabin_irreducible` 顺序计算 Frobenius 幂并在 \(i=n/r\) 处检查 gcd。`ben_or_irreducible` 使用等价的 Ben–Or 判据：对 \(1\le i\le\lfloor n/2\rfloor\)，\(\gcd(x^{p^i}-x,f)=1\)。测试在 \(p=2,3,5,7\)、\(1\le n\le5\) 的全部首一多项式上与 SymPy `gf_irreducible_p` 穷举交叉核对。

`construct_irreducible` 按“常数项、一次项、……、\(n-1\) 次项”字典序遍历全部 \(p^n\) 个首一候选，返回首个 Rabin 不可约者，因此输出确定且最小。`random_irreducible` 以种子控制采样并强制常数项非零；最多 10000 次后显式失败，不把 Las Vegas 成功概率误写为确定性保证。

### 不可约性的纸面理由 \([证明]\)

若 \(f\mid x^{p^n}-x\)，则 \(f\) 的所有根都在 \(\mathbb F_{p^n}\) 中且无重根，所以 \(f\) 是若干不同 \(d\mid n\) 次不可约因子的乘积。若 \(f\) 真因子含次数 \(d\mid n\) 的不可约因子，取 \(n=dr\)，则该因子整除 \(x^{p^{n/r}}-x\)，与条件 2 矛盾。反之，不可约 \(n\) 次多项式的根属于 \(\mathbb F_{p^n}\)，且其次数小于 \(n\) 的真因子不可能整除上述 gcd（否则其根的 Frobenius 周期严格小于 \(n\)）。因此判定充要。Ben–Or 形式利用同一周期论证，只需检查 \(i\le n/2\)，真因子的最小次数不超过 \(n/2\)。

## 文献定位

- **Rabin (1980), “Probabilistic algorithms in finite fields”**, SIAM J. Comput. 9(2):273–280. DOI: <https://doi.org/10.1137/0209024>. Rabin 不可约判定；此处未从原文复制定理编号，故不指定。
- **Ben-Or (1981), “Probabilistic linear algebra”**, FOCS, pp. 394–398. DOI: <https://doi.org/10.1109/SFCS.1981.35>. Ben–Or 多项式不可约判定。
- **Adleman–Lenstra (1986), “Finding irreducible polynomials over finite fields”**, STOC, pp. 350–355. DOI: <https://doi.org/10.1145/12145.12165>. 在适当 GRH/广义黎曼猜想假设下讨论确定性构造；[开放] 本项目未核实其原初解析假设的每一个技术条件与显式常数，**不据此宣称本实现满足该条件性多项式时间界**。
- **Shoup (1990), “New algorithms for finding irreducible polynomials over finite fields”**, Math. Comp. 54(189):435–447. DOI: <https://doi.org/10.1090/S0025-5718-1990-1022321-3>；Shoup (1994), “A deterministic equivalent of linear search”**, STOC. DOI: <https://doi.org/10.1145/195058.195140>. 确定性构造的经典路线；[开放] 本实现未复现其 sieve 优化。
- **SymPy `gf_irreducible_p` 文档**：<https://docs.sympy.org/latest/modules/polys/galoistools.html>（交叉验证工具，不是被测算法）。

## 实验

命令（共享虚拟环境，种子 2026）：

```sh
PYTHONPATH=/workspace/grh-crypto-b /workspace/grh-crypto/.venv/bin/python \
  benchmarks/scripts/bench_irreducible.py --out benchmarks/results/irreducible
```

`summary.csv` 包含素数 \(p\)、次数 \(n\)、候选数、模多项式幂调用次数与墙钟时间；`meta.json` 记录种子、提交号、CPU、Python 版本与命令。13 组参数从 \(p=2,n=1\) 到 \(p=31,n=3\)，并覆盖 \(n=8\)、常数项非零等边界。随机与字典序使用同一精确判定器；候选数差异是实验观察，不是复杂度改进定理。穷举交叉测试在 \(p=7,n=5\) 时约需两分钟，属于测试成本而非基准成本。

## Lean 与最终回答

`lean/GrhCrypto/Irreducible.lean` 已验证 3 个无条件引理：

- `GRH.Irreducible.frobenius_surjective`：有限域上 Frobenius 满射；
- `GRH.Irreducible.adjoinRoot_liftHom_root`：根诱导同态把根送到指定根；
- `GRH.Irreducible.adjoinRoot_liftHom_preserves`：该同态保加法与乘法。

**[文献]** GRH 相关文献提供确定性构造路线；**[证明]** Rabin/Ben–Or 判定的代数理由；**[实验]** 字典序与随机搜索开销对比；**[开放]** 未形式化完整 Rabin 判定及未核实 Adleman–Lenstra 原初假设细节。对本问题的直接回答：不可约判定与构造可以做到完全精确，但本项目的最坏情况界来自穷举，而非 GRH 改进。
