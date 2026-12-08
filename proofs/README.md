# 定理与算法前提

这里记录预定实现所用的定理和保证。以下对数取自然对数。各结果沿用文献的条件式表述。

- **素性判定**　给定合数 $n$，在 Dirichlet GRH 下，Miller 测试具有 $O((\log n)^2)$ 的小底数见证界。使用 Bach 的显式界时，需按原文落实可检查的底数区间及小输入、偶数和非互素底数的处理。AKS 提供无条件的确定性多项式时间判定。 [Miller 1976](https://www.cs.cmu.edu/~glmiller/Publications/Papers/Mi76.pdf) · [Bach 1990](https://doi.org/10.1090/S0025-5718-1990-1023756-8) · [Agrawal、Kayal、Saxena 2004](https://annals.math.princeton.edu/2004/160-2/p12)
- **二次非剩余**　给定素数 $p\ge 5$，Lamzouri、Li、Soundararajan 的推论 1.1 在 Dirichlet GRH 下给出最小二次非剩余严格小于 $(\log p)^2$ 的显式界。$p=3$ 的最小二次非剩余为 2。输出可用勒让德符号验证，最小性可逐一检查更小的候选。 [Lamzouri、Li、Soundararajan，推论 1.1](https://arxiv.org/abs/1309.3595)
- **模平方根**　对奇素数 $p$ 和非零二次剩余 $a$，给定二次非剩余后，Tonelli–Shanks 的求根步骤是无条件的。Dirichlet GRH 用于限制寻找非剩余的候选范围。零、非剩余和 $p\equiv 3\pmod 4$ 的快捷路径单独处理。 [Handbook of Applied Cryptography，第 3.5.1 节](https://cacr.uwaterloo.ca/hac/about/chap3.pdf#page=15)
- **素域原根**　Shoup 定理 3 用 Dirichlet 特征和给出最小原根的条件上界。若提供 $p-1$ 的全部不同素因子，对每个素因子 $\ell$ 检查 $g^{(p-1)/\ell}\ne 1\pmod p$，即可验证非零候选 $g$ 的阶为 $p-1$。分解成本应单独列出。扩域版本需重新核对其假设。 [Shoup，定理 3、第 4 与第 6 节](https://www.shoup.net/papers/primroots.pdf) · [Handbook of Applied Cryptography，第 4.6 节](https://cacr.uwaterloo.ca/hac/about/chap4.pdf)
- **子群生成元**　设 $d\mid(p-1)$。给定素域原根 $g$，$g^{(p-1)/d}$ 的阶恰为 $d$。验证候选 $h$ 的精确阶时，检查 $h^d=1$，并对 $d$ 的每个不同素因子 $\ell$ 检查 $h^{d/\ell}\ne 1$。这些群论结论无条件成立。
- **等差数列素数搜索**　对模数 $m>3$ 及 $\gcd(a,m)=1$ 的剩余类，推论 1.2 在 Dirichlet GRH 下给出该类最小素数的 $O((m\log m)^2)$ 上界。上界以模数的数值表示。逐项搜索的成本应按模数位长另算，指定位长的区间搜索也需要自己的存在性和复杂度分析。 [Lamzouri、Li、Soundararajan，推论 1.2](https://arxiv.org/abs/1309.3595)
- **NTT 参数**　素数 $p$ 满足 $N\mid(p-1)$ 时，$\mathbb{F}_p$ 存在 $N$ 阶单位根，可做长度 $N$ 的循环变换。用单个本原 $2N$ 次单位根构造负循环变换时，选用 $2N\mid(p-1)$ 的素数。给定合格模数与单位根后的变换无条件成立。 [Pollard，The Fast Fourier Transform in a Finite Field](https://luca-giuzzi.unibs.it/corsi/Support/papers-cryptography/2004932.pdf)
