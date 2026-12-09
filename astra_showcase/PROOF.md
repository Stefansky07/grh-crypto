# 素数域上的高次根：从一个局部非剩余到全部解

设 $p$ 为素数，给定 $p-1$ 的完整素因子分解。本文构造 $x^k=a$ 的一个解，判定无解，并给出所有解的无重复枚举。每个活动素数 $q$ 只需一个 $q$ 次非剩余。离散对数的预计算表至多有 $\lceil\sqrt q\rceil$ 项，与 $v_q(p-1)$ 无关。根的正确性无条件，Dirichlet GRH 只用于估计找到非剩余需要检查多少个整数。

**选题依据。** 在基线 `559d160` 的十个问题中，Q9 的缺口贯穿了其主要构造。`_solve` 搜得局部非剩余后，将整群原根传给 `_prime_power_root`；后者在阶 $q^{v_q(p-1)-1}$ 的群中一次求对数。原证明 §3.2 留下了相应的更新方程，Lean 定理 `prime_residue_iff` 只刻画素指数幂映射的像。以下给出可直接对应实现的解法。

## 定义与有根判据

记 $G=\mathbb F_p^\times$，$n=p-1$，$k\ge1$，$d=\gcd(k,n)$，$m=n/d$。对 $q\mid d$ 写 $v=v_q(n)$，$e=v_q(d)$，$Q=q^e$，$f=n/q^v$，$h=v-e$。称 $c\in G$ 为 **$q$ 次非剩余**，若 $c\notin G^q=\{u^q:u\in G\}$。

**引理 1（像与核）。** 对 $a\in G$，方程有解当且仅当 $a^m=1$。有解时恰有 $d$ 个解。

**证明。** 取循环群 $G$ 的一个生成元 $\gamma$，写 $a=\gamma^i$。求根等价于解 $kj\equiv i\bmod n$，必要条件为 $d\mid i$。若 $d\mid i$，约去 $d$ 后 $k/d$ 在模 $m$ 意义下可逆，$j$ 在模 $m$ 下有唯一解，在模 $n$ 下恰有 $d$ 个提升。同理 $a^m=1\iff n\mid im\iff d\mid i$。$\gamma$ 只用于证明。对 $a=0$ 唯一的根为零。对 $n\mid k$，每个非零元的 $k$ 次幂都是 $1$。这些情况也覆盖 $p=2$。∎

**引理 2（局部生成元）。** $c$ 为 $q$ 次非剩余等价于 $c^{n/q}\ne1$。此时 $g=c^f$ 的阶恰为 $q^v$，$b=g^Q$ 的阶恰为 $q^h$。如果 $a^{n/Q}=1$，存在唯一的 $0\le t<q^h$ 满足
$$a^f=b^t=g^{Qt}.$$

**证明。** 第一个等价由引理 1 取 $k=q$ 得到。由 $g^{q^v}=1$ 且 $g^{q^{v-1}}=c^{n/q}\ne1$，$g$ 的阶整除 $q^v$ 却不整除 $q^{v-1}$，故等于 $q^v$。于是 $b^j=1\iff q^v\mid q^ej\iff q^h\mid j$。又 $(a^f)^{q^h}=1$，循环群中该方程恰有 $q^h$ 个解，$\langle b\rangle$ 已给出全部解。规范指数 $t$ 因此存在且唯一。$h=0$ 时 $a^f=1$ 且 $t=0$。∎

## 局部对数与 AMM 修正

**引理 3（逐位求 $t$）。** 设 $b$ 的阶为 $q^h$ 且 $y=b^t$，其中 $0\le t<q^h$。第 $i$ 轮开始时，已恢复的低位构成 $A_i$。保持
$$
 B_i=b^{q^i},\qquad y_i=y/b^{A_i}=B_i^{s_i},\qquad
 t=A_i+q^i s_i,\quad 0\le A_i<q^i,\quad 0\le s_i<q^{h-i}.
$$
至多 $h$ 轮可恢复 $t$，所需数字对数的阶都是 $q$。

**证明。** 初值为 $i=0,A_0=0,B_0=b,y_0=y$。当 $i<h$，令 $u=b^{q^{h-1}}$，其阶恰为 $q$。将 $y_i$ 提升至 $q^{h-i-1}$ 次幂得到 $u^{s_i}$。在 $[0,q)$ 中求得的唯一数字 $j$ 满足 $j=s_i\bmod q$。取
$$A_{i+1}=A_i+jq^i,\qquad B_{i+1}=B_i^q,\qquad y_{i+1}=y_i/B_i^j.$$
写 $s_i=j+q s_{i+1}$ 即得下一轮的三个等式和两个范围。$i=h$ 时 $s_h=0$。提前遇到 $y_i=1$ 时，$B_i$ 的阶为 $q^{h-i}$，也迫使 $s_i=0$，余下的位全为零。∎

具体求数字时，令 $W=\lceil\sqrt q\rceil$。预存 $u^j\mapsto j$，$0\le j<W$。对目标 $z=u^s$，$0\le s<q$，依次查找 $z(u^{-W})^i$。写 $s=i_0 W+j_0$，则第 $i_0$ 轮必命中。任何更早的轮次若命中，其指数 $iW+j<i_0W\le s$，不可能与 $s$ 模 $q$ 同余。因此首次命中给出规范数字，即使最后一块越过 $q-1$ 也成立。各轮共享同一张表。

**定理 4（素数幂提根）。** 假设 $a^{n/Q}=1$，以引理 2、3 算出 $t$。取 $0\le w<q$ 使 $fw\equiv-1\bmod q$，置 $x=(1+fw)/q$。从 $r=a$ 开始，令剩余层数 $j$ 从 $e$ 降至 $1$，每层取
$$T=q^{j-1}t,\qquad r' = r^x/g^{wT}.$$
最后的 $r$ 满足 $r^Q=a$。

**证明。** 因 $\gcd(f,q)=1$，$w$ 存在，且 $qx=1+fw$ 是整数等式。剩余 $j$ 层时同时保持
$$r^{q^{e-j}}=a,\qquad r^f=g^{q^jt}.$$
初值由引理 2 给出。现在 $r^f=g^{qT}$。于是
$$
 (r')^q=\frac{r^{1+fw}}{g^{wTq}}=r,\qquad
 (r')^f=\frac{g^{qTx}}{g^{wTf}}=g^{(qx-fw)T}=g^T.
$$
第一式给出 $(r')^{q^{e-j+1}}=a$，第二式给出下一层的投影。终点 $j=0$ 时第一式即所求。实现将 $T$ 依次整除 $q$，每个仍需使用的商都恰为下一层所需的整数。∎

**例。** 在 $\mathbb F_{41}$ 中求 25 的四次根。$2^{20}=1$，$3^{20}=-1$，故可取 $c=3$，其阶为 $8$。此时 $(v,e,f)=(3,2,5)$，$g=38$，$a^5=g^4=40$，故 $t=1$。用 $(w,x)=(1,3)$，依次取 $T=2,1$，得到 $25\mapsto5\mapsto13$。直接验算 $13^2=5$，$5^2=25$。在此例中两个修正因子都参与了运算。

## 复合指数与全部根

**定理 5（全算法）。** 对非零输入，先检验 $a^m=1$。通过后，按任意次序对 $d$ 的每个素数幂因子 $Q=q^e$ 应用定理 4。设最终结果为 $r$。当 $m>1$ 时，取 $s=(k/d)^{-1}\bmod m$，则 $x_0=r^s$ 是 $k$ 次根。对每个局部非剩余置 $\eta_q=c_q^{n/Q}$，再令 $\eta=\prod_{q\mid d}\eta_q$。全部根恰为
$$\{x_0\eta^j:0\le j<d\}.$$

**证明。** 有根判据由引理 1 给出。设已处理的素数幂乘积为 $L$，当前元素为 $r_L$。归纳不变量是 $r_L^L=a$，初值 $L=1,r_1=a$。对下一个因子 $Q$，写 $d=LQR$。局部提根需要的欧拉条件自动成立，因为
$$r_L^{n/Q}=(r_L^L)^{mR}=(a^m)^R=1.$$
所以定理 4 给出某个 $r_{LQ}$ 满足 $r_{LQ}^Q=r_L$，从而 $r_{LQ}^{LQ}=a$。这解释了前一步为何可以选任意合法根。归纳至 $L=d$ 得 $r^d=a$。因 $\gcd(k/d,m)=1$，有 $s(k/d)=1+lm$，故
$$(r^s)^k=(r^d)^{s(k/d)}=a(a^m)^l=a.$$
实现先对非零输入将 $k$ 约化模 $n$，$d$ 保持不变，$k/d$ 的改变量是 $m$ 的倍数。$m=1$ 的情况已在引理 1 单独处理。若 $d=1$，因子列表为空，可直接用逆指数求根。

由引理 2，$\eta_q=(c_q^f)^{q^{v-e}}$ 的阶为 $Q$。各 $Q$ 互素，$\eta^d=1$。若 $\eta^j=1$，将等式提升至 $d/Q$ 次幂，其他分量全部消去，得到 $Q\mid j(d/Q)$，故 $Q\mid j$。对所有 $Q$ 合并得 $d\mid j$，即 $\eta$ 的阶恰为 $d$。这样产生的 $d$ 个元素互异，且各自的 $k$ 次幂都是 $a$。由引理 1 已穷尽全部解。模 41 的例子中，$\eta=3^{10}=9$，得到排序后的根 $6,13,28,35$。∎

## 运算成本与解析假设

令 $\lambda=\lceil\log_2 p\rceil$。以下以域乘法计，二进制求幂的指数具有 $O(\lambda)$ 位。一次域求逆也可用 $O(\lambda)$ 次乘法实现。完整分解、素性认证和输入 $k$ 约化模 $n$ 的整数成本单列。记 $B_q$ 为顺序搜索实际检查的候选数。

- 每个候选用一次 $c^{n/q}$ 检验。给定见证后，引理 3 至多用 $h$ 轮，每轮 $O(\lambda)$ 次乘法用于幂和修正，至多 $\lceil q/W\rceil$ 次乘法用于巨步。预计算花费 $O(W+\lambda)$。$y=1$ 时立即返回零，包含 $h=0$ 的全部情形。
- 定理 4 有恰好 $e$ 次更新，每次两个模幂和一次显式乘法。因此取一根的域乘法上界为
$$O\!\left(\lambda+\sum_{q\mid d}\left[(B_q+v+1)\lambda+\mathbf1_{h>0}(h+1)\lceil\sqrt q\rceil\right]\right),$$
  其中求和项中的 $v,h$ 取相应素数的值。临时对数表只需 $O(\max_{q:\,h>0}\lceil\sqrt q\rceil)$ 个域元素，空表按零计。此界计算群运算数量，Python 字典的期望常数次查找另计。列举全部根还需每个活动素数一次核分量求幂及乘法，$d-1$ 次逐根乘法，$O(d\log d)$ 次整数比较用于排序，输出空间为 $O(d)$。
- 无条件全扫描至 $p-1$ 一定成功，因为 $G^q$ 的指数为 $q>1$。在理想的独立均匀取样下，每次失败的概率为 $1/q$，连续 $b$ 次失败的概率为 $q^{-b}$。有预算的两种接口都将搜索耗尽报告为异常。固定种子的随机实现供复现。
- 在 Dirichlet GRH 下，对素数 $p\ge3000$，Lamzouri、Li 与 Soundararajan 的定理 1.1(2) 应用于真子群 $H=G^q$。模数 $p$ 无小于 $(\log p)^2$ 的素因子，因为 $(\log p)^2<p$。故有一个素数 $\ell\le(\log p)^2$ 落在 $H$ 外。扫描全部整数也有 $B_q\le\lfloor(\log p)^2\rfloor$，这里是自然对数。小模数由有限扫描处理。此界控制见证搜索；可变的大素因子仍会带来数字对数的 $\sqrt q$ 成本。[原文 §1.1，定理 1.1](https://arxiv.org/pdf/1309.3595)

Adleman、Manders 与 Miller 的定理 III 在其 ERH 假设下处理固定指数并求最小根，定理 IV 允许指数作为输入，时间上界含指数值的线性因子。本文的取一根接口允许任意根，并额外以 $p-1$ 的分解为输入。逐位恢复素数幂子群中的对数使用 Pohlig–Hellman 的方法。本文给出的改进以仓库基线为比较对象。[AMM，FOCS 1977，页 175–178](https://www.cs.cmu.edu/`glmiller/Publications/AMM77.pdf)；[Pohlig–Hellman，IEEE Transactions on Information Theory 24，页 106–110](https://ee.stanford.edu/`hellman/publications/28.pdf)

## 形式化与可复核的对照

`lean/GrhCrypto/AMM.lean` 在 $(\mathbb Z/p\mathbb Z)^\times$ 上证明 `primePowerRoot_correct`。其输入是素数条件、精确的阶分解、非剩余检验、欧拉检验以及整数恒等式 $qx=1+fw$。局部对数、迭代状态和目标根都由定义算出。`digitLog_correct` 对任何满足规范数字规格的译码器成立；Lean 的可执行参考译码器在 $[0,q)$ 中取匹配数字，Python 以婴步巨步表实现该规格。`bsgs_digit_spec` 证明首个命中区块和其中的唯一位值，包括末块越过阶数的情形。`extractFactors_correct` 和 `exponentLift_correct` 分别证明定理 5 中的因子合成与逆指数提升。核枚举的完备性见定理 5 的纸面证明，Python 通过独立的全纤维穷举检验。

用顺序策略对 `kth_root(81, 4, 998244353, {2: 23, 7: 1, 17: 1})` 各运行一次。两版都返回 3。基线的 `Counter` 记录 6 个候选、19 次模幂和 2,051 次显式域乘法；本版分别为 3、17 和 5。这些乘法计数排除模幂内部开销。输入 $p=57\cdot2^{96}+1$ 的回归测试进一步构造了 94 个均为 1 的二进制对数位；旧表需 $\lfloor\sqrt{2^{95}}\rfloor+1$ 项，新表只需两项。

云端从工作树根目录运行以下命令。Lean 4.19.0 和 Mathlib 提交 c44e0c8 与基线一致。基线忽略了 Lake 配置文件，独立工作树使用同一份 lakefile、manifest 和 toolchain。

```sh
export PYTHONPATH="$PWD"
export PATH=/workspace/scratch/lean-4.19.0.yfSbeOAD/lean-4.19.0-linux/bin:"$PATH"
PY=/workspace/grh-crypto/.venv/bin/python
"$PY" -m pytest -q tests/test_amm.py tests/test_kth_root.py
(cd lean && lake build)
"$PY" scripts/check_lean_axioms.py
```
