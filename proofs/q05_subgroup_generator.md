# Q5：精确阶子群生成元

## 结论

- **[证明]** 对素数 \(p\) 与 \(d\mid p-1\)，非零 \(x\) 的阶恰为 \(d\)，当且仅当
  \(x^d=1\) 且对每个素数 \(\ell\mid d\) 都有 \(x^{d/\ell}\ne1\pmod p\)。
- **[证明]** 若 \(g\) 是原根，则 \(h=g^{(p-1)/d}\) 的阶恰为 \(d\)。
  无条件地，精确阶 \(d\) 的元素有 \(\varphi(d)>0\) 个，扫描 \(1,\ldots,p-1\)
  必然终止。实现另外检查输入原根，不静默信任前提。
- **[Lean]** 形式化精确阶判定的充分方向，以及原根取幂的精确阶定理。
  逆方向和独立原根存在性接口本轮缩小为 **[开放]**，没有 proof hole。
- **[开放]** 一般 \(d\) 的最小正精确阶候选的 GRH 上界，尚无已核对的文献结论。
  代码只接受调用者显式提供的外部界证书，不把 GRH 藏进实现。

## 判定与构造

令 \(m=\operatorname{ord}_p(x)\)。由 \(x^d=1\) 得 \(m\mid d\)。若 \(m<d\)，取素数
\(\ell\mid d/m\)，则 \(m\mid d/\ell\)，从而 \(x^{d/\ell}=1\)，与相应测试矛盾。
因此 \(m=d\)。反向由 \(x^d=1\) 及 \(d/\ell<d\) 立即成立。

原根情形使用群论恒等式
\[
\operatorname{ord}(g^k)=\frac{\operatorname{ord}(g)}{\gcd(\operatorname{ord}(g),k)}.
\]
代入 \(k=(p-1)/d\) 即得 \(\operatorname{ord}(h)=d\)。Mathlib 的
`orderOf_pow_orderOf_div` 直接给出这一步；`IsPrimitiveRoot.eq_orderOf` 桥接
原根结构与 `orderOf`。

## [文献] 与 GRH 边界

Victor Shoup, *Searching for Primitive Roots in Finite Fields*, Mathematics of
Computation 58 (1992), 369–380，Theorem 3：在 ERH 下，令 \(r=\omega(p-1)\)，则
最小原根 \(g(p)=O(r^4(\log r+1)^4(\log p)^2)\)。原文作者 PDF：
https://www.shoup.net/papers/primroots.pdf ；DOI：
https://doi.org/10.1090/S0025-5718-1992-1106981-9 。这是渐近界，未核对数值常数，
且直接对应 \(d=p-1\)，不能直接推广为任意 \(d\) 的候选界。

Eric Bach, *Explicit bounds for primality testing and related applications*,
Mathematics of Computation 55 (1990), 355–380，
https://doi.org/10.1090/S0025-5718-1990-1023756-8 。可靠二手转述给出 ERH 下真子群
遗漏元素界，但原刊 PDF、精确定理号和常数本轮未核对，故不引用为证明依据。

## 实现与成本口径

`generator/` 区分直接扫描与原根构造：

- `per_factor` 完整通过时调用一次 \(x^d\)，再对每个不同素因子调用一次 \(x^{d/\ell}\)。
- `shared_power` 令 \(R=\prod_{\ell\mid d}\ell\)，先算 \(u=x^{d/R}\)，核对 \(u^R=x^d\)，
  再测试 \(u^{R/\ell}\)。完整通过需 \(r+2\) 次调用；早退可能更少。
- 候选数、模幂调用数、标量指数数、平方与乘法次数分别记录。
- 零残差不做模幂；阶一仅接受残差一。
- `generator_from_primitive_root` 的返回成本包含原根认证与最终取幂，不包含调用者
  此前的原根搜索；`subgroup_generator_from_primitive_root` 的总计数包含该搜索。
- 搜索预算耗尽抛出异常，不证明不存在。外部证书回调只负责认证界，不证明其数学内容。

## 实验口径

基准固定 seed 2026，包含固定输入及 16/32/64 位随机素数，比较直接扫描与原根构造。
计时只覆盖算法调用，SymPy 仅用于离线准备固定输入。重复计时取中位数；原始 CSV 与环境
元数据保存在 `benchmarks/results/subgroup_generator/`。测试另对所有 \(p<160\) 的素域、
所有 \(d\mid p-1\) 与全部残差穷举，并和 SymPy 的 `n_order` 对照。

## 审计边界

Lean 文件为 `lean/GrhCrypto/Subgroup.lean`。未形式化解析数论、GRH、Python 可执行函数
的全部返回行为或一般搜索终止成本。原根构造的数学内容无条件成立，但程序正确性仍依赖
完整素因子证书与显式原根认证。未声称任何文献改进。
