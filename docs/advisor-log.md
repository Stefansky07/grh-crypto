# Advisor 审阅记录

所有咨询均由主执行者发起，Advisor 只读，不修改仓库。

## 2026-12-08T16:31:16Z · M2 Tonelli-Shanks Lean 卡点

- **触发条件**：同一 Lean 目标经历三次以上失败（重复声明、`Fact` 实例缺失、`orderOf` 重写形状与幂等式方向、单位元素构造）。
- **咨询问题**：审阅 `tonelli_shanks_correct`、`tonelli_initial_invariants`、
  `tonelli_shanks_of_square`、`tonelli_shanks_of_euler` 的陈述是否忠实、强归纳与
  `orderOf` 不变量路线是否有漏洞；构建与公理审计通过后是否还需继续改证明。
- **Advisor 结论**：所示陈述未见遗漏假设，平方输入与二次非剩余的欧拉证书足够建立
  初始化不变量；强归纳以严格更小的 `i` 推进，终止性与根存在性均成立。19 个声明的
  公理依赖仅为允许的三项，无需为历史卡点继续改写。审阅范围限于粘贴的定理材料
  与主执行者报告的云端构建、公理审计结果；Advisor 未直接检查云端完整文件，
  且两个外层定理未贴出完整签名，因此相应判断仅限所示陈述。Advisor 另提醒：结论
  `∃ r, r^2 = a` 证明根存在与算法给出该根，若要声称某个具体可执行函数满足
  规格，还需把结论指向该函数；此提醒不构成本次 Lean 定理的缺陷。
- **处理**：记录后进入 M2 基准与文档阶段；不再重写已通过的证明。文档明确 Lean
  结论覆盖根存在性与算法状态更新，不把它表述为某一 Python 函数的可执行返回规格。
- **执行记录**：Paseo agent `bf1622c9-4fc1-4545-9bc3-699ac34c599a`，Codex
  `gpt-6.2-astra`，thinking `high`，mode `auto`，只读。Advisor 附带链接：
  <https://www.rfc-editor.org/rfc/rfc9380.html#appendix-I.4>；本模块正文引用仍以
  已直接核对的文献为准。
