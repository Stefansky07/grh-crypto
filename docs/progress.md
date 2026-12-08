# 进度记录

## 当前状态

- 已完成：M0 统一 Python 包、计数工具、pytest、Lean 工程迁移、源码与公理扫描、e2e 脚本。
- 进行中：首次 Mathlib 全量构建（复用云端 CPU 缓存）。
- 下一步：M1 最小二次非剩余实现、文献核对、实验和 Lean 扫描引理。
- 遇到的问题：云端无 `sudo`、`pip`、`ensurepip`；已从 PyPI 官方 wheel 引导 `.venv` 内的 pip。Lean 原工程依赖需从固定 Mathlib revision 重建。

## 验收记录

每次模块提交记录 pytest 数量、Lean 定理数量、公理检查结果与推送提交号。
