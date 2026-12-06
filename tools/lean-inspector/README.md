# Lean Inspector

按目标准备编译工件并提取报告。目标可以包含登记的 D5 与 Reg 模块。

```sh
make lean-report-prepare LEAN_TARGETS="D5.S0.Diagonal.PigeonholeFiber"
make lean-report-scoped LEAN_TARGETS="D5.S0.Diagonal.PigeonholeFiber"
```

定向报告包含选中目标、所需 utility 输入及 import 闭包的声明、公理和材料。报告 JSON 与摘要、输入证明、来源记录及材料 ZIP 一起发布。PR 和 push 的检查按变更选择目标并读取本次定向报告。

Lake 将每个模块的原生报告及 trace 保存在 `.lake/build/lean-inspector/modules`。模块报告绑定报告格式、编译闭包和 utility 输入。生产时校验模块报告，复用时由 Lake trace 判断是否需要重提取。定向聚合保留实际生产来源和模块材料。

独立缓存生产使用 `make lean-cache-prepare FULL_BUILD=1`，准备编译工件、审计程序和登记模块的原生报告。显式设置 `REGENERATE_REPORT_ARTIFACTS=1` 可重提取模块报告，保留已有编译工件。Actions 和 Release 快照运输编译工件与模块报告，恢复后由 Lake 核对当前输入。

## 主仓调用方式

在主仓运行上面的两条 Make 命令。`lean-report-prepare` 准备所选模块的编译产物与读取器。`lean-report-scoped` 默认调用固定发行的 `trureturing-lean-report produce`。设置 `STRATALINT_REPORT_FACT_SELECTION` 并传入非空值时，主仓选择受保护的 Inspector。[主仓 Make 入口](https://github.com/the-omega-institute/trureturing/blob/f518c7256f1ae5dc80d5de7bef9fc0db9cc59ed3/Makefile#L305)

调试受保护报告时，可同时设置 `STRATALINT_SCOPED_REPORT_DRIVER=direct` 或 `lake`。在带整包的检出中，这一组合进入 `tools/scripts/report/lean-report-scoped.sh`。`direct` 读取已编译的模块、报告输入和 Lake trace，`lake` 调用 Lake。输入过期时按诊断重跑 `make lean-report-prepare`。[历史脚本](https://github.com/the-omega-institute/trureturing-tools/blob/474c7ba542553cc012cc8f4e3f412f38f967d45d/tools/scripts/report/lean-report-scoped.sh)

移除整包后，主仓从固定工作区运行准备和报告入口。报告工作区在 `STRATALINT_SCOPED_REPORT_DRIVER` 未设置时调用已安装的 Inspector。显式设置时，它启动随工作区发行的 Python 读取器，支持 `direct` 和 `lake`。空值或其他值会报错。[工作区的命令选择](https://github.com/the-omega-institute/trureturing-harness-lean/blob/0eb8254a847258005b14dc7e157df60bfc94ecbc/tools/compiled-judge-runtime/src/runtime.rs#L440) · [主仓缓存与检查契约](https://github.com/the-omega-institute/trureturing/blob/f518c7256f1ae5dc80d5de7bef9fc0db9cc59ed3/docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)
