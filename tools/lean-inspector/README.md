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

`lean-report-prepare` 先准备选中模块的编译产物和读取器。普通宿主的 `lean-report-scoped` 调用固定发行的 `trureturing-lean-report produce`。去掉整包 pin 的宿主由独立工作区运行这两个入口。上面的 Make 命令和目标模块适用于这两种配置。[主仓 Make 入口](https://github.com/the-omega-institute/trureturing/blob/f625a55ee678d8aca3a2faf857b59494ae75132f/Makefile#L260)

显式设置 `STRATALINT_REPORT_FACT_SELECTION` 时，主仓调用历史 `tools/scripts/report/lean-report-scoped.sh`。它启动的 Python 读取器默认使用 `direct`，从已编译工作区读取模块导出、报告输入和 Lake trace。`STRATALINT_SCOPED_REPORT_DRIVER=lake` 切换到 Lake。缺少或失效的已编译输入会提示重新执行 `lean-report-prepare`。这个开关属于该脚本入口。[整包入口及读取器](https://github.com/the-omega-institute/trureturing-tools/blob/942798795e9ea8f24cbeef6d08e037976981ce09/tools/lean-inspector/scoped.py)

[主仓缓存与检查契约](https://github.com/the-omega-institute/trureturing/blob/f625a55ee678d8aca3a2faf857b59494ae75132f/docs/develop/spec/golden-ledger-repo-spec.md#a22-ci-cache-flow)
