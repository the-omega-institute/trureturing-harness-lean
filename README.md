# Chrono Harness 仓库起点

点击 GitHub 的 **Use this template → Create a new repository**，创建并克隆你的仓库。安装 mise 后，在仓库根目录执行以下命令。

```sh
mise trust
mise run harness-setup
```

模板默认在每次安装时为所选组织工具查找最新公开测试版，并校验当前平台的 SHA-256。所有分支和直接检出的提交使用同一默认通道。可用 Copier 为各工具分别保存正式版、测试版或精确标签，也可在单次安装时覆盖这些选择。[混合选版与单次覆盖示例](.chrono-harness/USAGE.md#保存各工具的版本选择) · [默认工具发行进度](https://github.com/chrono-harness/chrono-harness-main/issues/15)

首次安装会从 origin 识别 GitHub 仓库与默认分支。运行 `mise current` 查看实际采用的版本。AI 打开根目录的 AGENTS.md 或 CLAUDE.md 即可阅读默认工作规则。

GitHub Actions 依赖默认每日检查。频率、更新范围和自动合并可按仓库调整。[设置或停用 Dependabot](.chrono-harness/USAGE.md#依赖更新)

默认安装全部组件。工具选装、增补本仓指令和 Issue 路线图见[使用说明](.chrono-harness/USAGE.md)。已有项目使用 [Copier 配方](https://github.com/chrono-harness/chrono-harness-copier)。组件清单和开发入口见 [Chrono Harness](https://github.com/chrono-harness/chrono-harness-main)。

模板维护者在功能 PR 中更新相应条款。可按稳定 ID 查阅依赖及已登记的版本记录。[产品规范](spec/catalog.json) · [版本与发布规范](https://github.com/chrono-harness/chrono-harness-main/blob/dev/spec/versions.md)

Lean 宿主用配套的 Rust 运行时和驱动构建四个 Lake 目标，依次执行编译判官和容量检查。[命令与发布说明](tools/compiled-judge/README.md)

## Re-pin selected research ledger owners

Use `trureturing-lean-deposit ledger-align --refresh-annotations --candidate-lean-report REPORT --selector MODULE.lean` to remeasure a registered module. Repeat `--selector` for a batch. The report must preserve each statement ID and declaration inventory. A failed selection leaves the batch unchanged.

Run from the consumer repository root. Keep all three executables from the archive together. Both `deposit` and `deposit-uncovered` require the adjacent FILEMAP checker and scoped report verifier, with or without `--packaged`. If either executable is missing, disabled or a symbolic link, the command exits 2 before running Git or Make. These builds no longer run a host StrataLint project or install historical Tools. Existing releases are unchanged.

Before editing an existing module, run `trureturing-frozen-refresh membership MODULE.lean` from the repository root. Keep the driver and its private reader together. A valid Git-visible record returns 0 and an absent record returns 1, both silently. Invalid input or a failed lookup returns 2 with a diagnostic. New deposit packages no longer provide the separate `membership` command. The writer still checks the on-disk record before and after a deposit.

```bash
set -e
owners=(
  D5/S3/Combinatorics/Graph/Distances/TreeContact.lean
  D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarModel.lean
  D5/S3/Combinatorics/Graph/Eccentric/Poklukar/CaterpillarScore.lean
  D5/S3/Combinatorics/Graph/Eccentric/Poklukar/DiameterCandidates.lean
  D5/S3/Combinatorics/Graph/Eccentric/Poklukar/LeafTransfer.lean
)
selectors=()
targets=()
for owner in "${owners[@]}"; do
  selectors+=(--selector "$owner")
  module=${owner%.lean}
  targets+=("${module//\//.}")
done
report="$PWD/.lake/build/stratalint/owner-repin-report.json"
make lean-report-prepare LEAN_TARGETS="${targets[*]}"
make lean-report-scoped LEAN_TARGETS="${targets[*]}" LEAN_REPORT="$report"
trureturing-lean-deposit ledger-align "${selectors[@]}" --candidate-lean-report "$report"
```

The report roots must match the selected owners exactly. The Rust writer checks their import closure and existing registrations before writing. Use the host's `TRURETURING_FROZEN_INTERFACE_INVENTORY` with prepared Lean artifacts. Read the `LEDGER_ALIGN` summary and check the exit status before proceeding. First freeze uses `ledger-align --add MODULE.lean --candidate-lean-report REPORT` with a report rooted at that module.

For writes that require measurement, set `STRATALINT_FROZEN_REFRESH_MEASURER` to the selected frozen driver's executable path. Use an absolute path or an explicit relative path such as `./bin/trureturing-frozen-refresh`. A missing value, an empty value or a bare command name fails before any record in the batch changes. An unchanged ordinary re-pin still needs no measurer. New writers no longer select an Agent Scripts directory. Use `ledger-align` for add, re-pin and refresh. The intermediate `prepare-frozen`, `measure-frozen` and `check-measurements` commands belonged to earlier managed packages. Those packages keep their original interfaces.
