# trureturing Lean Inspector

The scoped report producer consumes Lean module artifacts from trureturing. The host supplies its Lake workspace, registered module list, source files and toolchain. The Inspector, interface and Reg package sources here come from the trureturing-tools version linked below. Their paths under `tools/` are part of the Lake package contract. [Original sources and license](https://github.com/the-omega-institute/trureturing-tools/tree/5a17078b4607192c1d45da7fd22163f6f5ab818f/tools/lean-inspector)

Build the scoped assembler using the repository Rust toolchain.

```sh
cargo build --manifest-path scoped-report/Cargo.toml --locked --release
install -d tools/lean-inspector/bin
install -m 755 scoped-report/target/release/trureturing-scoped-report tools/lean-inspector/bin/
```

The platform archive contains the tested assembler and its scoped report command. After stripping one directory, use `tools/lean-inspector` as the mise bin path. The entry accepts `trureturing-lean-report produce --repository PATH --report OUTPUT --targets MODULES`.

In the consuming workspace, `make lean-report-scoped LEAN_TARGETS='<module>'` runs Lake scope discovery and extraction. The Inspector streams each canonical module row to the Rust assembler. The independently captured request fixes its module name, source path, SHA-256 and ordered imports. The assembler requires exactly one matching row per requested module before replacing the output. It preserves declaration bytes. The Inspector validates provenance, material archives, templates and the input attestation before publication.

`scoped-report/src/policy.rs` implements the scope decision for the CLI and Verus. The proof covers ordered byte identities and nonempty completeness. Input capture, JSON encoding and parsing, Lean extraction, SHA-256 and filesystem operations supply the external facts. The native tests check partial, changed, reordered and extra rows and preservation of the existing report after rejection.

When the host passes a protected report selection, the Inspector reads the source-derived module and utility graph. It uses a gzip fact bundle only when its schema, module and input address match. A usable root covers its published dependencies. A missing or stale bundle continues to its imports. Other modules use the prebuilt Lake report provider. The assembler checks the same module identities before publishing either report format. Trusted row digests and named material contents are validated again when the report is read. The Verus scope covers the address decision and ordered membership. The file readers, JSON parser, digest computation and Lake execution supply their inputs.

## Chrono Harness 仓库起点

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

Lean 宿主可调用 Rust 命令列出四个 Lake 目标并运行编译判官和 typed-capacity 检查。[命令与发布说明](tools/compiled-judge/README.md)
