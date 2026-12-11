| 公开声明 | kind | 类型闭合 | 直接依赖含判定程序标记 | 模块内直接依赖(consumer → prerequisite) | 模块外依赖 | axioms |
|---|---|---|---|---|---|---|
{{ROWS}}
**本表不给判形**。机器三次尝试分类都产出了伪造结论(经本模块定理即 content;活路径无本模块定理即 bind-only;类型闭合且出现判定程序即数值证书——第三条在一条两行推导上误触发)。故此表只报事实:kind、类型是否闭合、**直接**依赖里是否出现判定程序标记(`decide` / `norm_num` 一族)、内核直接依赖、模块外依赖、axioms。**注意该列只看直接依赖**:一条自身用 `decide` 但把它藏在私有引理里的定理,这一列会显示「否」;而一条只是引用了它的定理反而可能显示「是」。它是原始事实,不是「谁在做计算」的答案。**`proof_shape` 与 `escape_witness` 由提出方在正文的判词段逐条给出并说明理由,评审席可推翻**(5⁗)。{{PENDING}}

依赖两列由内核环境导出(`Expr.getUsedConstants` 于证明项与类型,展开辅助常量),不是文本扫描;`axioms` 列由 `Lean.collectAxioms` 得出。

---

## 首冻保真证据(SKILL.md:241-251;缺项即阻断 deposit)

| 项 | 证据 | 状态 |
|---|---|---|
| 假设可满足性 | `example : … := …`(须在钉版工具链下真 elaborate) | 待填 |
| 论域可居 | `example : … := …` | 待填 |
| 逐子句保真 | atom 子句 ↔ Lean binder/假设/结论 一一对照表 | 待填 |
| 逐符号发射保真 | Blueprint `.md` 显示式 vs Lean 声明,逐符号 | 待填 |

**散文断言不算证据**:必须是能编译的项;产不出即 `open`,不 deposit。

### 七个 grader trap(逐条给结论或「不适用」)

- **witness-vs-universal**:待填
- **instance-vs-general**:待填
- **conditional-vs-unconditional**:待填
- **pointwise-vs-operator**:待填
- **proof-internal-vs-addressable-statement**:待填
- **multi-clause residue names**:待填
- **mechanism-vs-outcome**:待填

### 逐条 escape_witness

| 公开定理 | proof_shape | escape_witness(content 才有;bind-only 写 `—` 并记一条有向边) |
|---|---|---|
{{WITNESSES}}
**判形按 5⁗ 判:把私有引理内联后问反事实**。私有引理自身若只是 `rfl` / `simp [该定义]` / `norm_num`,它零贡献,消费者是 bind-only;若它经具名非平凡引理搬运或作归纳,才是 content。上表的依赖列是证据,**不是判据**——它说依赖了谁,不说那个依赖干了多少活。
