<h3><a href="ROADMAP.md">English</a> | 简体中文</h3>

# Fermix 严格内存安全：形式化证明架构与编译器加固路线图

本文档把两件事直接摊开讲清楚：
1. **Fermix 不靠 `'a` 生命周期标注，究竟靠哪五条形式化定理保证严格内存安全与零数据竞争**；
2. **逐行审计当前 Fermix Stage-0 / Stage-1 编译器代码后暴露出的 6 个真实安全缺口**，以及从形式化定理直接落地的分阶段开发路线图（同步跟踪于 `fermix-lang/fermix`）。

---

## 一、Fermix 严格内存安全的五大形式化支柱

要证明任意安全 Fermix 程序（不含 `raw(Mem)` / `raw(Asm)` / `raw(FFI)`）严格不存在 UB、释放后使用（UAF）、双重释放（Double-Free）、数组越界、悬垂引用与数据竞争，编译器必须机械守住以下五道正交不变量：

1. **支柱一：MVS 独占律（`E1003` / `E1008`）** —— 已证于 [FermixFormal/MVS.lean](../FermixFormal/MVS.lean)
   - 任何函数调用（含方法接收者 `self`）中，每个 `inout` 可变借用路径必须与**所有其他实参**路径不相交——**同时禁止 `inout × inout`（写-写别名）和 `inout × let` / `inout × sink`（读-写别名）**。
   - 核心定理：`FermixFormal.MVS.exclusivity_forbids_rw_and_ww_alias`。
2. **支柱二：流敏感 `sink` 所有权 + 循环不动点 + 确定性 LIFO `Drop`（`E1002` / ADR-01）** —— 已证于 [FermixFormal/MVS.lean](../FermixFormal/MVS.lean)
   - 变量初始为 `live`，`sink x` 置为 `moved`，普通赋值恢复 `live`。
   - `if`/`else` 汇合采用保守格并（`live ⊔ moved = maybeMoved`），作用域退出时 `maybeMoved` 必须依赖精确的运行时 drop flag，否则会双重释放或泄漏。
   - `while`/`for` 循环**必须满足循环不变量不动点**（`envBody ⊑ envEntry`），严禁在循环体中 `sink` 移走外层变量而不在回边前确定性重新初始化。
   - 携带 `Drop` 的非 Copy 类型禁止经由 `let y = x;` 静默按位浅拷贝（必须走 `sink` 移交或显式克隆）。
   - 核心定理：`FermixFormal.MVS.sink_flow_soundness`、`FermixFormal.MVS.lifo_drop_sound`。
3. **支柱三：空间越界安全与 `-fwrapv` `BitVec 64` 区间域可靠性（`E3003/E3004/E3007`，ADR-04/12/13）** —— 已证于 [FermixFormal/Interval.lean](../FermixFormal/Interval.lean)
   - 数组与切片索引默认插入确定性 `fermix_trap`，仅在静态证明 `0 ≤ idx < len` 时消除。
   - 已在 `BitVec 64` 补码语义下严格证明：对任意 `x : i64`（含负数）和非负掩码 `c ≥ 0`，恒有 `0 ≤ (x & c) ≤ c`（`bit_and_nonneg_sound`），为 ADR-13 环形缓冲区零开销越界消除提供内核级背书。
   - `-fwrapv` 二补码回绕下，加/减/乘/取反的抽象传递函数**必须校验结果区间未越出 `[I64_MIN, I64_MAX]`**，否则必须保守扩宽为 `Top`（`add_wrap_sound`）。
   - 双轨 `where` 契约比较判定（`proven`/`violated`/`unknown`）已证可靠（`eval_cmp_sound`）。
4. **支柱四：传递式 `using(...)` 能力隔离与零数据竞争 `Send`（`E2001/E2004/E2007/E5001/E5002`，ADR-09/12）** —— 已证于 [FermixFormal/Capabilities.lean](../FermixFormal/Capabilities.lean) 与 [FermixFormal/Types.lean](../FermixFormal/Types.lean)
   - 任意 `raw(c)` 须有 `c ∈ fn.caps`，且**任意函数调用 `f → g` 必须满足 `g.caps ⊆ f.caps`**（覆盖全部 `FFI` / `Mem` / `Asm` / `Spawn`，不能只传递 `FFI`）。
   - `main` 永不隐式持有 `Mem` / `Asm` / `Spawn`（`main_lacks_privileged_caps`）。
   - `Send` 必须对 `struct`、**`enum`**、数组、切片递归封闭（`send_no_raw_ptr`）；跨线程 `sink` 移交保持单线程独占堆所有权不变量，从语义上消除数据竞争（`send_sink_preserves_disjoint_ownership`）。
5. **支柱五：无 `'a` 的非逃逸 `subscript`/`yield` 双层词法域（`E1001/E1004/E1009`，ADR-03）** —— 已证于 [FermixFormal/Projection.lean](../FermixFormal/Projection.lean)
   - 借用投影绑定在双层词法域内（`projected owner` vs `owned`），禁止作为函数返回值或结构体字段逃逸（`projected_cannot_escape`），强制 `yield` 位置与可变模式一致（`yield_mode_consistent`），且在投影活跃期间禁止析构宿主（`projection_never_dangles`）。

---

## 二、当前 Fermix Stage-0 / Stage-1 实现的 6 个真实安全缺口（审计结果）

对照上述定理逐行审计 `bootstrap/stage1/src/checker.fmx` 与 `crates/fermix-check/src/interval.rs`，发现 **6 个可立即转化为开发任务的真实缺口**（其中 4 个已在本仓给出机器校验反例）：

| 优先级 | 编号 | 当前状态（`fermix` `main`） | 编译器位置 | 审计缺陷与闭环进展 | 对应 Lean 4 反例/定理 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **P0** | **G1** | **已闭环**（`fermix` PR #42，`d72a325`） | `bootstrap/stage1/src/checker.fmx` | `check_call_inout_args` 已升级为完整路径前缀重叠校验，拦截 `inout × let`、方法接收者 `x.m(inout x)` 及未证明不等的数组下标重叠（报 `E1003`）。 | `stage1_inout_only_misses_rw_alias` |
| **P0** | **G2** | **已闭环**（`fermix` PR #42，`d72a325`） | `bootstrap/stage1/src/checker.fmx`、`emit_c23.fmx` | `while` / `for` 循环体已升级为二遍不动点检查，禁止 `Drop` 类型隐式浅拷贝（`E1002`），并为 `maybeMoved` 分支发射 C23 运行时析构标志（`_fmx_drop_*`）。 | `single_pass_while_unsound_witness` |
| **P0** | **G3** | **部分闭环**（Stage-0 已于 PR #37 / `4934c72` **闭环**；Stage-1 **待办**） | `crates/fermix-check/src/interval.rs` | Stage-0 `add`/`sub`/`mul`/`neg` 已在 `-fwrapv` 下加入 `[I64_MIN, I64_MAX]` 回绕保守扩宽至 `Top`；将已证可靠的 `BitVec 64` 区间域移植至 Stage-1 仍待办。 | `unbounded_add_unsound_under_fwrapv` |
| **P0** | **G4** | **已闭环**（`fermix` PR #42，`d72a325`） | `bootstrap/stage1/src/checker.fmx`、`prescan.fmx` | 全部四类能力（`FFI`/`Mem`/`Asm`/`Spawn`）已沿用户调用图传递校验；非 `Send` 不动点已覆盖 `enum` 载荷与嵌套数组/切片；`check_spawn_block` 已接入类型推导与函数返回类型表（`CTX_FN_RETS`）。 | `enum_raw_ptr_not_send`、`capability_confinement` |
| **P1** | **G5** | **待办** | `bootstrap/stage1/src/checker.fmx` | Stage-1 尚未实现 `E1001`（结构体存裸引用）、`E1004`（`inout`/`subscript` 逃逸）、`E1009`（`yield` 位置与模式）、`E2005`（`@must_use`）与 `E3001`/`E3002`（`UninitBuf` 初始化追踪）。 | `projection_never_dangles`、`yield_mode_consistent` |
| **P1** | **G6** | **待办** | `bootstrap/stage1/src/checker.fmx`（架构层） | Stage-1 目前基于词法 Token 流扫描而非带类型 HIR/CFG；要彻底闭环 `G5` 及后续分析，需把 Stage-1 语义检查升级到带符号解析、类型推导与基本块 CFG 的 Typed HIR 层。 | 整个 `FermixFormalCore` 以 Typed AST/HIR 为前提 |

---

## 三、分阶段联动路线图（`fermix-formal` ⇄ `fermix`）

### Phase 1 — 核心元理论与缺口固化（v0.1，**已完成**）
- [x] 建立 `fermix-lang/fermix-formal` 仓库，接入 Comparator（`Challenge.lean` / `Solution.lean`）、`SpecCheck.lean`、`AuditAxioms.lean`、`verify_ssot.py`、`leanchecker` 与 `nanoda` 独立内核 CI。
- [x] 完成五大内存安全支柱的 15 条核心定理证明（零 `sorry`、零自定义公理）。
- [x] 给出对应当前编译器的 4 条机器校验缺口反例（`G1`–`G4`）。
- [x] 在 `fermix-lang/fermix` 发布对应的编译器内存安全加固 Roadmap Issue。

### Phase 2 — 修复编译器 P0 缺口 & 深化形式化模型（v0.2）
- **`fermix-lang/fermix` 侧**：
  - [x] **G1**（`PR #42`，`d72a325`）：补齐 `inout × let` / `inout × sink`、方法接收者与数组下标别名检查（`E1003`）。
  - [x] **G2**（`PR #42`，`d72a325`）：Stage-1 循环 `sink` 升级为二遍不动点校验；C23 代码生成补齐 `maybeMoved` 运行时 drop flag（`_fmx_drop_*`）并禁止 `Drop` 隐式浅拷贝（`E1002`）。
  - [ ] **G3**（Stage-0 已于 `PR #37` / `4934c72` **完成**）：`interval.rs` 算术运算已加 `[I64_MIN, I64_MAX]` 回绕守卫；将已证可靠的 `BitVec 64` 区间域移植至 Stage-1 仍待办。
  - [x] **G4**（`PR #42`，`d72a325`）：全能力（`FFI`/`Mem`/`Asm`/`Spawn`）调用图传递、非 `Send` 不动点覆盖 `enum` 载荷及 `E5001` 推导类型校验均已闭环。
- **`fermix-lang/fermix-formal` 侧**：
  - [x] 已补齐 `sub`/`mul`/`neg` 回绕守卫与 `checked_*`/`saturating_*` 规约（`FermixFormal/Interval.lean`）、多能力 `raw(S)` 与 `raw(Mem)` 隔离（`Capabilities.lean`）、定义点泛型（`Generics.lean`）、`"FMX1"` 弹性 VWT 演进与析构安全（`ResilientABI.lean`）及 `emit-lean` 导出契约（`EmitLean.lean`）。
  - [ ] 形式化数组元素不相交性（`i ≠ j → a[i] ⊥ a[j]`）、结构体字段级局部 `sink` 移动、`needsDrop` 线性防拷贝语义、`shr` 及 `UninitBuf` 初始化状态机（`E3001`/`E3002`）。

### Phase 3 — Typed HIR 检查器、`subscript`/`yield` 与证明义务导出（v0.3）
- **`fermix-lang/fermix` 侧**：
  - 将 Stage-1 `checker.fmx` 从 Token 扫描升级为 Typed HIR + CFG 基本块分析（**G6**）。
  - 补齐 Stage-1 `E1001`/`E1004`/`E1009`/`E2005`/`E3001`/`E3002`（**G5**）。
  - 增加可选 `fermix1 emit-lean`，将区间域判定为 `Unknown` 的 `static requires` 导出为独立 `.lean` 证明义务（恪守 ADR-05 编译器零外部依赖红线）。
- **`fermix-lang/fermix-formal` 侧**：
  - 形式化作用域 `parallel { ... }` 结构化并发借用（多线程只读共享 + join 屏障安全）。
  - 形式化弹性 ABI `"FMX1"` Value Witness Table 析构分派可靠性（`HAS_DESTRUCTOR` + `destroy_symbol`，ADR-01）。
  - 形式化 MIR → C23 翻译保持性（越界 trap、`-fwrapv` 算术与 LIFO `Drop` 顺序等价）。
