<h3><a href="README.md">English</a> | 简体中文</h3>

# Fermix Formal — Fermix 内存安全 Lean 4 形式化元理论

> **说明** *（最后同步基线：`b0ca336`）*：本仓库正在快速演化中，一切以源码为准。

[![Secret and layout gate](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/guards.yml)
[![Lean 4 CI](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/lean_build.yml)
[![Independent kernel (nanoda)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml/badge.svg)](https://github.com/fermix-lang/fermix-formal/actions/workflows/independent-kernel.yml)
[![License: Apache-2.0 WITH LLVM-exception OR MulanPSL-2.0](https://img.shields.io/badge/License-Apache--2.0%20WITH%20LLVM--exception%20OR%20MulanPSL--2.0-blue.svg)](LICENSE-MULAN)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25446058.svg)](https://doi.org/10.5281/zenodo.25446058)

基于零外部依赖 **Lean v4.36.0** 构建的 [Fermix](https://github.com/fermix-lang/fermix) 内存安全、零数据竞争并发与静态契约可靠性形式化仓库（对齐 `fermix v1.0.0-beta.1`、`ABI 1.0.0-beta.2` / `FMX1`、ADR-01–ADR-13）。证明无 `'a` 生命周期标注下的安全保证，并以反例见证直接驱动编译器加固路线图（[docs/ROADMAP.zh-CN.md](docs/ROADMAP.zh-CN.md) · [English](docs/ROADMAP.md)）。

双层内核校验：[Solution.lean](Solution.lean)（入口）、[FermixFormalCore.lean](FermixFormalCore.lean)（汇总）、[SpecCheck.lean](SpecCheck.lean)（`rfl`/`exact`/`decide` 机械锁）与 [AuditEnv.lean](AuditEnv.lean)（公理 ⊆ `{propext, Quot.sound, Classical.choice}`，零 `unsafe`/`opaque`/`partial`），并经 `leanchecker` 与独立 Rust 内核 `nanoda` 复核（[.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml)）。

## 快速构建与校验

```bash
git config core.hooksPath .githooks              # 启用 pre-commit 密钥与布局门禁
python3 scripts/check_no_secrets.py --tree       # 密钥与根目录布局校验
python3 scripts/verify_ssot.py                   # 双向 SSOT 一致性门禁
lake build --wfail FermixFormal FermixFormalCore Solution SpecCheck fmx-tv
lake env lean -DwarningAsError=true AuditEnv.lean
lake env leanchecker FermixFormalCore
lake exe fmx-tv --self-test
```

## 模块地图（48 个模块 · 1702 条定理（1518 公有 / 184 私有辅助）· 1457 个定义/缩写 · `AuditEnv.lean` · `Lean v4.36.0` · 零 `sorry`）

| 模块 | 支柱与核心范围 |
| :--- | :--- |
| [FermixFormal/Types.lean](FermixFormal/Types.lean) | 结构化 `Send` 与 `Drop`（ADR-01 / 12）；缺口 #4 反例（`fermix` PR #42 / `d72a325`） |
| [FermixFormal/MVS.lean](FermixFormal/MVS.lean) | MVS 独占律、流敏感 `sink` 与 LIFO `Drop`；缺口 #1/#2 反例（PR #42 已闭环） |
| [FermixFormal/Interval.lean](FermixFormal/Interval.lean) | `BitVec 64`（`-fwrapv`）区间域、显式溢出运算与缺口 #5 反例（Stage-0 PR #37） |
| [FermixFormal/Capabilities.lean](FermixFormal/Capabilities.lean) | 传递式 `using(...)`、`raw(S)` 隔离与零数据竞争并发（ADR-09 / 12） |
| [FermixFormal/CapAttenuation.lean](FermixFormal/CapAttenuation.lean) | 单调能力衰减格与后量子/混合签名准入门控（`fermix#209`、`FMX1`） |
| [FermixFormal/CapGraph.lean](FermixFormal/CapGraph.lean) | `Quiver.Monotone` / `StrictMono` 与能力衰减 DAG 健全性 |
| [FermixFormal/Projection.lean](FermixFormal/Projection.lean) | 非逃逸 `subscript` / `yield` 词法域（ADR-03） |
| [FermixFormal/Generics.lean](FermixFormal/Generics.lean) | 定义点泛型约束健全性（ADR-02，F3） |
| [FermixFormal/ResilientABI.lean](FermixFormal/ResilientABI.lean) | `"FMX1"` `resilient struct` VWT 演进与 Phase 0 零填充布局（`fermix#138`） |
| [FermixFormal/PwtMonotonicPrefix.lean](FermixFormal/PwtMonotonicPrefix.lean) | `"FMX1"` 单调前缀 PWT 布局、子类型演进与回退派发（`fermix#138` P4） |
| [FermixFormal/ResilientGenericStride.lean](FermixFormal/ResilientGenericStride.lean) | 弹性泛型 VWT 步长对齐、槽位互不重叠与三字句柄（`fermix#138` G3） |
| [FermixFormal/EmitLean.lean](FermixFormal/EmitLean.lean) | `fermix1 emit-lean` 证明义务导出契约（`fmx-lean-v1`，F4） |
| [FermixFormal/CapKernelBridge.lean](FermixFormal/CapKernelBridge.lean) | `fmx-lean-v2` 桥接（`bridge/cap_kernel.fmx`，`fermix-os#11`，2 万组 C99 差分预言机） |
| [FermixFormal/Atomics.lean](FermixFormal/Atomics.lean) | 弱内存序原子操作（`fermix#32`）与 SMP 吊销可靠性 |
| [FermixFormal/Closures.lean](FermixFormal/Closures.lean) | 非逃逸词法闭包与捕获独占性（`fermix#35` E2） |
| [FermixFormal/OsKernel.lean](FermixFormal/OsKernel.lean) | `fermix-os` 内核子系统（`vmm.fmx` W^X、`spsc.fmx`、`pmm.fmx`、宿主桥接） |
| [FermixFormal/PackageDeps.lean](FermixFormal/PackageDeps.lean) | 包依赖 DAG 无环性、40/64 位 SHA 锁文件与供应链能力隔离 |
| [FermixFormal/FCoreBCE.lean](FermixFormal/FCoreBCE.lean) | F-Core 批量切片边界、支配守卫 BCE 与零字节 ghost 擦除（`fermix#85` / `#93`） |
| [FermixFormal/VerifiedLowering.lean](FermixFormal/VerifiedLowering.lean) | `defer` / `errdefer`、`@builtin`、`sinkReinit` 与循环验证降级（`fermix#112`） |
| [FermixFormal/TranslationValidator.lean](FermixFormal/TranslationValidator.lean) | 可执行翻译校验器 `fmx-tv`（`fmx-tv-v1`/`v2`；[TvCli.lean](TvCli.lean)） |
| [FermixFormal/VerifiedDropBceLowering.lean](FermixFormal/VerifiedDropBceLowering.lean) | 自动 `_fmx_drop_<x>` 标志、字段覆写先析构后写与守卫 BCE 降级 |
| [FermixFormal/DynamicCursorBce.lean](FermixFormal/DynamicCursorBce.lean) | 动态游标守卫 BCE 与定宽小端/野拷贝内建（`@load_u*_le`、`@copy_*`，`fermix#102`） |
| [FermixFormal/CfgDataflow.lean](FermixFormal/CfgDataflow.lean) | 第五波 CFG 抽象解释（`MoveLat`/`InitLat`、`fmx-tv-v3` `cfg`，`fermix#113`） |
| [FermixFormal/CoreIrLowering.lean](FermixFormal/CoreIrLowering.lean) | 第五/九波 HIR → Core-IR 与扁平 `CORE_BRANCH` 降级（`fermix#113` / `#124`） |
| [FermixFormal/C23Refinement.lean](FermixFormal/C23Refinement.lean) | 第六波 Core-IR → 受限 C23 `-fwrapv` 精化与无 UB 证明（`fermix#113` F2） |
| [FermixFormal/FlattenAudit.lean](FermixFormal/FlattenAudit.lean) | 第七波零成本抽象审计（SROA、向量化、SCEV，`fermix#120` Z1） |
| [FermixFormal/BorrowSlice.lean](FermixFormal/BorrowSlice.lean) | 第八/九波 `in` 借用、非逃逸 `Slice` 与三重 `N_TRAP(1)` 子切片（`fermix#708`） |
| [FermixFormal/SourceCrossCheck.lean](FermixFormal/SourceCrossCheck.lean) | 第十一波独立 `.fmx`/`.c` 源码交叉校验器与下界审计（`#26`） |
| [FermixFormal/BackendTV.lean](FermixFormal/BackendTV.lean) | 实验性原生后端翻译校验（`BitVec 64`、寄存器分配、溢出与窥孔，`fermix#121`） |
| [FermixFormal/FCoreV2.lean](FermixFormal/FCoreV2.lean) | F-Core v2 四表结构、`LAYOUT_OPAQUE_VWT` 与 `E6002` SIMD ABI（`fermix#167`） |
| [FermixFormal/E2AnfExclusivity.lean](FermixFormal/E2AnfExclusivity.lean) | 后缀 `.inout.` / `.sink.` 左到右 ANF 去糖与独占性（`fermix#177`） |
| [FermixFormal/SimdVec.lean](FermixFormal/SimdVec.lean) | 基数无关 `Simd[T, N]` 二次幂分块 + 标量尾与 `@cpu_has(Avx2)`（`fermix#167`） |
| [FermixFormal/FCoreV2Lowering.lean](FermixFormal/FCoreV2Lowering.lean) | F-Core v2 → C23/N1 降级与受保护 `vector_size` / `@cpu_has(Avx2)` 分发 |
| [FermixFormal/FCoreV2C23Bridge.lean](FermixFormal/FCoreV2C23Bridge.lean) | F-Core v2 → C23 `-fwrapv` 精化辅助层（旧端到端定理已由 `VerifiedPipeline` 取代） |
| [FermixFormal/VerifiedPipeline.lean](FermixFormal/VerifiedPipeline.lean) | 真连通端到端 `PipelineUnit`（F-Core v2 → Target → C23）可靠性证明（`#139`） |
| [FermixFormal/FCoreV2PureExprAnf.lean](FermixFormal/FCoreV2PureExprAnf.lean) | 纯标量比较 / `logNot` 的 C23 `-fwrapv` 精化与 ANF 顺序化 |
| [FermixFormal/FCoreV2ControlExprAndCast.lean](FermixFormal/FCoreV2ControlExprAndCast.lean) | Table 3 整数转型与控制流表达式（`if`/`match`/`try`/`catch`/`scoped`）ANF→`HirCfg` |
| [FermixFormal/FCoreV2TrappingAndShortCircuit.lean](FermixFormal/FCoreV2TrappingAndShortCircuit.lean) | 陷阱标量运算（`/`、`%`、`<<`、`>>`）无 UB 与短路 `&&`/`||`（`#99`） |
| [FermixFormal/AbiLayoutCore.lean](FermixFormal/AbiLayoutCore.lean) | ISA 无关 ABI 布局、对齐与抽象调用计划核心 |
| [FermixFormal/AbiClassifier.lean](FermixFormal/AbiClassifier.lean) | SysV AMD64 与 Win64/MSVC 调用约定分类器及 ABI 1.0 健全性（`fermix#631`） |
| [FermixFormal/X86IsaSubset.lean](FermixFormal/X86IsaSubset.lean) | 最小 x86-64 指令子集编解码往返、单射与小步语义（`#631`） |
| [FermixFormal/NativeX86Lowering.lean](FermixFormal/NativeX86Lowering.lean) | N1/N4 x86-64 栈对齐、被调用者保存恢复与混合 `(.integer, .sse)`（`#707`） |
| [FermixFormal/SimdPow2TailEquiv.lean](FermixFormal/SimdPow2TailEquiv.lean) | 最大二次幂分块 + 标量尾 `Simd[T, N]`（`1 ≤ N ≤ 64`）与完备 `E6002` 边界 |
| [FermixFormal/VlaSimd.lean](FermixFormal/VlaSimd.lean) | VLA SIMD `vsetvl(rem)` 活跃通道上界与位宽无关等价性（`fermix#639`） |
| [FermixFormal/Elf64Wx.lean](FermixFormal/Elf64Wx.lean) | ELF64 多段 `PT_LOAD` 页对齐、严格 W^X 与虚拟地址无重叠（`fermix#178`） |
| [FermixFormal/WheelInvariants.lean](FermixFormal/WheelInvariants.lean) | X25519 恒定时间 `cswap` 代数与区间树 `max_end` 不变量 |
| [FermixFormal/DagArena.lean](FermixFormal/DagArena.lean) | 只追加 DAG Arena 严格拓扑序、无环性与哈希驻留唯一性 |
| [FermixFormal/Basic.lean](FermixFormal/Basic.lean) | 公共导出层，汇总导出 33 条核心 `FermixFormal.*` 顶层定理 |

## 发布与治理

- **CalVer 发布规范**：**`vYYYY.MM.DD-<compat>`**（匹配 [.github/workflows/release.yml](.github/workflows/release.yml) 的 `tags: ["v*.*.*"]`）；首个标签 **`v2026.12.29-lean4.36`**。
- **独立内核 CI**：[.github/workflows/independent-kernel.yml](.github/workflows/independent-kernel.yml) 在每日定时（`0 3 * * *`）、`tags: v*`、PR 标签 `run-independent-kernel` 及 `workflow_dispatch` 时运行 `nanoda`。
- **主仓库**：[fermix-lang/fermix](https://github.com/fermix-lang/fermix)（编译器、运行时与语言规范）。
- **规则与注册表**：[AGENTS.md](AGENTS.md) · [formalization.yaml](formalization.yaml) · [lean-toolchain](lean-toolchain) · [SECURITY.md](SECURITY.md)。
- **契约与模式**：[docs/EMIT_LEAN_CONTRACT.md](docs/EMIT_LEAN_CONTRACT.md) · [docs/TRANSLATION_VALIDATION_SCHEMA.md](docs/TRANSLATION_VALIDATION_SCHEMA.md)。
- **路线图与决策**：[docs/ROADMAP.zh-CN.md](docs/ROADMAP.zh-CN.md) · [docs/ROADMAP.md](docs/ROADMAP.md) · [docs/DECISIONS.md](docs/DECISIONS.md)。
- **学术引用**：[CITATION.cff](CITATION.cff) · [.zenodo.json](.zenodo.json)。
- **SSOT 与契约检查**：[scripts/check_no_secrets.py](scripts/check_no_secrets.py) · [scripts/verify_ssot.py](scripts/verify_ssot.py) · [scripts/verify_ir_contract_sync.py](scripts/verify_ir_contract_sync.py) · [scripts/verify_emitted_lean.py](scripts/verify_emitted_lean.py)。

## 开源协议与商标

本项目采用 Apache-2.0 WITH LLVM-exception（[LICENSE](LICENSE)）或木兰宽松许可证第 2 版（[LICENSE-MULAN](LICENSE-MULAN)）双协议发布，任选其一。
Fermix 名称与标识的使用请遵守 [Fermix 商标政策](https://github.com/fermix-lang/.github/blob/main/TRADEMARK.md)。
