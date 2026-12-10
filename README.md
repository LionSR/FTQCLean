# FTQCLean

量子纠错与容错量子计算的 Lean 4 库。目标是把容错的主要定理机器检验到内核级：码、线路、噪声模型、门控件，一直到阈值定理和资源开销。

库里现在约有 1,100 个模块、约 60 万行 Lean，不含 `sorry`。

## 依赖与构建

- Lean `v4.36.0-rc1`（见 `lean-toolchain`）
- [Mathlib](https://github.com/leanprover-community/mathlib4) `v4.36.0-rc1`
- [QICLean](https://github.com/LionSR/QICLean)（有限维量子信道；版本钉在 `lakefile.toml`）

```bash
lake exe cache get
```

```bash
lake build
```

默认目标是整个 `FTQCLean` 库，编译时警告视为错误（`-DwarningAsError=true`）。

在共享机器上并行工作时，请通过 `tools/lake.sh` 运行 Lean：它只放行 `build`、`lean`、`env lean`，以只读方式挂载共享的依赖包，并用 `tools/slot.sh` 限制同时运行的编译数。`tools/new_tree.sh` 生成一个不需要重新编译依赖的私有工作树。

```bash
tools/lake.sh build FTQCLean.FT.ThresholdTheorem
```

```bash
tools/lake.sh lean tests/SteaneWiring.lean
```

## 内容

| 目录 | 内容 |
|---|---|
| `FTQCLean/ForMathlib/` | Mathlib 的候选：连通集计数、二项尾界、Krawtchouk 多项式、统计距离、GF(4)、辛基 |
| `FTQCLean/Binary/` | F₂ 线性代数；Edmonds 开花算法、匹配对偶与匹配证书 |
| `FTQCLean/Symplectic/`、`Pauli/`、`Clifford/` | 辛空间、泡利群（量子比特与 qudit）、Clifford 群、表格模拟、Clifford 生成与综合、Clifford 层级 |
| `FTQCLean/Classical/` | 经典线性码：Hamming、Reed–Muller、Reed–Solomon、卷积码、MacWilliams 恒等式、Singleton 界 |
| `FTQCLean/Stabilizer/` | 稳定子码、CSS 码、子系统码、码的串接、色码、双变量双循环码、超图乘积码、Floquet 码、图态与 MBQC、纠缠辅助码、哈希界 |
| `FTQCLean/Codes/` | 具体码族：小码、Steane 码、[[4,2,2]] 擦除恢复、表面码与环面码（探测器、匹配解码、读出、格点手术）、魔术态蒸馏与工厂、Knill C4/C6 |
| `FTQCLean/Circuit/` | 平坦线路、探测器误差模型（`Dem`）、Kraus 边缘分布、Born 规则、丢失、带地址的故障历史 |
| `FTQCLean/Quantum/` | 量子码与信道：纠错条件、近似纠错、信道容量、无克隆、退相干自由子空间、纯交换相互作用的普适性、量子中继 |
| `FTQCLean/FT/` | 容错：位置与噪声模型、扩展矩形（exRec）、门控件、验证过的辅助态制备、串接阈值与塔式构造、Aharonov–Ben-Or 定理、Knill 方案、表面码计算、常数开销、Solovay–Kitaev、精确综合、Eastin–Knill、误差缓解下界 |
| `FTQCLean/Crypto/` | BB84 与 QKD 安全性、认证、秘密分享与可验证量子秘密分享、多方量子计算 |
| `FTQCLean/Semantics/` | 到 QICLean `Circuit` 的指称，丢失的语义 |
| `FTQCLean/Machine/` | 原子阵列与调度 |
| `FTQCLean/Cert/` | 证书检查器（`decide +kernel`） |
| `tests/` | 回归测试：Aharonov–Ben-Or、Steane、表面码接缝、环面码等具体实例的检查 |
| `skeleton/` | 前沿：尚未实现的目标陈述，证明为 `sorry`；独立的 Lake 库 `FTQCSkel`，不由 `lake build` 编译，见 [`skeleton/README.md`](skeleton/README.md) |

主要文献包括 Gottesman 的教材草稿 *Surviving as a Quantum Computer in a Classical World*、Aliferis–Gottesman–Preskill、Aharonov–Ben-Or、Knill，以及 He–Nguyen–Pattison 的可复合容错（2508.08246v2）。每个定义和定理的出处写在它的文档串里。

## 规则

- **证明完整性。** 库里的定理只依赖三条标准公理：没有 `sorry`、`admit`、新公理、`native_decide`、`bv_decide`。`sorry` 只允许出现在 `skeleton/`。
- **忠实于来源。** 不加来源陈述里没有的假设；来源的不等式逐字转写；范围受限的版本单独陈述；来源没有覆盖的情形记在 `docs/paper-gaps/` 的注记里。
- **一个概念一个定义。** 详见 `docs/architecture.md` 的不变量 I1–I11。

## 设计文档

下面四份设计文档写于代码之前，开头的“状态”一段仍是当时的描述；目录树和模块名与现在的代码不完全一致，以代码为准。

| 文件 | 内容 |
|---|---|
| [`docs/architecture.md`](docs/architecture.md) | 库是什么：定位、不变量、分层与导入规则、腰部声明、信任等级 |
| [`docs/definitions.md`](docs/definitions.md) | 规范定义（Lean 草图） |
| [`docs/roadmap.md`](docs/roadmap.md) | 定理目标、构建顺序、规模、未核实事项 |
| [`docs/references.md`](docs/references.md) | 主文献（钉到确切的 arXiv 版本）、约定、声明到来源的对照 |
| [`docs/paper-gaps/`](docs/paper-gaps/) | paper-gap 注记：来源证明中的缺口及本库的处理 |

## 许可证

Apache 2.0，见 [`LICENSE`](LICENSE)。
