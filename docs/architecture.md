# FTQCLean：架构

本文件说明库现在的样子和仍然有效的设计决定。定义见 [definitions.md](definitions.md)，已证明的目标和计划见 [roadmap.md](roadmap.md)，来源与约定见 [references.md](references.md)，强于文献的新结果与反例见 [strengthenings.md](strengthenings.md) 与 [new-results/README.md](new-results/README.md)，带着假设的定理见 [assumptions.md](assumptions.md)，未解决的论文缺口见 [open-gaps.md](open-gaps.md)。

最初的架构文件写于代码之前（2026 年），计划了评估器 `fteval`、信任账本、机器卡、`spec.lock`、蓝图、`verification/` 目录、`FTQCLeanCert` 库、命名空间 `FTQC` 和自动检查的导入层。这些都没有建。旧文本在 git 历史里（提交 7b992d77 及以前）。

## 1. 库是什么

FTQCLean 是 QICLean（有限维量子信道）、TNLean（张量网络）之后的第三个库。它依赖 Mathlib 和 QICLean，不导入 TNLean，也不导入第三方的量子纠错库。版本钉在 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 里；`lakefile.toml` 只直接要求 Mathlib 和 QICLean。

主库 `FTQCLean` 没有 `sorry`。未完成的目标陈述放在另一个库 `FTQCSkel`（`skeleton/`），默认构建不包括它。

库的产品是定理：码的参数，线路与噪声的含义，协议在写明的假设之下的失败概率上界。具体对象（某个码的距离、某张调度表的合法性）由内核求值一个已证明可靠的检查器得到。

## 2. 目录

各目录的内容见 [README](../README.md) 的表。模块数（2026 年 12 月，共 8,049 个子模块文件，`FTQCLean.lean` 可达 8,047 个模块，另有 3 个 `Stabilizer/DHLV` 文件在 `tools/check_modules.py` 的例外列表里）：FT 5311，Stabilizer 852，Quantum 437，Codes 355，Machine 297，ForMathlib 279，Classical 212，Binary 91，Clifford 77，Circuit 41，Crypto 31，Pauli 27，Symplectic 22，Cert 10，Semantics 7。

- 目录按主题分，不是导入层：`Stabilizer`、`Quantum`、`Codes`、`FT` 之间互相导入。`FT/AharonovBenOr` 有自己的[说明](../FTQCLean/FT/AharonovBenOr/README.md)。
- `Binary`、`Symplectic`、`Pauli`、`Classical`、`Cert`、`ForMathlib` 的文件不直接导入 QICLean。直接导入它的是 `FT`、`Quantum`、`Circuit`、`Stabilizer`、`Codes`、`Crypto`、`Semantics`、`Clifford`、`Machine`。
- `ForMathlib` 放一般数学，供以后提交给 Mathlib。全部 279 个文件均无非 `ForMathlib` 的 `FTQCLean` 导入（其中 `Analysis/PackingDuality.lean` 与 `Matrix/StarDotProduct.lean` 复用 `QICLean`，其余 277 个只依赖 Mathlib）。

## 3. 仍然有效的决定

| 编号 | 决定 |
|---|---|
| I1 | **一个概念一个定义。** 二元的距离问题用 `DistProblem`，辛向量用 `Symp`，泡利算符用 `GenPauli`（量子比特的是 `Pauli`），对抗性的随机噪声用 `IsLocalStochastic`。新的变体要有与原定义相连的定理。 |
| I3 | **定理只用三条标准公理**：`propext`、`Classical.choice`、`Quot.sound`。没有 `native_decide`、`bv_decide` 和新公理。 |
| I6 | **忠实于来源。** 不加来源没有的假设；不等式照原样写；范围受限的版本在名字和文档串里说明；来源有误时写进 `docs/paper-gaps/`。 |
| I8 | **不依赖第三方的量子纠错 Lean 库。** 别处证过而本库没有重证的结果算文献。 |
| I11 | **来源钉到版本和编号。** 文档串写明来源的定理号。 |

编号沿用旧文件。旧的 I2、I4、I5、I7、I9、I10 讲的是没有建的导入层、命名检查、可达性报告、蓝图和账本，不再是规则。

另有三条约定影响定理的形状：

- **阈值定理的结论**是输出分布与理想分布的全变差距离（`ComposableFT.tvDist`，与 `statDist` 相等）。协议可以放弃，放弃记为结局 `none`，理想分布经 `some` 推出；放弃概率的上界是推论（`ComposableFT.FaultTolerant.abortProb_le`）。
- **丢失不是线性故障。** 原子丢失之后，后面的门不再发生，探测器集合也随之改变。丢失因此索引一族条件线路（`CliffordCircuit.given`，`LossPattern`），不作为一种机制放进一个线性的探测器模型。
- **假设写在陈述里。** 没有证明的物理或数学前提是定理的显式假设或结构的字段，文档串要说它是假设，并列入 [assumptions.md](assumptions.md)。

## 4. 计算与信任

量的大小由内核算出，或者只引用论文，两者之间没有中间等级。编译后运行的程序（`tools/` 里的脚本、外部求解器）只产生数据，数据由内核检查，所以生成程序不在可信基里。

### 证书格式

`Cert/Checker.lean` 实现了格式 1–6，编号沿用旧文件的 §5.3：

1. 秩的下界（`RankCert`）；
2. 核的基（`KernelCert`）；
3. CSS 条件（`CSSCert`）；
4. 不在行空间里（`NotInSpanCert`）；
5. 逻辑权重的上界（`UpperBoundCert`）；
6. 距离的下界，穷举（`LowerBoundCert`）。

这些检查器用 `ℕ` 的按位运算和对 `List` 的结构递归，由 `decide +kernel` 收尾。双变量自行车码 [[90,8,10]]、[[108,8,10]]、[[144,12,12]] 的下界用另一种搜索（`Stabilizer/Decoding/ClusterSearch.lean`），表由 `tools/bb_cluster_search.py` 生成。

调度的合法性不需要证书，由 `compilesB` 直接求值（`compilesB_sound`）。

### 限度

穷举不能给出 `[[1152,580]]` 码的距离下界：权重低于 12 的候选约有 1.1×10²⁶ 个。对 Zhao 等人表 A1（`P = 96`）的仿射映射，结构化/群论与内核检查的组合已精确认证其全部参数为 `[[1152,580,12]]`（`ApmZhaoTableA1.numLogical_eq`、`ApmZhaoTableA1.distance_eq_twelve`，见 [zhao-1152.md](new-results/zhao-1152.md)）；另一组不同仿射映射的 `ApmZhao1152` 距离为 6（早期结构下界为 `ApmZhao1152.four_le_distance`）。

## 5. 与上游的关系

- **QICLean** 只收通用的量子信息，不收码、探测器、解码器和原子。
- **Mathlib** 的候选在 `ForMathlib/`。提交之前要改成 Mathlib 的命名和风格。
- **第三方**：不向第三方的量子纠错库提交。

## 6. 不做的事

数值模拟；BP 或神经解码器的保证；泄漏的物理模型（局部泄漏的阈值定理见 quant-ph/0511065v5，以后可作主文献）。
