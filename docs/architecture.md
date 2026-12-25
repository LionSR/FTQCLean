# FTQCLean：架构

本文件说明库现在的样子和仍然有效的设计决定。定义见 [definitions.md](definitions.md)，已证明的目标和计划见 [roadmap.md](roadmap.md)，来源与约定见 [references.md](references.md)，带着假设的定理见 [assumptions.md](assumptions.md)，未解决的论文缺口见 [open-gaps.md](open-gaps.md)。

最初的架构文件写于代码之前（2026 年），计划了评估器 `fteval`、信任账本、机器卡、`spec.lock`、蓝图、`verification/` 目录、`FTQCLeanCert` 库、命名空间 `FTQC` 和自动检查的导入层。这些都没有建。旧文本在 git 历史里（提交 7b992d77 及以前）。

## 1. 库是什么

FTQCLean 是 QICLean（有限维量子信道）、TNLean（张量网络）之后的第三个库。它依赖 Mathlib 和 QICLean，不导入 TNLean，也不导入第三方的量子纠错库。版本钉在 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 里；`lakefile.toml` 只直接要求 Mathlib 和 QICLean。

主库 `FTQCLean` 没有 `sorry`。未完成的目标陈述放在另一个库 `FTQCSkel`（`skeleton/`），默认构建不包括它。

库的产品是定理：码的参数，线路与噪声的含义，协议在写明的假设之下的失败概率上界。具体对象（某个码的距离、某张调度表的合法性）由内核求值一个已证明可靠的检查器得到。

## 2. 目录

各目录的内容见 [README](../README.md) 的表。模块数（2026 年 12 月）：FT 1194，ForMathlib 834，Classical 177，Stabilizer 137，Codes 135，Quantum 62，Crypto 29，Circuit 27，Clifford 26，Binary 22，Pauli 18，Semantics 4，Symplectic 3，Machine 2，Cert 1。

- 目录按主题分，不是导入层：`Stabilizer`、`Quantum`、`Codes`、`FT` 之间互相导入。`FT/AharonovBenOr` 有自己的[说明](../FTQCLean/FT/AharonovBenOr/README.md)。
- `Binary`、`Symplectic`、`Pauli`、`Clifford`、`Classical`、`Stabilizer`、`Machine`、`Cert` 的文件不直接导入 QICLean。直接导入它的是 `Quantum`、`Semantics`、`Circuit`、`Codes`、`Crypto`、`FT`。
- `ForMathlib` 放一般数学，供以后提交给 Mathlib。它有少数文件导入 `Classical` 和 `Binary`，提交之前要去掉。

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

这些检查器用 `ℕ` 的按位运算和对 `List` 的结构递归，由 `decide +kernel` 收尾。双变量自行车码 [[90,8,10]]、[[108,8,10]]、[[144,12,12]] 的下界用另一种搜索（`Stabilizer/ClusterSearch.lean`），表由 `tools/bb_cluster_search.py` 生成。

调度的合法性不需要证书，由 `compilesB` 直接求值（`compilesB_sound`）。

### 限度

穷举不能给出 [[1152,580]] 码的距离下界：权重低于 12 的候选约有 1.1×10²⁶ 个。现有的下界 4 来自结构性论证（`ApmZhao1152.four_le_distance`）。更好的下界要靠结构性定理。

## 5. 与上游的关系

- **QICLean** 只收通用的量子信息，不收码、探测器、解码器和原子。
- **Mathlib** 的候选在 `ForMathlib/`。提交之前要改成 Mathlib 的命名和风格。
- **第三方**：不向第三方的量子纠错库提交。

## 6. 不做的事

数值模拟；BP 或神经解码器的保证；泄漏的物理模型（局部泄漏的阈值定理见 quant-ph/0511065v5，以后可作主文献）。

## 9. 现有的书本层

§2 的层树是规划。仓库里已有一层按教科书组织的开发，不在 §2.1 的树里：`Binary/`、`Pauli/`、`Classical/`、`Codes/`、`Stabilizer/`、`Quantum/`、`Clifford/`、`Symplectic/`、`FT/`、`ForMathlib/`，主文献是 Gottesman《Surviving as a Quantum Computer in a Classical World》（文献 2）和 Trivedi 的讲义 NAT3045（2025、2026）、NAT7038（`References/Trivedi/`，覆盖账本 `docs/trivedi_coverage.md`）。这一层导入 QICLean，不导入 §2 的规划层；两者的对应在定义 3.x 落地时逐个写成对应定理（I1）。规范定义仍只有一个：下面的模块若与已有定义重合，用已有的，只加桥。模块行见 `docs/definitions.md` 文末“书本层的模块行”。

**码与链复形。** `Stabilizer/Homological.lean` 的 `BasedComplex` 是链复形的规范定义。`Stabilizer/ChainComplex.lean`（三项复形 `F2Complex`，同调取商、Künneth 为线性同构）和 `Stabilizer/ChainComplexGeneral.lean`（任意长度 `F2ChainComplex`，带对偶复形）保留，用桥 `BasedComplex.toF2Complex`、`BasedComplex.betti_succ_eq_finrank_homology`、`F2ChainComplex.toBasedComplex` 接到 `BasedComplex`。环面码、平面码分别桥到 `HGP` 的 `toricCode`、`surfaceCode`；奇数边长的旋转码以 `Codes/Quantum/SurfaceCodes.lean` 的 `rotatedSurfaceCode` 为准，`Codes/Quantum/Rotated.lean` 保留讲义的一般边长写法和加边界校验之前的码。经典码的稳定子码是 `CSSCode.zType`（`Stabilizer/ConcatDecoding.lean`），三比特重复码的稳定子是 `BitFlip3.code`，猫态稳定子是 `Gadget.catStab`，猫态是 `FT.catState`。

**普适性。** 量子比特上 Clifford+T 的稠密性和 Gottesman 定理 6.9（附加门作用于一个量子比特）在 `FT/Universality.lean`、`FT/UniversalityGeneral.lean`；`FT/UniversalityQudit.lean` 是任意维数寄存器上的版本（两能级酉矩阵经受控门生成）。

**容错的三种模型。** 三者陈述在不同的对象上，互不替代〔核〕。
1. 帧级（`FT/FrameGadgets.lean`、`FT/ExRec/*`、`FT/GenericThreshold.lean`）：控件是抽象的泡利帧控件，一个码块，每个分支给出输出帧和故障数；一层的归约由 ECRP、ECCP、GPP、GCP、PPP、PCP、MCP 推出，级联定理把每一层的归约作为假设。
2. 手工布局（`FT/Threshold/Steane*`）：Steane 码上 H 与 CNOT 的一层，物理线路逐个位置写出，一层归约的常数是 138020805（`Steane713.Syndrome.Bare.one_level`）；不迭代。
3. 线路级的塔（`FT/Tower/`）：非自适应 Clifford 线路 `Circ`（Pauli 基的制备与测量、经典输出是整个记录的函数），每个位置的泡利故障带经典关联（`pauliModel`、主干的 `AdvNoise`）。一组控件 `Gadgets`（每种位置一个门片段、一个纠错片段和经典帧规则）给出编码 `Gadgets.compile`，它把线路变成同一类型的线路，所以可以迭代。阈值定理 `Gadgets.toleratesRate_iterate` 和 `Gadgets.totalVariationDistance_out_ideal_le_iterate`（`FT/Tower/Threshold.lean`）对每个良构线路、每一级都成立，在线路层面没有逐级假设；条件只有六条，都是固定片段的性质：`IsWellFormed`、`IsFT`、`IsFrameLogical`、`IsTracked`、`IsLogical`、`IsLogical.SupportedIn`。码距为 3（t = 1）。塔复用主干的 `NoisyCircuit`、`LevelReduces`、`ToleratesRate`。

通用的逐片段判据在 `FT/Tower/{SingleFault,Transversal,Tracking}.lean`、`FT/Tower/Tableau/`、`FT/Tower/Reflect/`（分层见 `docs/tower_layers.md`）。证书结构 `Gadgets.Certificate`（`FT/Tower/Certificate.lean`）把数据与约化后的检查打包，`Gadgets.Certificate.toleratesRate` 给出阈值定理。Steane 码的实例在 `FT/Tower/Steane/`：证书 `Steane.steaneCertificate`，`steane_exRecBound = 607`；`steane_toleratesRate` 即 `steaneCertificate.toleratesRate`，对任意良构线路、任意 `p < 1/183921` 无条件成立。

**Kraus 族的控件模型。** `FT/Gadget/` 在量子信道层面陈述讲义 Part 3 的容错条件：码寄存器 `CodeReg`、控件 `Gadget`（Kraus 族）、`IsFTGate`/`IsFTPrep`/`IsFTMeas`/`IsFTEC`，单位解码器 `UnitaryReg`；一层由 `LevelReduction.ofExRec`、`levelReduces_ofExRec` 给出，Steane 码上一层见 `Steane713.levelReduces`，多个控件串成的编码链见 `FT.EncodedChain.levelReduces`。这是第四种对象：控件是它带 s 个故障时实现的 Kraus 族的集合，条件是作用在 P_r 支撑上的信道等式（讲义 Part 3 §1.2）；故障仍取泡利故障。
