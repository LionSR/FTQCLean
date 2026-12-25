# FTQCLean：核心定义

本文件列出库的核心定义、所在文件和写法上的决定。完整的陈述以源码为准。小节编号沿用旧的草图文件，因为源码里的文档串引用它们（例如 §3.8、§3.9）；旧草图在 git 历史里（提交 7b992d77 及以前）。来源的定位见 [references.md](references.md)。

表里的路径相对于 `FTQCLean/`。

## 3.1 F₂ 与位压缩矩阵

| 名字 | 文件 | 含义 |
|---|---|---|
| `F2` | `Binary/F2.lean` | `ZMod 2` 的缩写 |
| `PMat`、`PMat.toMatrix` | `Cert/Checker.lean` | 位压缩矩阵（行是自然数）和它代表的矩阵；只在证书检查器里用 |

理论对任意有限指标类型陈述，`Fin n` 和位压缩只出现在证书里。

## 3.2 辛空间、泡利群、Clifford 群

| 名字 | 文件 | 含义 |
|---|---|---|
| `Symp ι K` | `Symplectic/Basic.lean` | `ι ⊕ ι → K`；`Sum.inl` 是 X 部，`Sum.inr` 是 Z 部 |
| `GenPauli`、`Pauli` | `Pauli/Basic.lean`、`Pauli/Qubit.lean` | 带相位的泡利群；`Pauli ι` 是量子比特情形，相位在 ℤ/4 |
| `Clifford ι` | `Clifford/Matrix/Group.lean` | 泡利群在酉群里的正规化子 |
| `CliffordGate`、`CliffordCircuit` | `Clifford/Circuit.lean` | 基本门和门的列表 |
| `Tableau` | `Clifford/Tableau.lean` | Aaronson–Gottesman 表格 |

相位约定：(x, z, k) 表示 iᵏ XˣZᶻ，所以 Y = (1, 1, 1)。

## 3.3 距离问题与解码器

| 名字 | 文件 | 含义 |
|---|---|---|
| `DistProblem` | `FT/Counting/Peierls.lean` | 校验矩阵 `H` 和可观测量矩阵 `L`；`IsLogical f` 指 `H f = 0` 且 `L f ≠ 0` |
| `DistProblem.DistGE` | 同上 | 每个逻辑算符的权重至少为 `d` |
| `DistProblem.adjGraph` | 同上 | 有共同校验的坐标相邻 |
| `Decoder`、`Decoder.IsMinWeight`、`Decoder.IsClusterHalving` | 同上 | 解码器；最小权重；“失败则有一个连通簇至少一半出错” |

码、探测器模型和带擦除的问题都化为 `DistProblem`。阈值定理只要求 `IsClusterHalving`；最小权重解码器满足它。

## 3.4 码

| 名字 | 文件 | 含义 |
|---|---|---|
| `LinearCode K ι` | `Classical/Linear.lean` | `ι → K` 的子空间 |
| `ClassicalCode.minDist` | `Classical/Code.lean` | 最小 Hamming 距离，取值 `ℕ∞` |
| `StabCode`、`StabCode.numLogical`、`StabCode.distance` | `Stabilizer/Basic.lean`、`Stabilizer/Distance.lean` | 稳定子码、k、距离（取值 `ℕ∞`） |
| `CSSCode`、`CSSCode.toStabCode` | `Stabilizer/CSS.lean` | 由 `C_X` 与 `C_Z` 给出的 CSS 码 |
| `SubsystemCode` | `Stabilizer/Subsystem.lean` | 子系统码 |
| `BasedComplex` | `Stabilizer/Homological.lean` | 带基的链复形 |
| `QCode`、`QCode.Detects`、`QCode.distance` | `Quantum/Code/Basic.lean`、`Quantum/Code/Distance.lean` | 希尔伯特空间的子空间、投影形式的探测、操作性距离 |

子空间的维数由 `StabCode.finrank_codeSpace` 给出（2ᵏ）。

## 3.5 构造

| 名字 | 文件 |
|---|---|
| `CSSCode.hgp`（超图积） | `Stabilizer/HGP.lean` |
| `CSSCode.bivariateBicycle`、`CSSCode.twoBlockGroupAlgebra` | `Stabilizer/BivariateBicycle.lean` |
| `CSSCode.liftedProduct`、`CSSCode.kasaiApm`（置换提升） | `Stabilizer/PermLift.lean` |
| 表面码、环面码 | `Codes/Quantum/SurfaceCodes.lean` 及同目录的 `Toric*.lean` |
| 任意有边界的胞腔剖分 | `Codes/Quantum/BoundedSurfaceCodes.lean` |

超图积中 `H_X = (H₁⊗I | I⊗H₂ᵀ)`，`H_Z = (I⊗H₂ | H₁ᵀ⊗I)`。

## 3.6 线路、探测器模型、丢失

| 名字 | 文件 | 含义 |
|---|---|---|
| `StabCircuit` | `Clifford/Circuit.lean` | 自适应的稳定子线路 |
| `FlatCircuit` | `Circuit/Dem.lean` | 门和测量的平坦列表 |
| `DetectorData` | 同上 | 探测器和可观测量，即记录的线性奇偶 |
| `FlatCircuit.dem` | 同上 | 故障位置给出的 `DistProblem` |
| `FlatCircuit.faultMinWt` | 同上 | 不触发探测器而翻转可观测量的故障的最小权重 |
| `LossPattern`、`CliffordCircuit.given` | `Circuit/Loss.lean` | 丢失图样；给定丢失时删去相应的门 |

相同效果的机制不合并，不附加理想的最后一轮。与论文里的线路距离比较时要注明这两点。

## 3.7 计数与噪声

| 名字 | 文件 | 含义 |
|---|---|---|
| `IsLocalStochastic w p` | `FT/Noise/LocalStochastic.lean` | 对每个位置集 S，P(S ⊆ Φ) ≤ ∏ pᵢ |
| `BadFamily`、`BadFamily.Avoiding` | `FT/Counting/BadFamily.lean` | 有限个坏故障集；避开它们 |
| `BadFamily.prob_not_avoiding_le` | 同上 | 不避开的概率不超过权重枚举子 |
| `NoisyCircuit`、`AdvNoise` | `FT/Threshold/NoisyCircuit.lean` | 每个故障集有一组可能输出的线路；对抗性噪声 |
| `LevelReduces`、`ToleratesRate` | `FT/Threshold/LevelReduction.lean`、`FT/Threshold/Threshold.lean` | 一级约化；对每个精度都有够高的一级 |

## 3.8 机器与调度

| 名字 | 文件 | 含义 |
|---|---|---|
| `Machine` | `Machine/Schedule.lean` | 构型、操作、合法性、发出的门、时长 |
| `Schedule`、`Schedule.run` | 同上 | 操作序列及其执行 |
| `Compiles`、`compilesB`、`compilesB_sound` | 同上 | 调度实现线路；可计算的检查和它的可靠性 |
| `AtomArray.Machine` | 同上 | 分区的中性原子阵列 |
| `AtomArray.RydbergConfig` | `Machine/AtomArray.lean` | 一次全局里德堡脉冲的合法构型 |

编译的含义：`Compiles` 成立时，调度与线路给出相同的信道和相同的结局概率（`Compiles.qicCircuit_map_eq`、`Compiles.qicCircuit_outcomeProb_eq`）。

## 3.9 含义定理与可复合的容错

| 名字 | 文件 | 含义 |
|---|---|---|
| `FlatCircuit.dem_sound_comb` | `Circuit/Dem.lean` | 故障对探测器的作用由 `dem` 给出 |
| `FlatCircuit.dem_sound_law` | `Semantics/CircuitBridge.lean` | 带噪线路的探测器分布等于 `dem` 推出的分布 |
| `LossSemantics.loss_conditional_decomposition` | `Semantics/LossSemantics.lean` | 丢失的含义定理：三能级线路的分布是各丢失图样的条件线路的混合 |
| `ComposableFT.FaultTolerant` | `FT/ThresholdTheorem.lean` | 避开坏集族时，输出等于理想分布且不放弃（2508.08246v2 命题 5.1） |
| `ComposableFT.FaultTolerant.tv_le` | 同上 | 全变差距离不超过枚举子（同文命题 5.2） |

希尔伯特空间里的门控件（滤波、理想解码器、扩展矩形）在 `FT/FTErrorCorrection.lean`、`FT/ExRec/` 和 `FT/GeneralCode/`。

## 书本层的模块行

书本层（`docs/architecture.md` §9）中按 Trivedi 讲义和容错塔新加的模块。格式同上：模块（相对 `FTQCLean/`）、记号、内容；出处在各文件的模块文档串里。讲义的勘误与本库的修正见 `docs/paper-gaps/trivedi_*.tex`。

```
Classical/Tanner                 Tanner 码 tannerCode，速率 ≥ 2r_B − 1，距离界（NAT7038 Recap）
Classical/TannerDecoding         比特翻转解码器，并行解码（Recap 定理 5.1）
Classical/Varshamov              Gilbert–Varshamov 的 Varshamov 形式 varshamov、varshamov_clog
Classical/GoodLDPC               tannerCheck；独立校验行；好 LDPC 码 exists_check_tannerCode
Classical/ProductCode            乘积码 productCodeSpan（张成；主干的 LinearCode.productCode 在 Classical/ProductCodes，按行列定义）；NAT7038 HGP 讲义 (2.6)–(2.8)
Codes/Classical/DoubledRepetition, Rate   2m 位码（k = 2，d = m）；重复码与 Hamming 码的速率
Codes/Quantum/Repetition         三比特翻转码：codeword、codewordSpan、encoder、stab（= BitFlip3.code）、多数解码器
Codes/Quantum/ShorStates, ShorLogicals    Shor 码的显式码字、权 9 的逻辑算符
Codes/Quantum/GHZ                GHZ.stab（= Gadget.catStab，catStab_succ_eq_ghzStab）、GHZ.state
Codes/Quantum/HammingFamily      GF(4) 上的量子 Hamming 码族（Part 2 定理 1.8）
Codes/Quantum/CSSExamples        五比特码不是 CSS；Shor 码是相位翻转码与比特翻转码的级联
Codes/Quantum/CSSReindex, ToricLattice, Planar, PlanarHoles, Rotated   格坐标上的环面码、平面码、带洞平面码、旋转码；桥到 HGP 的 toricCode、surfaceCode
ForMathlib/Combinatorics/ExpanderMixing   谱扩张图 IsSpectralExpander，扩张混合引理
ForMathlib/Combinatorics/LeftRightCayley  左右 Cayley 复形（edgesA、edgesB）
Quantum/Code/LocalIndistinguishability    局部不可区分（Part 1 定理 2.10）
Stabilizer/CSSGenerators         StabCode.IsCSS 及其刻画 isCSS_iff
Stabilizer/CSSCorrection         CSS 码分别纠 X、Z 部分（Part 2 定理 2.4），cssCorrection
Stabilizer/CSSLogical            CSS 型逻辑帧 exists_cssLogicalFrame；Hadamard 基码字
Stabilizer/GeneratorsMul         Def 4.6 的乘法形式，isBasis_iff
Stabilizer/OfClassical           CSSCode.zType 上的补充：稳定子 = {Z^h : h ∈ C^⊥}，秩，比特翻转的校验子
Stabilizer/ChainComplex          F2Complex（三项）：同调、上同调、H₁ ≅ 逻辑 Z、乘积复形与 Künneth；桥 BasedComplex.toF2Complex
Stabilizer/ChainComplexGeneral   F2ChainComplex（任意长度）、对偶复形；桥 F2ChainComplex.toBasedComplex
Stabilizer/QuantumExpander, QuantumExpanderDecoder, HGPDecoder, HGPTannerGraph   量子扩张码 [[n² + (n−k)², k², ≥ d]] 及其解码器（HGP 讲义引理 3.1）
Stabilizer/QuantumTanner         量子 Tanner 码是 CSS 码，速率界 (2.2)
Stabilizer/BPT/Correctable, Cleaning, Tradeoff, Lattice   可纠正区域、清洗引理、k ≤ |C|；二维格上 k d² ≤ 5184 w⁴ n、d ≤ w L（0909.5200、0810.1983）
FT/CatState                      猫态 FT.catState（唯一定义；Gadget.catState 是它的特例）
FT/PauliMeasurement              单辅助比特与猫态的泡利测量
FT/TransversalExtras, TransversalV, FiveQubitSyndrome, MagicM   横向 H、横向测量；横向 V（mod 8 的两种情形）；[[5,1,3]] 校验子例；|M⟩ 与 V、ZZ 测量传送
FT/UniversalityQudit             任意维寄存器上受控门与两能级酉矩阵生成酉群
FT/GenericThreshold              另加 tvDist_le_of_pow_ge、exists_level_tvDist_le_and_card_le：所需级数与多对数开销
FT/Threshold/SteaneBareLevel     Steane 一层对裸线路的归约，常数 138020805
FT/Gadget/                       Kraus 族的控件模型：CodeReg、Gadget、IsFTGate、IsFTPrep、IsFTMeas、IsFTEC、UnitaryReg、
                                 LevelReduction.ofExRec、FT.truncBad、levelReduces_ofExRec、FT.EncodedChain、Steane713.levelReduces
FT/Tower/                        线路级的塔（见下）
```

**线路级的塔（`FT/Tower/`，命名空间 `FTQCLean.Tower`）。**

```
Tower/Circuit            Frag（片段：量子比特、按时间排列的位置、每个位置一个基本操作）；Circ（片段加经典输出）；
                         pauliModel（Circ 在带经典关联的泡利故障下的 NoisyCircuit）
Tower/Compile            Gadgets（门片段、纠错片段、帧规则 track、ecTrack、readout）；compile（一层编码）；
                         exRec、exRecBound；decode
Tower/CompileWellFormed  Frag.WellFormed；Gadgets.IsWellFormed；wellFormed_compile
Tower/FrameGadget        Gadgets.IsFT（ECRP/ECCP、逐块 GPP/GCP、PPP/PCP、MCP；Gottesman 定义 10.8–10.18）
Tower/FrameReduction     Gadgets.IsFrameLogical（片段在泡利帧上的逻辑作用）
Tower/EffectiveFrame     Gadgets.IsTracked（经典帧规则的可加性）；有效帧的逐矩形演化
Tower/Noiseless/*        Gadgets.IsLogical（无故障时片段是编码块上的逻辑操作）；IsLogical.SupportedIn；无噪模拟
Tower/BlockFrames, Locality, Rectangles, TruncExRec, Propagation, ZInput, NoiselessSimulation, GadgetTower, Reduction
                         多块的帧、局部性、矩形与截断的扩展矩形、一层的归约 levelReduces_compile_of_frame
Tower/Tower              迭代编码的塔定理 toleratesRate_iterate（对任意 compile）
Tower/Threshold          Gadgets.levelReduces_compile、Gadgets.toleratesRate_iterate、
                         Gadgets.totalVariationDistance_out_ideal_le_iterate：|C₀| p (c p)^(2^l − 1)，c = exRecBound.choose 2
Tower/Certificate        Gadgets.Certificate、Certificate.isFT、Certificate.toleratesRate
Tower/Steane/            Steane 码的实例 Steane.steane 与证书 Steane.steaneCertificate
Tower/{SingleFault,ErrorCorrection,Measurement,Transversal,Tracking}  通用判据：单故障约化、纠错的单故障约化、译码测量、横向控件、追踪规则
Tower/Tableau/           FlatCircuit 上的 tableau 运行、可靠性、探测器、唯一性、因式分解
Tower/Reflect/           可计算镜像
其余进行中的目录          为 IsLogical 写的稳定子模拟（未进根文件）
```
