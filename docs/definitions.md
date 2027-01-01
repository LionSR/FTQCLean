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
| `SubsystemCode` | `Stabilizer/CodeFamilies/Subsystem.lean` | 子系统码 |
| `BasedComplex` | `Stabilizer/ProductCodes/Homological.lean` | 带基的链复形 |
| `QCode`、`QCode.Detects`、`QCode.distance` | `Quantum/Code/Basic.lean`、`Quantum/Code/Distance.lean` | 希尔伯特空间的子空间、投影形式的探测、操作性距离 |

子空间的维数由 `StabCode.finrank_codeSpace` 给出（2ᵏ）。

## 3.5 构造

| 名字 | 文件 |
|---|---|
| `CSSCode.hgp`（超图积） | `Stabilizer/ProductCodes/HGP.lean` |
| `CSSCode.bivariateBicycle`、`CSSCode.twoBlockGroupAlgebra` | `Stabilizer/GroupAlgebra/BivariateBicycle.lean` |
| `CSSCode.liftedProduct`、`CSSCode.kasaiApm`（置换提升） | `Stabilizer/GroupAlgebra/PermLift.lean` |
| 表面码、环面码 | `Codes/Quantum/Surface/SurfaceCodes.lean` 及同目录的 `Toric*.lean` |
| 任意有边界的胞腔剖分 | `Codes/Quantum/Surface/BoundedCodes.lean` |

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
| `IsLocalStochastic w p` | `FT/Noise/Models/LocalStochastic.lean` | 对每个位置集 S，P(S ⊆ Φ) ≤ ∏ pᵢ |
| `BadFamily`、`BadFamily.Avoiding` | `FT/Counting/Peierls/BadFamily.lean` | 有限个坏故障集；避开它们 |
| `BadFamily.prob_not_avoiding_le` | 同上 | 不避开的概率不超过权重枚举子 |
| `NoisyCircuit`、`AdvNoise` | `FT/Threshold/Noise/NoisyCircuit.lean` | 每个故障集有一组可能输出的线路；对抗性噪声 |
| `LevelReduces`、`ToleratesRate` | `FT/Threshold/Reduction/LevelReduction.lean`、`FT/Threshold/AccuracyTheorem.lean` | 一级约化；对每个精度都有够高的一级 |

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
| `ComposableFT.FaultTolerant` | `FT/Gadget/ThresholdTheorem.lean` | 避开坏集族时，输出等于理想分布且不放弃（2508.08246v2 命题 5.1） |
| `ComposableFT.FaultTolerant.tv_le` | 同上 | 全变差距离不超过枚举子（同文命题 5.2） |

希尔伯特空间里的门控件（滤波、理想解码器、扩展矩形）在 `FT/Gadget/FTErrorCorrection.lean`、`FT/ExRec/` 和 `FT/Gadget/StabilizerCode/`。
