# FTQCLean：路线图

本文件记录最初定下的定理目标现在到了哪一步，以及接下来做什么。编号（F1、A2、C1……）沿用旧文件，因为源码和讨论里引用它们；旧文件的阶段、日期、规模估计和未核实事项已删去，在 git 历史里（提交 7b992d77 及以前）。

可以认领的任务以 [mission.yaml](../mission.yaml) 为准，逐条清单在 GitHub 的跟踪议题里。未解决的论文缺口见 [open-gaps.md](open-gaps.md)，定理里保留的假设见 [assumptions.md](assumptions.md)。

## 1. 最初的目标


**书本层的现状**（`docs/architecture.md` §9；不是上表的条目，目标与里程碑见 `docs/gottesman_plan.md`、`docs/trivedi_coverage.md`）〔核〕：
- 级联阈值：线路级的塔定理 `Gadgets.toleratesRate_iterate`、`Gadgets.totalVariationDistance_out_ideal_le_iterate`（`FT/Tower/Threshold.lean`，Gottesman 定理 10.4，t = 1）对每个良构线路的每一级成立，只以固定片段的六条性质为条件。Steane 码的具体控件六条全部已证，`Steane.steane_toleratesRate` 是无条件的实例（`p < 1/183921`）。帧级的 `FT/GenericThreshold.lean` 仍以逐级归约为假设，并给出所需级数和多对数开销。
- 普适性：量子比特上 Clifford+T 的稠密性、Gottesman 定理 6.9 在附加门作用于一个量子比特时的情形已证（`FT/Universality.lean`、`FT/UniversalityGeneral.lean`）；附加门是真正的多比特门（如 Toffoli）的情形和 Solovay–Kitaev 未做。任意维数寄存器上两能级酉矩阵经受控门生成酉群在 `FT/UniversalityQudit.lean`。
- BPT：稳定子码、二维、开边界的 k d² ≤ 5184 w⁴ n 和 d ≤ w L 已证（`Stabilizer/BPT/`）。
- QICLean 的复用：见 `docs/qiclean_reuse.md`。

| 编号 | 目标 | 状态 | 定理或缺少的部分 |
|---|---|---|---|
| F0 | 连通集与簇覆盖的计数（quant-ph/0703264v2 引理 5） | 已证 | `card_connectedFinset_subset_le`、`card_clusterCover_le` |
| F1 | 带擦除的 Peierls 界 | 已证 | `AFT.AFTModel.prob_logicalFail_erasure_le` |
| F2 | qLDPC 存储阈值，全变差结论 | 部分 | 任意 LDPC 探测器模型的陈述 `ComposableFT.qicCircuit_decoded_tv_le_of_ldpc`，表面码实例 `ComposableFT.surfaceCode_qicCircuit_decoded_tv_tendsto_zero`。2508.08246v2 定理 6.23 的门控件形式没有做 |
| F2′、C2 | 延迟发现的丢失 | 部分 | 丢失的含义定理 `LossSemantics.loss_conditional_decomposition`；一轮寿命到擦除模型的归约 `LossSemantics.oneRoundLoss_reduces_to_erasureAFT`。一般的提取线路没有做 |
| A1 | 探测器模型的可靠性 | 已证 | `FlatCircuit.dem_sound_comb`、`FlatCircuit.dem_sound_law` |
| A2 | 编译的可靠性 | 已证 | `compilesB_sound`、`Compiles.qicCircuit_outcomeProb_eq` |
| A3 | 检查已发表的实验线路 | 未做 | mission.yaml 的 `ftqc-neutral-atoms` |
| B1、B2 | 线路级故障最小权重的检查器和实例 | 部分 | 检查器 `faultMinWt_eq_of_certs` 和 d = 3 表面码的唯象模型。带相关两比特故障的并行调度和旧文件列的实例没有做 |
| C1、C3 | 横向算法容错（2406.17653v2 定理 10、11） | 有条件 | `AFT.zhou_si_theorem_10` 以有效距离为假设（`AFT.AFTModel` 的字段 `dist_spread`）。表面码存储的实例 `AFT.surfaceCode_aft_threshold` 证明了这一假设；带横向门的算法没有 |
| C4 | 可复合的算法容错 | 未做 | 公开问题，mission.yaml 的 `ftqc-composable-aft` |
| D1 | Fowler 的路径计数和阈值（1206.0800v2） | 已证，常数更好 | `FowlerCircuit.eightStep_tvDist_memoryLaw_le`：1/980；`FowlerCircuit.sixStep_tvDist_memoryLaw_le`：1/760。论文的边错误率 14p/5 对印出的线路不成立，见 `fowler12_line_rates.tex` |
| D2 | 更大的认证阈值 | 进行中 | 已有的最好值是 1/760；模拟给出约 10⁻² |
| E1 | 中性原子的移动 | 已证 | 一维步数 `AtomArray.isIncreasingCover_iff`；二维单步的刻画 `AtomArray.isMonotoneProductMove_iff` |
| G1 | 非 Clifford 门控件 | 部分 | 三线性型判据 `Clifford.transversalCCZ_eq_diagonal_trilinearForm`。2508.10714 的杯积条件和单发工厂没有做 |
| H1 | [[1152,580,≤12]] 的距离下界 | 部分 | 只有 4：`ApmZhao1152.four_le_distance` |

## 2. 计划之外已完成的部分

旧文件把下面几项放在“不在承诺范围内”，现在库里有了：

- 串接码的阈值与多对数开销（Gottesman 第 14 章），塔在随机噪声下的阈值，相干噪声下 Clifford 线路的阈值；
- Aharonov–Ben-Or 的阈值定理（`theorem14`）及其格点版本；
- Knill 的 C4/C6 方案；
- 晶格手术的表面码计算（`SurfaceComputation.universal_surgery_threshold_grown`，带一条假设）；
- 超图积码的常数开销定理（`hgp_constant_overhead_main`）；
- 并查集解码器的正确性（`UnionFind.uf_corrects`）；
- Clifford 群加任一非 Clifford 门的普适性（Gottesman 定理 6.9，`Clifford.dense_specialUnitaryGroup`）；
- Solovay–Kitaev 定理、Eastin–Knill 定理、BB84 的安全性。

## 3. 接下来

按依赖和价值排列。每项写明完成的标准。

1. **AGP 的阈值 2.73×10⁻⁵**（quant-ph/0504218 定理 3）。论文打印的计数 35235 已由 Lean 检查，但它只对一种测量次序成立，不能用于每个门（[agp05_cnot_exrec_order](paper-gaps/agp05_cnot_exrec_order.tex)）。对所有门用同一次序，已证 CSS 线路的 1/38923（`AGP.statDist_le`）。完成：对通用门集证明该定理。
2. **量子 Tanner 码的扩展图**。Cayley 图的存在仍是假设（`QuantumTannerExpanders`；度数 s⁸ ≤ Δ ≤ 2s⁸，λ² ≤ 4Δ）。完成：常数开销定理不再有关于图的假设。
3. **`dist_spread`**。从带横向门的线路证明有效距离，使 C1 不再有条件。
4. **常数开销与工厂**。对一个码块上的隐形传态门，`ConstantOverheadTeleport.teleported_family_factory` 已经证明：每个辅助态由 O(log(N/η)) 次尝试的工厂供给时，N 个门的失败概率不超过 η。`ConstantOverheadTeleport.regRun_eq` 把计算的正确性推广到多码块的寄存器：门作用在任选的几块上，其余码块可以与它们纠缠，前提是每一步都解码成功。`ConstantOverheadProtocol.constant_overhead_teleported` 再把它与带噪声的存储合起来：等待中的码块用上一次隐形传态以来的全部综合征解码，失败概率有界，因此不再需要 `ConstantOverheadCircuit.constant_overhead_with_factories` 的可靠性假设。`ConstantOverheadProtocol.constant_overhead_teleported_output` 再加上最终读出，得到输出分布的定理。`ConstantOverheadProtocol.constant_overhead_circuit_output` 把每一轮综合征提取换成真实的线路（辅助比特、CNOT、泡利错误、测量），并由线路推出原来的错误模型；门的次序要满足 `ExtractionSchedule.IsMeasuringCSS`，深度 2·max(r, c) 时总能做到。对 Clifford 门，`ConstantOverheadProtocol.constant_overhead_clifford_output` 不再假设工厂：工厂是 Steane 塔，输出逐级解码（`STower.exists_factory_ancilla`），工厂与其余部分受同一个局部随机噪声。工厂内每个比特在等待的每一步也有故障时（`idle = true`），码块大小要求 α < 1/3；只有列出的位置有故障时（`idle = false`），要求 α < 1/2。工厂的输出在使用前可以再等 `u` 步，每步都有故障。对 Clifford + `T` 线路，魔术态在塔内蒸馏，`ConstantOverheadProtocol.constant_overhead_word_output` 也不再假设工厂：每一步有 `a` 个可能的门，各有一个工厂，用哪一个可以依赖先前的测量结果，要求 α < 1/2；设计见 [ancilla-factory.md](ancilla-factory.md)。所用的部分：塔内的门可以依赖测量结果，未经蒸馏的魔术态在每一级注入，塔内蒸馏后供任意带输出的 Clifford 线路使用（`DistillTower.Consumer.distilled_out`），多个工厂共用一个噪声时错误的分布律也已证明（`DistillTower.Consumer.isNearLS_distilled`）；任意 Clifford + `T` 线路的辅助态都有这样的工厂（`MagicRealize.exists_factory_word_ancilla`），层数与蒸馏轮数按目标误差选取（`CDist.exists_level`）。对各测量分支求和后得到依赖测量结果的整个线路的输出分布，与理想分布的全变差距离不超过 ε（`ConstantOverheadProtocol.constant_overhead_word_law`），前提是理想计算在每个分支上的分布相同（`AdaptiveRun.HasIdealLaw`）。`ConstantOverheadProtocol.constant_overhead_universal_law` 对 `W` 个逻辑比特上任意的 `H`、`T`、`T†`、CNOT 线路构造出这样的修正门，因此不需要这个前提。初始编码态也由这种工厂逐块制备。`ConstantOverheadProtocol.constant_overhead_universal_timed_law` 是同一定理，但工厂内每个比特在等待的每一步也可以有故障，要求 α < 1/4；依赖测量结果的门与这些结果之间留有超过 270^k 步（k 为级数）的译码时间。门与门之间留有足够的空步供工厂运行，所以比特数的上界在每个时刻都成立。对手可以按计算中较早的测量结果选择各故障处的 Pauli 错误，但故障的位置不依赖测量结果。单个工厂的故障也可以依赖它较早的测量结果（`CDist.wordTower_causal`）。所有工厂与主计算在共同时钟上同时运行时，对手可以按所有部分较早的测量结果选择错误，主定理的界同样成立（`ConstantOverheadProtocol.sum_abs_mean_joint_le`）。这里联合记录的概率按定义是各部分概率的乘积。还没有的：从所有量子比特上的一个线路推出这个乘积形式。
5. **一般 t 的塔**（议题 #166）。现在只有 t = 1 的 Steane 码和 t = 2 的 [[25,1,5]] Bacon–Shor 码。
6. **蒸馏一轮的晶格手术实现**，去掉 `SurfaceComputation.universal_surgery_threshold_grown` 的假设。
7. **对数长度的合成**（Gottesman 定理 15.2）。缺范数方程的解的存在性 `CliffordTExact.NormEquationHyp`，这是数论问题。

## 4. 未定的写法

- 丢失的原子在二值记录里记什么：来源各不相同（均匀随机位、0 或 1），见 [references.md](references.md) 第 7 节。
- `FlatCircuit.faultMinWt` 是组合量；它与希尔伯特空间里故障距离的一般关系还没有定理。
- [[4,2,2]] 码和 XZZX 表面码的主文献没有定。
