# FTQCLean：基础文献与出处（架构 v1 的第四份文件）

本文件是主文献、约定和声明来源的对照。它写于代码之前，2026 年 12 月按库里的声明核对过名字。

- 名字后面的 **†** 表示计划中的名字，库里没有这个声明。它的来源定位仍然有效。
- 状态“待补”和“有出处”说的是来源，不说库里是否已经证明；证明的情况见 [roadmap.md](roadmap.md)。
- “文献 n”“文献 n.m”指本文件的节；“路线图”“定义”“§”加数字、“阶段 n”以及“路线图 4 第 n 项”指旧的设计文件，在 git 历史里（提交 7b992d77 及以前）。`docs/paper-gaps/` 里注“待写”的注记没有写。
- 〔核〕在原文或源码里确认过；〔评〕取自二手阅读；〔估〕估计；〔未〕没有核实。文献 2、3 的定位和文献 4 的主出处，除标〔未〕的以外都对照过原文。

## 1. 原则与引用格式

1. **没有脊柱书。** 每个模块（Construct 按构造）各选少数几篇主文献；原文没有读过的来源不做主文献。
2. **钉版本。** 主文献钉到确切的 arXiv 版本，按文件、行号和印出的编号或 TeX 标签定位。版本、许可、期刊信息只取自文献 2。
3. **出处或设计选择。** 每个定义的文档串带一行“出处：”，否则在文献 4 列为设计选择；有来源的定理，假设与所引陈述一致（I6、I11）；所引陈述没有覆盖的情形，库的约定记在 `docs/paper-gaps/`。
4. **约定只定一次**，取自主文献，列在文献 3；别处引用约定只写“文献 3”。
5. **来源的存放。** 论文源码不放进仓库，只给 arXiv 链接。
6. **构建顺序跟着主文献走。** 路线图 2.1 的基础阶段按主文献的节依次实现。

**文档串格式。** 一行“出处：”，多处用分号隔开；库的约定另起一行“约定：”并指向注记：

```lean
/-- 稳定子码：不含 −1 的泡利子群（交换性是定理），给出它的 `n − k` 个生成元。
出处：2007.05992v3 第 2.1 节；0904.2557v1 Thm 5。 -/
```

**状态词。** 有出处：主出处就是定义或陈述所在，括号限定覆盖的部分。设计选择：库自己的定义或写法，来源里没有对应陈述（辅助出处只说明动机）。待补：来源里有、库里还没有草图（文献 5）。本库的陈述：库自己的定理目标，不挂在来源标签下。出处未定：还没有读过可做主文献的来源。只有实例：来源只给逐例。机器卡条目：参数取自机器卡。

## 2. 主文献

大致按层排序（§2.1）；同一来源用到不同的节时每种用法一行。“编号陈述数”不注明的，数的是全文或所引的节。

| 模块 | 主文献（CC BY 4.0 的注明，其余只给链接） | 依循的章节与行号 | 编号陈述数 |
|---|---|---|---|
| ForMathlib/Combinatorics/Walks/ConnectedSetCount（F0） | quant-ph/0703264v2，Aliferis–Gottesman–Preskill，Accuracy threshold for postselected quantum computation | postselection-AGP-rev.tex 1784–1802 行 | 1（引理 5） |
| Binary/Span、Code/Linear、Construct/Small | quant-ph/9512032v2，Calderbank–Shor，Good Quantum Error-Correcting Codes Exist，Phys. Rev. A 54(2), 1098–1106 (1996)；quant-ph/9605021v1，Steane，Simple Quantum Error Correcting Codes | cs-ecc.tex 148–210、304–337 行；main.tex 366–378 行（式 Kk） | 全文 4，行内 0；0 |
| Pauli/Symp、Pauli/Basic | quant-ph/9608006v5，Calderbank–Rains–Shor–Sloane，Quantum Error Correction via Codes over GF(4) | main.tex 326–447 行（第 2 节） | 1（Theorem 1，365–372 行） |
| Pauli/Symp、Pauli/Basic、Code/Stabilizer、含义定理 I、II | 2007.05992v3，Ball–Centelles–Huber，Quantum error-correcting codes and their geometries，Ann. Inst. Henri Poincaré D 10(2), 337–405 (2023) | quantumf.tex 776–1309 行（第 2.1–2.3 节）；659–661 行（Lemma 1.4） | 第 2 节 9 条加 5 例 |
| Pauli/Clifford | 1310.6813v4，Selinger，Generators and relations for n-qubit Clifford operators，LMCS 11(2) (2015) | clifford.tex 200–265 行（第 3 节）、268–364 行、552–822 行（第 5 节） | 9 |
| Pauli/Clifford（二元描述） | quant-ph/0304125v1，Dehaene–De Moor，The Clifford group, stabilizer states, and linear and quadratic operations over GF(2)，报告 ESAT-SCD-03-66 | main.tex 80–349、469–770 行 | 7，用 5 |
| Pauli/Clifford（到辛群的同态与核） | 2307.05810v2，Mastel，The Clifford theory of the n-qubit Clifford group | main.tex 327–419 行 | 用 1（Thm III.6） |
| Pauli/Tableau | quant-ph/0406196v5，Aaronson–Gottesman，Improved Simulation of Stabilizer Circuits，Phys. Rev. A 70, 052328 (2004) | chp6.tex 411–585、1086–1103、1426–1505 行 | 9，用 2；更新规则在正文 |
| MinWeight（码的实例）、Code/CSS、Code/Params | 0903.0566v2，Tillich–Zémor，Quantum LDPC codes with positive rate and minimum distance proportional to n^{1/2}，IEEE Trans. Inf. Theory 60(2), 1193–1202 (2014) | ITv5.tex 262–311 行（式 eq:distance，267 行）、955–957 行 | 17（全文） |
| MinWeight（探测器模型的实例）、`Decoder` | 2303.15933v2，Higgott–Gidney，Sparse Blossom: correcting a million errors per core second with minimum-weight matching，Quantum 9, 1600 (2025)（CC BY 4.0） | main.tex 100–137 行（第 2.1 节） | 0 |
| MinWeight、Circuit/Dem、Semantics/Dem（故障距离、最小权重解码、探测器） | 2401.12017v2，Beverland–Huang–Kliuchnikov，Fault tolerance of stabilizer channels | sec03-ft-defs.tex 86–185 行 | 4，用 1 |
| Code/CSS、Code/Complex | 1512.07081v3，Audoux–Couvreur，On tensor products of CSS Codes | 1.1.ChainComplexes.tex 16–130、199–251 行；1.3.CSSCodes.tex 1–74 行 | 行内约 15 |
| Code/CSS、Code/Complex（证明） | 1802.01520v1，Breuckmann，PhD thesis: Homological Quantum Codes Beyond the Toric Code | thesis_phd.pdf 第 2 章：Def. 2.2–2.5、引理 2.6、式 (2.13)–(2.42)，按印出编号 | 第 2 章 13 |
| Code/Logical | 0904.2557v1，Gottesman，An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation | main.tex 686–732、914–931、1078–1122 行 | 2（Thm 5、Lemma 1） |
| Code/Subsystem | quant-ph/0508131v4，Poulin，Stabilizer Formalism for Operator Quantum Error Correction，Phys. Rev. Lett. 95 230504 (2005) | main.tex 93–116 行 | 0 |
| Code/Graph | 2012.04068v2，Panteleev–Kalachev，Quantum LDPC Codes with Almost Linear Minimum Distance | main.tex 570–581 行 | 不编号 |
| Construct/Repetition、Construct/Surface（参数） | 2607.28795v2，Bhardwaj 等，High-rate qLDPC processors（CC BY 4.0） | main.tex 907–924 行 | 1（Example 1） |
| Construct/HGP | 0903.0566v2；1202.0928v3，Kovalev–Pryadko，Improved quantum hypergraph-product LDPC codes，ISIT 2012, 348–352 | ITv5.tex 504–534、644–692、836–992、1147–1178 行；rott012.tex 195–243、415–469、534–541 行 | 17；5 |
| Construct/Surface | quant-ph/0110143v1，Dennis–Kitaev–Landahl–Preskill，Topological quantum memory；quant-ph/9811052v1，Bravyi–Kitaev，Quantum codes on a lattice with boundary；0903.0566v2 | toric.tex 106–150、182–210 行；bound.tex 137–245 行；ITv5.tex 313–412 行 | 0；0；17 |
| Construct/GroupAlgebra | 2306.16400v1，Lin–Pryadko，Quantum two-block group algebra codes（CC BY 4.0） | q2gc023.tex 203–372、428–815 行 | 行内 6（陈述 1–5、定理 6）；全文 16 |
| Construct/BB、Code/CSS、Code/Params、Catalogue 的 [[144,12,12]] | 2308.07915v2，Bravyi 等，High-threshold and low-overhead fault-tolerant quantum memory，Nature 627, 778-782 (2024) | arXiv_v2.tex 510–546、587–643、666–712 行 | 正文 5（引理 1–4、Def. 1） |
| Construct/LiftedProduct | 2012.04068v2 | main.tex 589–645、733–777、892–921 行 | 1（引理 1）；定义不编号 |
| Construct/PermLift | 2601.08824v4，Kasai，Breaking the Orthogonality Barrier in Quantum LDPC Codes，Quantum 10, 2205 (2026)（CC BY 4.0） | commute_quantum_final.tex 99–247 行 | 4（定理 3.1–3.4） |
| Catalogue 的 [[1152,580,≤12]] | 2604.16209v2，Zhao 等，Towards Ultra-High-Rate Quantum Error Correction with Reconfigurable Atom Arrays | appendix.tex 96–157 行（表 tab:apm-params） | 0 |
| Circuit/Instr、Circuit/Records、`records_sound`† | 2309.08676v1，Kliuchnikov 等，Stabilizer circuit verification | 02-preliminaries-math.tex 160–193 行；04-general-form.tex 33–263 行；05-outcome-complete-stab-sim.tex 8–61 行 | 约 21，用 5 |
| Circuit/Records、Locations、Detector、Dem；`dem_sound_comb` | 2304.05943v2，Delfosse–Paetznick，Spacetime codes of Clifford circuits（CC BY 4.0） | circuit_code.tex 266–340、408–423、684–838、976–996、1406–1449 行 | 19，用 7 |
| Circuit/Locations、Detector、Dem、Extraction | 2407.13826v3，Derks 等，Designing fault-tolerant circuits using detector error models，Quantum 9, 1905 (2025)（CC BY 4.0） | main.tex 140–561、703–790 行 | 22，用 16 |
| Circuit/Loss、Semantics/Loss | 2603.04156v3，Liu 等，Low-Overhead Surface Code with Delayed Atom-Loss Detection via Pauli Envelope | text/2_background.tex 5–114 行；text/4_methods.tex 18–265 行 | 8（一般部分） |
| Circuit/Loss（超校验） | 0904.3556v1，Stace–Barrett–Doherty，Thresholds for topological codes in the presence of loss | LossyToricCode.tex 110–116 行 | 0 |
| Machine/AtomArray | 2306.03487v5，Tan 等，Compiling Quantum Circuits for Dynamically Field-Programmable Neutral Atoms Array Processors，Quantum 8, 1281 (2024)（CC BY 4.0） | main.tex 462–550 行（Impl. 1–11）、706–803 行（附录 D 的约束式） | 11 |
| Machine/AtomArray（区、AOD 数、Raman 与读出） | 2506.20661v1，Bluvstein 等，Architectural mechanisms of a universal fault-tolerant quantum computer；2411.11784v4，Lin–Tan–Cong，Reuse-Aware Compilation for Zoned Quantum Architectures Based on Neutral Atoms（CC BY 4.0）；2312.03982v1，Bluvstein 等，Logical quantum processor based on reconfigurable atom arrays，Nature (2023) | main.tex 76、257–265 行；main.tex 209–286 行；main.tex 59–60、186–212 行 | 0；0；0 |
| Machine/Schedule、Machine/Compiles | 2611.23469v1，Ye 等，QCCDCert: Formally Verified Compilation for QCCD Co-Design | checker.tex 23–60 行；appendix-proof.tex 120–398 行 | 10 |
| Machine（路由，E1） | 2411.05061v1，Constantinides 等，Optimal Routing Protocols for Reconfigurable Atom Arrays | supplement.tex 145–417、646–806 行 | 17 |
| FT/Counting/Peierls/BadFamily、Counting/Enumerator | 2508.08246v2，He–Nguyen–Pattison，Composable Quantum Fault-Tolerance（CC BY 4.0） | main5.tex 198–317 行（第 2 节）、1312–1336 行 | 10 |
| Counting/LocalStochastic | 0904.2557v1 | main.tex 2827–2839 行 | 2（Def. 11、12） |
| FT/Counting/Peierls、Counting/ClusterDecoding | 1310.2984v3，Gottesman，Fault-Tolerant Quantum Computation with Constant Overhead | main.tex 85–117、178–209 行 | 3（Def. 1、引理 2、定理 3） |
| ForQICLean（U6）、Semantics/Encoding | quant-ph/9604034v1，Knill–Laflamme，A Theory of Quantum Error-Correcting Codes，LA-UR 96-1300 | tqecp 620–955 行（第 3 节） | 2（Thm 3.1、3.2） |
| ForQICLean（U2） | quant-ph/9701015v2，Bennett–DiVincenzo–Smolin，Capacities of Quantum Erasure Channels，Phys. Rev. Lett. 78, 3217–3220 (1997) | bds97g.tex 186–191 行 | 0 |
| Semantics/Encoding | quant-ph/9908066v1，Knill–Laflamme–Viola，Theory of Quantum Error Correction for General Noise | main.tex 203–253 行 | 1 |
| Semantics/Encoding、含义定理 II | quant-ph/0508070v2，Ketkar 等，Nonbinary stabilizer codes over finite fields | main.tex 219–438、527–747 行 | 行内 11，用 6（Lemma 8–11、Cor 12、Thm 13） |
| Semantics/Dem | 2506.17181v4，Rodatz–Poór–Kissinger，Fault Tolerance by Construction | sections/02-errors-on-circuits.tex 10–230 行 | 22，用 4 |
| Semantics/FaultTolerant、Semantics/Gadget | 2508.08246v2（CC BY 4.0）；0904.2557v1 | main5.tex 838–1060、1154、1279–1336 行（第 4–5 节）；main.tex 1304–1750、2074–2905 行 | 7；19 |
| Semantics/Loss（三能级） | 2312.14060v1，Gu–Retzker–Kubica，Fault-tolerant quantum architectures based on erasure qubits | dual_Floq_3.tex 99–235、288–347、804–831 行 | 2 |
| Semantics/Noise（成对丢失律） | 2603.24237v2，Perrin–Roger–Pupillo，Correlated Atom Loss as a Resource for Quantum Error Correction（CC BY 4.0） | prx_quantum_version.tex 114–134 行 | 0 |
| Threshold（F2） | 2508.08246v2（CC BY 4.0） | main5.tex 1469–2049 行（第 6 节） | 23（6.1–6.23） |
| Threshold（C1、C3） | 2406.17653v2，Zhou 等，Low-Overhead Transversal Fault Tolerance for Universal Quantum Computation（SI） | proof.tex 98–112、555–990 行 | 12 |
| Threshold（D1） | 1206.0800v2，Fowler，Proof of finite surface code threshold for matching，Phys. Rev. Lett. 109, 180502 (2012) | proof4.tex 72–105 行（式 expsup，103 行） | 0 |
| Resource（账本） | 2211.07629v1，Beverland 等，Assessing requirements to scale to practical quantum advantage（CC BY 4.0） | main.tex 265–347、1438–1462 行 | 0 |
| Resource（代价） | 1808.02892v3，Litinski，A Game of Surface Codes，Quantum 3, 128 (2019)（CC BY 4.0） | parallelproducts.tex 95–117 行 | 0 |
| Resource（时间） | 2308.08648v1，Xu 等，Constant-Overhead Fault-Tolerant Quantum Computation with Reconfigurable Atom Arrays | Main2.tex 1581–1615 行 | 1 |
| Codes/Bosonic/GKPLattice、GKPLevels、GKPDistance、GKPHexagonal、GKPOptimal、GKPSingleMode、GKPClifford、ShiftResistant、Displacement、GKPCodeSpace | quant-ph/0008040v3，Gottesman–Kitaev–Preskill，Encoding a qubit in an oscillator，Phys. Rev. A 64, 012310 (2001) | 第 II、IV、VI、IX 节 | 行内 |
| Codes/Bosonic/GKPLattice、GKPLevels、GKPDistance、GKPStabilizer、GKPQudit、GKPExamples、GKPConcat、GKPMinimaBound、GKPTensor、GKPStandardForm、GKPEquivalence、GKPDualBounds、Displacement | 2109.14645v3，Conrad–Eisert–Arzani，Gottesman-Kitaev-Preskill codes: A lattice perspective，Quantum 6, 648 (2022) | 第 2、3.1、4、5、7.2 节，式 (14)、(29)–(33)、(43)、(50)、(56)、(59)、(65)、(68)、(69)，定理 1–4、6，推论 1、2 | 用式 (33)、(43)、(59) |
| Codes/Bosonic/Fock、Binomial、BinomialDephasing、BinomialGain、BinomialExamples、PhotonLossChannel、SpacedFock、SpacedDephasing、SpacedRotation | 1602.00008v3，Michael 等，New class of quantum error-correcting codes for a bosonic mode，Phys. Rev. X 6, 031006 (2016) | 第 I–III 节，式 (2)–(7)、(12)、(15)，附录 B、D | 用式 (2)、(6)、(7) |
| Codes/Bosonic/SpacedRotation | 1901.08071（版本〔未〕），Grimsmo–Combes–Baragiola，Quantum computing with rotation-symmetric bosonic codes，Phys. Rev. X 10, 011058 (2020) | 旋转对称码的定义（行号〔未〕） | 0 |

Gottesman 的教材草稿、Nielsen–Chuang、经典编码教材（MacWilliams–Sloane 等）只作二手引用，它们的编号没有核对〔未〕。

## 3. 约定

| 约定 | 取自 | 定下的声明 |
|---|---|---|
| 辛坐标 (X \| Z)：唯一载体 `Symp ι := ι ⊕ ι → F2`，`Sum.inl` = X；quant-ph/0304125v1 的 τ（main.tex 95–123 行）Z 部在前，引用时交换两块并计入 Z^z X^x = (−1)^{x·z} X^x Z^z 与 τ₁₁ = iY 的相位 | 2007.05992v3，quantumf.tex 1189–1210 行；quant-ph/0406196v5，chp6.tex 418–436 行（列序）、444–459 行（\|00⟩ 的初始表格） | `Symp`、`StabCode.symp`†、`Tableau`、U1 |
| 辛形式在 F₂ 上不分正负号（式 Eq2，349–356 行）；`phase : ZMod 4`，(x, z, k) = i^k X^x Z^z，Y = (1, 1, 1)（式 Eq1，418–431 行） | quant-ph/9608006v5，main.tex | `Matrix.J`、`Pauli` |
| 权重 = 非恒等的量子比特数 = 辛权重 | 2007.05992v3，quantumf.tex 1258–1269 行，Lemma 2.11 | `PauliString.support`† |
| 稳定子群不含 −1；交换是定理 | 2007.05992v3，quantumf.tex 782–809 行；quant-ph/9608006v5，main.tex 433–438 行 | `StabCode`、`StabCode.commute` |
| 稳定子码距离 = C^{⊥a} ∖ C 的最小辛权重（Thm 2.12 的 k ≠ 0 分句） | 2007.05992v3，quantumf.tex 1277–1281 行 | `StabCode.distProblem`†、含义定理 II |
| k = 0：`distance`、`minWt`† 取 ⊤，是本库的约定（`docs/paper-gaps/stabilizer_distance_k0.tex`，待写）；来源的 k = 0 分句以 S 的非恒等元的最小权重为距离（quantumf.tex 1058–1059、1280–1281 行；quant-ph/9608006v5，main.tex 709–718 行），1058 行也说 k = 0 时按定义一切错误可纠正 | 2007.05992v3；quant-ph/9608006v5 | `StabCode.distance_codeSpace`、含义定理 II |
| `DistProblem` 没有逻辑元时 `minWt = ⊤`，与零码的距离取 ∞ 一致 | 0903.0566v2，ITv5.tex 955–957 行；2306.16400v1，q2gc023.tex 213–215 行 | `DistProblem.minWt`†、`ClassicalCode.minDist` |
| 探测用投影形式 Π E Π = α Π；距离 = 最小的不可探测支撑 | quant-ph/9908066v1，main.tex 203–221 行 | `QCode.Detects`、`QCode.distance` |
| Clifford = 固定标量的泡利群自同构；到酉的桥在 `Semantics/Pauli` | 1310.6813v4，clifford.tex 256–265 行，Prop 3.3 | `Clifford ι` |
| 子系统码取 Poulin 形式：⟨S, i⟩ ≤ G ≤ N(S)，且 G 的中心是 ⟨S, i⟩（[G, L] = 0，规范生成元成对，99 行）；dressed 距离 = N(S) ∖ G 的最小权重 | quant-ph/0508131v4，main.tex 93–116 行 | `SubsystemCode` |
| U6 在错误的线性空间上陈述 | quant-ph/9604034v1，tqecp 745–791 行；0904.2557v1，main.tex 432–484 行，Thm 3 | U6 |
| HX·HZᵀ = 0；HX 的行是 X 型校验（探测 Z 错误） | 1512.07081v3，1.3.CSSCodes.tex 5、61 行；2308.07915v2，arXiv_v2.tex 542–544 行 | `CSSCode`、`CSSCode.comm`† |
| dX = min{\|v\| : v ∈ ker HZ ∖ rowSpace HX}（X 型逻辑算符），dZ 对称；0903.0566v2 的 d_X 按校验矩阵命名，对应这里的 dZ | 2308.07915v2，arXiv_v2.tex 703–712 行；2306.16400v1，q2gc023.tex 355–362 行 | `Params`†、`xProblem`†、`zProblem`† |
| k = n − rk HX − rk HZ = dim H | 2306.16400v1，q2gc023.tex 352–355 行；1802.01520v1 式 (2.41)–(2.42) | `HasParams` |
| LDPC：行权、列权有界，允许冗余行 | 2012.04068v2，main.tex 573 行；1202.0928v3，rott012.tex 207–210 行 | `IsSparse`†、`IsLDPC`† |
| `d i : Cell (i+1) → Cell i`；`css i`：量子比特在 `Cell (i+1)`，HX = `d i`，HZ = `(d (i+1))ᵀ`；复形有限维（1.1.ChainComplexes.tex 31–33 行）；`BasedComplex` 的系数环一般，`css` 只对 F₂ | 1512.07081v3，1.3.CSSCodes.tex 44–53 行 | `BasedComplex`、`BasedComplex.css` |
| 超图积 HX = (H₁⊗I \| I⊗H₂ᵀ)，HZ = (I⊗H₂ \| H₁ᵀ⊗I)，V₁×V₂ 块在前（0903.0566v2，ITv5.tex 1158–1166 行）；表面码 X 型校验在顶点、Z 型在面（quant-ph/0110143v1，toric.tex 106–130 行） | 同左 | HGP、Surface |
| x = S_ℓ⊗I_m，y = I_ℓ⊗S_m，S_ℓ 第 i 行的 1 在第 i+1 列；A、B 是 x、y 的幂之和 | 2308.07915v2，arXiv_v2.tex 510–546 行 | BB |
| F_{x,y} = 1 ⟺ f(x) = y | 2601.08824v4，commute_quantum_final.tex 153–156 行 | PermLift |
| 表格：n 个消稳定子行在前、n 个稳定子行在后，X 块在前，每行一位符号 r，存像 C P C†；r 对应 `Pauli` 的相位 k = 2r + #{j : x_j = z_j = 1}（mod 4），因为 Y = iXZ | quant-ph/0406196v5，chp6.tex 411–462 行 | `Tableau` |
| 表格的符号可取自由结局位的仿射函数（一位符号是常函数的情形），是本库的设计选择；记录是仿射子空间取自 2309.08676v1 定理 4.2 | 2309.08676v1，04-general-form.tex 47–58 行 | `Tableau`、`records`†、`records_sound`† |
| 结局位 b 对应本征值 (−1)^b（circuit_code.tex 279 行）；故障模相位（285–287 行） | 2304.05943v2；2407.13826v3，main.tex 166 行 | `Instr.mpp`†、`records`†、`Locations.Fault`† |
| 探测器是记录的线性奇偶，常数偏置放在参考记录里 | 2407.13826v3，main.tex 205–219 行 | `DetectorData.det`、`r₀` |
| 无噪声时探测器取确定值（140–141、222–225 行；Def. 2.1，143–145 行）；可观测量也须取定值是本库的设计选择，先例是 2103.02202v3 的 `DETECTOR`、`OBSERVABLE_INCLUDE`（anc/stim_src_v1.3/README.md 480–493 行）；Def. 2.10（486–488 行）的可观测量对任意逻辑态定义 | 2407.13826v3，main.tex | `DeterministicCheck` |
| 来源对任意输入态陈述（2304.05943v2，circuit_code.tex 315–316 行；2309.08676v1，02-preliminaries-math.tex 179 行）；记录仿射取定理 4.2，无输入线路上条件分布均匀取问题 5.1（文献 4.3）。本库按稳定子输入表格 `inp` 陈述（`records inp`），由制备前缀归约；注记 `docs/paper-gaps/records_stabilizer_input.tex`（待写） | 2309.08676v1 | `records`†、`records_sound`† |
| `dem` 的三条库约定：权重按位置计（同 2308.07915v2，arXiv_v2.tex 392–393 行；2407.13826v3、2303.15933v2、2506.17181v4 Def. 2.3（sections/02-errors-on-circuits.tex 60–67 行）按机制计，后者在其 Def. 2.4（92–109 行）的噪声下二者一致）；效果相同的机制不合并（2303.15933v2，main.tex 115 行与 2401.12017v2，sec03-ft-defs.tex 129–134 行合并；合并放 `Cert/FaultMinWt`）；不附加理想末轮（2401.12017v2，sec03-ft-defs.tex 19–25 行附加）。与印出的距离比较时注明单位与末轮 | 2407.13826v3，main.tex 403–408 行，Def. 2.9 | `dem`、`faultMinWt`、`DistProblem.Cell`† |
| `Instr`† 没有随机比特指令；随机比特由复位后测 X 得到，只在证明里用 | 2309.08676v1，02-preliminaries-math.tex 188 行 | `Instr`† |
| 局部随机噪声：对每个位置集 S，P(S ⊆ F) ≤ ∏_{i∈S} p_i，速率随位置 | 0904.2557v1 Def. 12（文献 4.4） | `IsLocalStochastic` |
| 速率范围：来源要 p_i < 1（0904.2557v1 Def. 12）或 p_i ∈ (0,1]（2411.03683v2 Def. 2，文献 4.4）；`IsLocalStochastic` 不带，阈值陈述的假设结构带 0 ≤ p 的字段 | 同左 | `Threshold/Statements/` |
| 出故障位置上的作用在来源里任意；`FaultTolerant` 的故障图样只有泡利、读出翻转与丢失，F2、C1 记 Scope restriction（路线图 1；注记 `docs/paper-gaps/fault_pattern_pauli_scope.tex`，待写）；放宽取 2508.08246v2 引理 4.12（main5.tex 1154 行起），以后补 | 0904.2557v1 Def. 12；2508.08246v2，main5.tex 1312–1319 行 | `FaultTolerant`、F2、C1 |
| 独立模型是速率相同的局部随机模型（2827–2829、2837–2839 行）；故障位置是制备、门、等待、测量（Def. 6，2081–2084 行）；t 是码纠正的错误数（1423–1427 行） | 0904.2557v1，main.tex | `productLaw`†、`Locations`†、门控件性质 |
| 准确度用全变差距离；以 L1 距离陈述的来源（quant-ph/0504218v3，threshold_v3.tex 612–636 行）换算时界差因子 2 | 2508.08246v2，main5.tex 1312–1319 行，命题 5.2 | `tvDist` |
| X 避开 F 当且仅当 F 的成员都不含于 X（Def. 2.1，206–212 行）；枚举子取多元形式，p 取常数 x 时就是 W(F; x)（Def. 2.3，220–226 行） | 2508.08246v2，main5.tex | `Avoiding`、`enumerator` |
| ⊞ 是两族之像的并（Def. 2.5），命题 2.6 给出和的等式（265–270 行）；本库在一个载体上以 `Finset` 表示，陈述 `enumerator (F ⊞ G) ≤ enumerator F + enumerator G`（p ≥ 0），两族不交时取等（表示上的设计选择）；⊛ 要求 Ω = Ω₁ ⊔ Ω₂（253 行），`BadFamily.prod` 取 Ω₁ ⊕ Ω₂ | 2508.08246v2，main5.tex 246–275 行 | `BadFamily.sum`、`BadFamily.prod` |
| 放弃子句保留：放弃作为结局 `none`，与理想律的全变差一起计；库里不陈述以不放弃为条件的界（以接受为条件局部随机性不保持） | quant-ph/0703264v2，postselection-AGP-rev.tex 260–295 行；2406.17653v2，proof.tex 877–883 行 | `FaultTolerant`、`FaultTolerant.tv_le` |
| 簇的图：点是量子比特，有校验同时作用于两点就连边，度 ≤ (r−1)c | 1310.2984v3，main.tex 184 行 | `Counting/ClusterDecoding` |
| 失败事件只用包含形式的界；F2、C1 的噪声字段取 `IsLocalStochastic` | 1310.2984v3，main.tex 198–200 行；2406.17653v2，proof.tex 920–924 行 | F2、C1 |
| C1 的噪声：定理 10 的噪声是数据–校验子错误集上的局部随机噪声；线路级与机器级的版本是本库的陈述 | 2406.17653v2，proof.tex 98–106 行 | C1 |
| 合法性 = Impl. 1–10，Impl. 11 进账本；不交叉由最小间距推出，轨迹连续是假设（Impl. 6，503–507 行）；默认只有不相交的对成门（Impl. 10，536–539 行）；移动时长 t = T₀√(D/D₀)（509–510 行） | 2306.03487v5，main.tex 462–550 行 | `AtomArray`、不交叉定理、`PulseRule`†、`accel`† |
| 丢失：碰到丢失原子的两比特门在给定丢失的线路里删去，读出时才发现（2603.04156v3，text/2_background.tex 19–44 行）。2603.24237v2 在一方已丢失时把另一方计为丢失（prx_quantum_version.tex 116 行），本库这时也按门删去，是本库的约定 | 同左 | `CliffordCircuit.given`、`detectedAt` |
| 一个原子至多丢一次；`Q` 在一个丢失周期内标记一个原子，重装载之后的再次丢失不在 v1 的 `LossPattern` 里（设计选择）；当场预示即当层发现并重置 | 2603.04156v3，text/4_methods.tex 18–65 行；2502.20558v3，main.tex 228–230 行 | `lostFrom`、`lossHeralded`† |
| 成对丢失的参数 (p_l, p_c) 与边缘丢失率 (p_l/2)(1 + p_c)，条件是门开始时两个原子都在 | 2603.24237v2，prx_quantum_version.tex 116–119 行 | `lossPair`† |
| 路由代价按步数；换成时间只经每步的最短时长 `tTransfer`† | 2411.05061v1，supplement.tex 155–160 行 | E1 |

## 4. 声明对照

### 4.1 静态稳定子层

| 声明 | 主出处 | 辅助出处 | 状态 |
|---|---|---|---|
| `F2`、`Enum`†、`PMat`、`PMat.mul_sound`、`PMat.toMatrix` | — | — | 设计选择 |
| `Symp ι`、辛形式、辛补 | 2007.05992v3，quantumf.tex 1189–1233、1271–1274 行 | quant-ph/9608006v5，式 Eq2 | 有出处 |
| `Matrix.J` 在 ZMod 2 上的形式 | — | Mathlib〔未〕 | 设计选择（待对照 Mathlib） |
| `Pauli`、群结构 | quant-ph/9608006v5，main.tex 418–431 行 | 2007.05992v3，quantumf.tex 470–483 行 | 有出处；写法是设计选择 |
| U1 | quant-ph/9608006v5，main.tex 418–431 行，式 Eq1 | — | 有出处 |
| `toSymp`、对易判据 | 2007.05992v3，quantumf.tex 1214–1257 行，Lemma 2.9、2.10 | — | 有出处 |
| `PauliString`† | — | — | 设计选择 |
| `Clifford ι` | 1310.6813v4，clifford.tex 232–265 行，Prop 3.1–3.3 | quant-ph/0304125v1，main.tex 177–188 行；2307.05810v2，main.tex 287–326 行 | 有出处；自同构形式是设计选择 |
| 到 `symplecticGroup` 的同态（满，核为泡利共轭） | 2307.05810v2，main.tex 327–419 行，Thm III.6（陈述 327–333 行，满对应 414–418 行） | quant-ph/0304125v1，main.tex 250–311 行，定理 1（theocb）、定理 2（theoQ21），545–711 行，定理 4（theosympdec）；1310.6813v4，clifford.tex 729–794 行，Prop 5.5 | 有出处 |
| `Cliff1`†、`cx`、`cz`、置换 | 1310.6813v4，clifford.tex 47–60、268–364 行（H、S、Z_c 与 swap，Remark 4.1）；`Cliff1`† 的 24 个元素：801–822 行，Cor 5.6（n = 1） | `cx`：quant-ph/0406196v5，chp6.tex 497–508 行 | 有出处 |
| `StabCode` | 2007.05992v3，quantumf.tex 782–797 行 | 0904.2557v1，Thm 5 | 有出处 |
| `StabCode.commute`（定理） | quant-ph/9608006v5，main.tex 433–438 行 | — | 写成定理是设计选择；推导没有印出的陈述 |
| `StabCode.symp`†、`HasDim`† | 2007.05992v3，quantumf.tex 1277–1309 行，Thm 2.12、Lemma 2.13 | — | 有出处；加法形式是设计选择 |
| `StabChecks`†、`toStabCode` | 2007.05992v3，quantumf.tex 785–797 行 | — | 有出处；允许冗余是设计选择 |
| `StabCode.distProblem`† | 2007.05992v3，Thm 2.12 | quant-ph/9608006v5，Theorem 2（702–707 行） | 有出处；L 的索引是设计选择 |
| `normalizer_eq_centralizer`† | quant-ph/9705052v1，Thesis.tex 1030–1040 行 | — | 待补 |
| `toSymp_injOn` | 2007.05992v3，quantumf.tex 800–809、1226–1227 行 | — | 待补 |
| N(S)/S、`LogicalBasis`† | 0904.2557v1，main.tex 1078–1122 行 | quant-ph/9705052v1，Thesis.tex 1690–1806 行 | 有出处；两种表示相等是设计选择 |
| `SubsystemCode`、dressed `DistProblem` | quant-ph/0508131v4，main.tex 93–116 行（中心条件 99 行） | 1008.1029v1，qcodes1.tex 316–363 行 | 有出处 |
| `Encoding`† | quant-ph/9604034v1，tqecp 620–683 行 | — | 有出处；等距矩阵写法是设计选择 |
| `QCode.Detects` | quant-ph/9908066v1，main.tex 209–221 行 | quant-ph/0508070v2，main.tex 377–383 行 | 有出处；Vᴴ A V = z·1 是设计选择 |
| `QCode.distance` | quant-ph/9908066v1，main.tex 203–208 行 | quant-ph/0508070v2，main.tex 416–438 行 | 有出处；取 ℕ∞ 是设计选择 |
| `GenPauli.trace_toMatrix` | 2007.05992v3，quantumf.tex 949–953 行 | — | 待补 |
| `Pauli.span_supportedOperators`† | quant-ph/9608006v5，main.tex 326–332 行 | 1310.6813v4，clifford.tex 238–243 行 | 待补 |
| `StabCode.projector` | 2007.05992v3，quantumf.tex 915–947 行，Lemma 2.3 | quant-ph/0508070v2，Lemma 9（540–558 行） | 待补 |
| 含义定理 I | 2007.05992v3，quantumf.tex 955–978 行，Thm 2.4 | 0904.2557v1，Thm 5 | 有出处 |
| `QCode.detects_iff` | quant-ph/0508070v2，main.tex 621–653 行，Lemma 11（假设 dim Q > 1） | 2007.05992v3，Lemma 2.5（984–1056 行） | 待补 |
| 含义定理 II | 2007.05992v3，Thm 2.12 的 k ≠ 0 分句（1277–1281 行） | quant-ph/0508070v2，Thm 13（700–747 行） | 有出处；k = 0 见文献 3 |
| U6 | quant-ph/9604034v1，tqecp 745–791 行，Thm 3.1、3.2 | 0904.2557v1，main.tex 432–484 行，Thm 3 | 有出处；`confusabilitySpan`† 的名字是设计选择 |

### 4.2 码与构造

| 声明 | 主出处 | 辅助出处 | 状态 |
|---|---|---|---|
| `adjGraph`、`Symm`†、`LinearCode.distProblem`†、Complex 的 Hom、覆盖、cone、`Params`† 的区间、Code/Morphism（`IsFiberwise`†、直和、自同构） | — | — | 设计选择 |
| Binary/Span、`LinearCode`、`minDist`、`ofCheck`、对偶 | quant-ph/9512032v2，cs-ecc.tex 148–194 行 | 0903.0566v2，ITv5.tex 836–862 行 | 有出处；证书格式是设计选择 |
| `IsSparse`†、Tanner 图、`IsLDPC`† | 2012.04068v2，main.tex 570–581 行 | 0903.0566v2，ITv5.tex 295–311 行；2103.06309v2，main.tex 215–216 行 | 有出处；围长、度界是设计选择 |
| `CSSCode`、`toChecks`† | 1512.07081v3，1.3.CSSCodes.tex 1–6 行 | 1802.01520v1 式 (2.19)–(2.22) | 有出处 |
| `xProblem`†、`zProblem`†、`Params`† 的 dX、dZ | 2308.07915v2，arXiv_v2.tex 703–712 行 | 2306.16400v1，q2gc023.tex 335–362 行（式 eq:d-CSS，359 行） | 有出处 |
| `HasParams` | 2306.16400v1，q2gc023.tex 352–355 行 | 1802.01520v1 式 (2.41)–(2.42) | 有出处 |
| `BasedComplex`、`css`、tensor | 1512.07081v3，1.1.ChainComplexes.tex 16–42 行（def:ChainComplex）、199–251 行（张量积 199–205 行）；1.3.CSSCodes.tex 44–74 行（prop:ChainToCSS） | 1802.01520v1 式 (2.41)–(2.42)、表 2.1 | 有出处；ℕ 指标与一般系数环是设计选择 |
| Repetition | 2607.28795v2，main.tex 907–924 行 | 1202.0928v3，rott012.tex 534–541 行；0903.0566v2，ITv5.tex 411–412、491–494 行（圈是重复码的 Tanner 图） | 有出处 |
| Small [[7,1,3]] | quant-ph/9512032v2，cs-ecc.tex 196–210、304–337 行 | quant-ph/9605021v1，main.tex 366–378 行（式 Kk） | 有出处 |
| Small [[4,2,2]] | — | — | 出处未定 |
| HGP | 0903.0566v2，ITv5.tex 504–534 行（Def. 3）、644–692 行（命题 4，644–650 行）、1147–1178 行 | 1202.0928v3，rott012.tex 415–469 行 | 有出处 |
| 转置码、`CSSCode.numLogical_hgp`、`CSSCode.min_minDist_le_distance_hgp` | 0903.0566v2，ITv5.tex 836–862 行（Def. 11）、896–950 行（命题 14，896–900 行）、958–992 行（定理 15，958–979 行） | 1202.0928v3，rott012.tex 441–469 行 | 待补 |
| Surface 无旋转、环面 | quant-ph/0110143v1，toric.tex 106–150、182–210 行 | quant-ph/9811052v1，bound.tex 137–245 行 | 有出处 |
| `Surface.params`† | 2607.28795v2，main.tex 907–924 行 | 0903.0566v2，th:main（958–992 行） | 待补 |
| Surface 旋转 | quant-ph/0703272v1，surfaceVsColor4.tex 520–575 行（d = 5 一例） | 1404.3747v3，surface_paper_v2.tex 256–257 行（d = 3 一例） | 只有实例 |
| Surface XZZX | — | — | 出处未定 |
| GroupAlgebra | 2306.16400v1，q2gc023.tex 428–440、731–788 行 | 2607.28795v2，main.tex 951–1020 行（def:group-ring-and-regular-reps） | 有出处 |
| BB | 2308.07915v2，arXiv_v2.tex 510–546、666–676 行 | 2407.03973v1，bbcodes.tex 3–39 行 | 有出处 |
| LiftedProduct | 2012.04068v2，main.tex 733–777 行 | 2607.28795v2，main.tex 1025–1078 行；2111.03654v2，main.tex 348–410 行 | 有出处 |
| Koszul | — | — | 出处未定（读定一篇来源之前只留名字，没有草图） |
| PermLift | 2601.08824v4，commute_quantum_final.tex 153–247 行 | 2604.16209v2，appendix.tex 21–77 行 | 有出处 |
| 目录 [[144,12,12]] | 2308.07915v2，arXiv_v2.tex 587–643 行（表 table:codes） | — | 有出处（n、k 有证明）；d 是混合整数规划的结果（636 行），X 级 |
| 目录 [[1152,580,≤12]] | 2604.16209v2，appendix.tex 96–157 行 | — | 有出处（只有上界）；H1 不挂在这一来源下（文献 7） |
| `CSSCode.isLogical_xProblem_iff`† | 2308.07915v2，arXiv_v2.tex 703–712 行 | 1802.01520v1 式 (2.30) | 待补 |

### 4.3 线路与探测器误差模型

| 声明 | 主出处 | 辅助出处 | 状态 |
|---|---|---|---|
| `Tableau`、测量更新 | quant-ph/0406196v5，chp6.tex 411–585 行，命题 3（invariant） | 2304.05943v2，circuit_code.tex 760–827 行，引理 1；2309.08676v1，定理 4.2；quant-ph/0304125v1，main.tex 758–770 行（换生成元时的符号，依据 138–157 行的引理） | 有出处；符号取仿射函数是设计选择（文献 3） |
| `DistProblem`、`minWt`† | 0903.0566v2，ITv5.tex 262–271、955–957 行；2303.15933v2，main.tex 107–121 行；2401.12017v2，sec03-ft-defs.tex 136–157 行，Def. III.1 | 2308.07915v2；1802.01520v1 Def. 2.4 | 有出处 |
| `Cell`†、`w`、`wt`、`IsLogical`、`le_minWt_iff`†、`minWt_le_iff`† | — | — | 设计选择 |
| `Decoder` | 2303.15933v2，main.tex 122 行 | — | 有出处（`none` 分支是设计选择） |
| `Corrects`、`IsMinWeight`、`correct_of_wt_add_lt`† | 2401.12017v2，sec03-ft-defs.tex 117–122、175–185 行 | 2506.17181v4，sections/02-errors-on-circuits.tex 217–230 行，命题 2.9 | 有出处 |
| `Instr`†、`StabCircuit`、`Cond`† | 2309.08676v1，02-preliminaries-math.tex 166–183 行，Def. 2.3 | — | 有出处 |
| `oracle`†、`cliffIf`†、`magic`、`idle`、`tick`、`Basis`、`MagicTag`†、`numMeas`、`eraseIdle`†、`Instr.map`†、接受谓词 | — | quant-ph/9807006v1，main.tex 1252–1260 行（`cliffIf`†） | 设计选择 |
| 表格模拟、`records`†、`recordsWith`†、`r₀` | 2309.08676v1，04-general-form.tex 47–58 行，定理 4.2 | 2304.05943v2，circuit_code.tex 684–687 行，定理 1 | 有出处 |
| `ExtractionSchedule`† | 2407.13826v3，main.tex 703–706 行，Def. 4.3 | 同文 782–790 行，Def. 4.5 | 有出处；由 `StabChecks`† 生成是设计选择 |
| `LocClass`† | — | 2108.10457v2，main.tex 328–385 行 | 设计选择（丢失的三类见文献 4.5） |
| `Locations`†、`Mech`†、`Fault`† | 2304.05943v2，circuit_code.tex 322–340 行；2407.13826v3，main.tex 311–313 行，Def. 2.3 | 0904.2557v1，Def. 6 | 有出处 |
| `DetectorData` | 2407.13826v3，main.tex 143–145、228–233、486–488 行，Def. 2.1、2.2、2.10 | 2303.15933v2，main.tex 102–105 行 | 有出处 |
| `DeterministicCheck` | 2304.05943v2，circuit_code.tex 829–835 行，推论 2 | 2407.13826v3，Def. 2.1；2103.02202v3（定位见文献 3） | 有出处；可观测量一项与按输入陈述是设计选择（文献 3） |
| `dem` | 2407.13826v3，main.tex 403–408 行，Def. 2.9 | 2401.12017v2，sec03-ft-defs.tex 136–145 行 | 有出处；三条约定见文献 3 |
| `faultMinWt`；阶梯 B1 | 2401.12017v2，sec03-ft-defs.tex 153–157 行，Def. III.1 | 2308.07915v2，arXiv_v2.tex 392–393 行 | 有出处；检查器是本库的 |
| `dem_sound_comb`；阶梯 A1 前半 | 2304.05943v2，circuit_code.tex 408–423 行，命题 1 | 同文 1406–1449 行，引理 3、4 | 有出处 |
| `Cert/FaultMinWt` | — | 2401.12017v2，sec07-algos.tex〔未〕 | 设计选择 |
| Cert 格式 1–10 的检查器 | — | — | 设计选择 |
| `Tableau.state`† | quant-ph/0406196v5，chp6.tex 331–334、1426–1505 行 | — | 有出处 |
| `StabGate.ev`、`denote`†、`DecodingStrategy`† | — | 2309.08676v1，02-preliminaries-math.tex 197–239 行，Def. 2.4–2.6 | 设计选择 |
| `records_sound`† | 2309.08676v1，04-general-form.tex 47–58 行；05-outcome-complete-stab-sim.tex 11–23、55–61 行 | 2304.05943v2，circuit_code.tex 976–996 行，引理 2 | 有出处；输入的处理见文献 3 |
| 噪声律、`noisyCircuit`†、`detObsLaw`†、`productLaw`†、`dem_sound_law`；阶梯 A1 后半 | — | 2303.15933v2，main.tex 107–116 行；2103.02202v3，anc/stim_src_v1.3/README.md 209–215 行 | 本库的陈述 |
| `IsDetector`† | 2401.12017v2，sec03-ft-defs.tex 86–91 行 | 2103.02202v3，main.tex 744–747 行 | 有出处 |
| `faultDistance`† | 2506.17181v4，sections/02-errors-on-circuits.tex 207–210 行，Def. 2.8 | 2407.13826v3，main.tex 550–552 行，Def. 2.11 | 有出处 |
| `faultDistance = faultMinWt` | — | 2401.12017v2，sec03-ft-defs.tex 141–145 行；2407.13826v3，main.tex 559–561 行，推论 8（探测器完备的前提，222–226 行） | 本库的陈述；要 `IsComplete` |

### 4.4 计数与容错

| 声明 | 主出处 | 辅助出处 | 状态 |
|---|---|---|---|
| `BadFamily`、`Avoiding` | 2508.08246v2，main5.tex 206–212 行，Def. 2.1 | 2411.03632v2，weight-enum-formalism.tex 161–166 行 | 有出处 |
| ⪯（`BadFamily.LE`） | 2508.08246v2，main5.tex 311–317 行，Def. 2.9 | 同文 214–216 行，Def. 2.2 | 待补 |
| `enumerator` | 2508.08246v2，main5.tex 220–226 行，Def. 2.3 | 2411.03683v2，main.tex 551–574 行 | 有出处；多元形式是设计选择 |
| `BadFamily.sum`、`BadFamily.prod` | 2508.08246v2，main5.tex 246–270 行，Def. 2.5、命题 2.6 | — | 有出处；表示见文献 3 |
| `BadFamily.comp` | 2508.08246v2，main5.tex 280–308 行，Def. 2.7、命题 2.8 | 0904.2557v1，main.tex 2840–2861 行，定理 9 | 有出处 |
| `IsLocalStochastic` | 0904.2557v1，main.tex 2834–2836 行，Def. 12 | 2411.03683v2，Def. 2；1310.2984v3，main.tex 112–117 行 | 有出处；不带 p_i < 1（文献 3） |
| `prob_not_avoiding_le` | 2508.08246v2，main5.tex 1320–1324 行 | 同文 229–240 行，例 2.4 | 有出处 |
| Peierls 引擎；F1 | — | 1310.2984v3，main.tex 187–209 行，定理 3；1412.6172v1，bnd015.tex 250–304 行，定理 1–3（定理 2：263–279 行） | 本库的陈述 |
| `Counting/ClusterDecoding`、`clusteringSets`†、`codeType`† | 2508.08246v2，main5.tex 1509–1515、1572–1585 行，Def. 6.4、6.8 | 1310.2984v3，main.tex 196–200 行 | 待补 |
| `Decoder.IsClusterHalving`、`Decoder.IsMinWeight.isClusterHalving` | — | 2406.17653v2，proof.tex 920 行；1310.2984v3，main.tex 198 行 | 设计选择 |
| F0 | quant-ph/0703264v2，postselection-AGP-rev.tex 1784–1802 行，引理 5（t = 1 的论证 1787–1796 行，t 个标记点 1798 行，簇覆盖 1802 行） | 1310.2984v3，引理 2（178–182 行） | 有出处 |
| `clusterCovers`† | 1808.03821v1，main.tex 869–876 行，Def. 22 | quant-ph/0703264v2，1798–1802 行 | 待补 |
| `FaultTolerant` | 2508.08246v2，main5.tex 1288–1294 行，命题 5.1 | 0904.2557v1，main.tex 2582–2585 行，定理 7 | 有出处；放弃子句是设计选择 |
| `FaultTolerant.tv_le`（推论 `FaultTolerant.abortProb_le`）、`tvDist` | 2508.08246v2，main5.tex 1312–1336 行，命题 5.2 | 2406.17653v2，proof.tex 877–883 行 | 有出处；放弃作为结局 `none` 计入全变差是设计选择 |
| `runWith`†、`outLaw`†、`Aborts`†、`abortProb` | — | 2406.17653v2，proof.tex 555–571 行，Def. 5 | 设计选择 |
| U3、U4、U5 | — | — | 设计选择 |
| `Gadget`† | 2508.08246v2，main5.tex 838–875 行，Def. 4.8 | 0904.2557v1，main.tex 1315–1747 行，Def. 1–5 | 有出处 |
| `Gadget.IsFaultTolerant`†（可复合形式） | 2508.08246v2，main5.tex 838–875 行，Def. 4.8 | 同文 888–899 行，命题 4.9；1032–1046 行，定理 4.11 | 待补 |
| `Gadget.IsExact`†、`Threshold/Statements/` 的结构 | — | 0904.2557v1，Def. 4 的 Gate B（1557–1659 行） | 设计选择 |
| F2 | 2508.08246v2，main5.tex 2036–2049 行，定理 6.23 | 1310.2984v3，main.tex 213–216 行，定理 4 | 有出处；擦除部分是本库的陈述 |
| C1、C3 | 2406.17653v2，proof.tex 877–883、979–985 行，定理 10、11 | 同文 784–796 行，引理 8；866–873 行，引理 9 | 有出处；C1 记 Scope restriction（文献 3） |
| D1 | 1206.0800v2，proof4.tex 85–105 行（阈值下界 7.4×10⁻⁴ 经所引的 ε < 14p/5，105 行） | quant-ph/0110143v1，toric.tex 863–971 行 | 有出处 |
| F2′、C2、C4、D2 | — | 2603.04156v3，Def. 1（text/2_background.tex 101–114 行）、Def. 2–4、Lemma 1–3、Thm 1（text/4_methods.tex 70–265 行）；1808.03821v1，main.tex 392 行，Def. 9；2508.08246v2，main5.tex 169 行；2602.20238v2，main.tex 588 行 | 本库的陈述 |

### 4.5 机器、丢失、资源

| 声明 | 主出处 | 辅助出处 | 状态 |
|---|---|---|---|
| `Machine`、`Trace`、`MomentEquiv`、`Op.wait`、`dur`、`Point`、`Compiles` | — | 2611.23469v1 | 设计选择 |
| `Schedule.run`、`compilesB_sound` | 2611.23469v1，checker.tex 23–60 行，Thm 5.1；appendix-proof.tex 189–234 行 | — | 有出处（形状） |
| `slm`†、`minSep`、`accel`†、`rGate2`、`rSafe2`、`pulse`、`allowTransfer`†、`Op.move`、`Op.transfer`†、`Op.rydberg`、不交叉定理 | 2306.03487v5，main.tex 471–539、561–566、706–803 行，Impl. 2–10 | — | 有出处 |
| A2 | — | 2611.23469v1，Thm 5.1 | 本库的陈述；与 Thm 5.1 的差别写进蓝图条目 |
| `Zone`、`Op.measure`、`Op.reinit`†、`Op.reload`† | 2506.20661v1，main.tex 76、257–265 行 | 2312.03982v1，main.tex 59–60 行；2411.11784v4，main.tex 209–286 行 | 有出处；形状待定（文献 7） |
| `nAOD`† | 2411.11784v4，main.tex 239–244 行 | — | 有出处 |
| `rClear2`†、`translationOnly`†、`uniformComb`† | — | 2112.03923v1，main.tex 138 行（来源允许伸缩与平移） | 设计选择 |
| `Op.raman`、`Selector`† | 2312.03982v1，main.tex 190–202 行 | — | 有出处 |
| `tPulse`† 等时长 | 机器卡：2405.15095v2，main.tex 171–201 行；2312.03982v1，main.tex 186–212 行 | — | 机器卡条目 |
| E1 一维下界 | 2411.05061v1，supplement.tex 341–417 行，Thm S1–S3 | — | 有出处；按步数陈述 |
| E1 可实现性 | — | 2405.15095v2，main.tex 342–370 行 | 本库的陈述 |
| `LocClass`† 的三个丢失类别 | 2603.04156v3，text/2_background.tex 5–44 行；2603.24237v2，prx_quantum_version.tex 114–124 行 | 2502.20558v3，main.tex 228–236 行 | 有出处 |
| `LossPattern` | 2603.04156v3，text/4_methods.tex 18–65 行 | — | 有出处；按 `Q` 索引见文献 3 |
| `CliffordCircuit.given` | 2603.04156v3，text/2_background.tex 37–44 行 | — | 有出处 |
| `DetectorData.given`† | 0904.3556v1，LossyToricCode.tex 110–116 行 | 2502.20558v3，main.tex 626–660 行；2506.20661v1，main.tex 320–323 行 | 有出处 |
| `demGiven`†、`Locations.given`†、故障图样类型、丢失权重 1 与泡利权重 2 | — | 2603.04156v3，Def. 3（text/4_methods.tex 131–149 行）、Thm 2（text/5.5_mle_decoder.tex 119–130 行）、Thm 3（178–186 行）、Thm 4（text/6_reweight_matching.tex 77–83 行）、Lemma 10 与 Thm 9（text/appendix/6.6_correlated.tex 12–42 行）；quant-ph/9610042v2，main.tex 224–228 行 | 设计选择；权重只当账本数据 |
| `StabGate`（三能级） | 2312.14060v1，dual_Floq_3.tex 804–831 行 | — | 有出处；门删去取文献 3 的形式 |
| 限制引理、丢失的条件分解 | — | 2603.04156v3，Thm 1（text/4_methods.tex 180–187 行）；2603.24237v2，prx_quantum_version.tex 130–134 行（丢失与计算态的关系） | 设计选择 |
| U2 擦除信道 | quant-ph/9701015v2，bds97g.tex 186–191 行 | quant-ph/9610042v2，main.tex 224–228 行 | 有出处 |
| 账本、居留元 | — | 2211.07629v1，main.tex 1438–1462 行 | 设计选择 |
| 资源陈述 | 1808.02892v3，parallelproducts.tex 95–117 行 | 2308.08648v1，Main2.tex 1581–1615 行 | 有出处 |

## 5. 文献里有、库里还没有的概念

**待补**：文献 4 里状态为待补的各行（名字已定，草图未写），另加下表。

| 名字 | 定位 | 用处 |
|---|---|---|
| `DetectorData.IsComplete`†（探测器张成全部确定的奇偶） | 2407.13826v3，main.tex 222–233 行 | B1；路线图 4 第 26 项 |
| `PauliEnvelope`† | 2603.04156v3，text/4_methods.tex 70–80 行，Def. 2 | 丢失的含义定理、F2′ |
| 成对丢失律 | 2603.24237v2，prx_quantum_version.tex 114–124 行 | `LossPattern` 上的律 |
| 路由数与单步置换类 | 2411.05061v1，supplement.tex 145–352 行，Def. S1–S3、S7 | E1 |
| 事件冲突关系（由 `emit` 的载体导出） | 2611.23469v1，appendix-proof.tex 240–292 行，Def. F.4（def:pf-events） | `Machine/Schedule`；总时长引理放 Resource |

**只登记**：

- 静态层：校验子映射与“每个校验子都出现”（0904.2557v1，main.tex 914–931 行，Lemma 1）；纯码与退化码（2007.05992v3，quantumf.tex 1071–1076 行）；GF(4) 表示（quant-ph/9608006v5，main.tex 666–697 行）；恢复映射（quant-ph/9604034v1，tqecp 674–743 行）；子系统纠错条件（quant-ph/0506069v1，main.tex 127–142 行）；Fix/Stab 对应（quant-ph/0508070v2，main.tex 441–509 行）。
- 码层：相对同调（quant-ph/9811052v1，bound.tex 192–217 行）；对偶复形与上同调（1512.07081v3，1.1.ChainComplexes.tex 72–88 行）；Künneth（同文 206–235 行）；广义自行车码的 k = 2 deg g（1904.02703v3，main.tex 976–990 行）；平衡积（2012.09271v3，sec_balancedproducts.tex 140–171 行）；稳定子码量子最小距离的 NP 完全性（2203.04262v2，IEEE_final.tex 651–684 行）。
- 线路层：故障等价（2506.17181v4，sections/03-fault-equivalence.tex 34–50 行，Def. 3.1）；故障配置的等价（2401.12017v2，sec03-ft-defs.tex 98–104 行）；钩故障（sec04-hooks.tex 14–32 行，Def. IV.1）；合并机制（2303.15933v2，main.tex 115 行）；时空码（2304.05943v2，circuit_code.tex 895–906 行，定理 2）；线路等价（2309.08676v1，02-preliminaries-math.tex 225–239 行）；泡利帧传播（2309.08676v1，10-appendix.tex 994–1053 行，算法 D.1）。
- 计数与容错：理想解码器与 r-滤波、门控件的 EC/Gate/Prep/Meas 性质、扩展矩形、层级约化（0904.2557v1，Def. 1–10、定理 9）；振幅形式的局部噪声（quant-ph/0703230v2，threshold/syntax.tex 46–49 行，Def. 4）；泄漏约化（quant-ph/0511065v5，leak14.tex 555–558 行）；局部随机噪声的封闭性（1904.01502v1，引理 11）；故障路径的容斥（quant-ph/0504218v3，引理 7）；α-渗流（1711.08351v2，定理 17）；表面码计算阈值与常数开销（2508.08246v2，main5.tex 2827–2842 行，定理 7.11；3161–3173 行，定理 7.21）；多尺度聚簇（2602.20238v2，引理 6–7）。
- 机器与丢失：丢失距离（2603.04156v3，text/2_background.tex 101–114 行，Def. 1）；擦除的 Knill–Laflamme 条件；旗位的假阳性与假阴性率（2208.05461v1，erasure_qubit.tex 141–166 行）；里德堡位点几何（2411.11784v4，main.tex 253–262 行）；泄漏约化单元。

## 6. 辅助与背景文献

**静态层**
- quant-ph/9705052v1，Gottesman 学位论文：N(S) = C(S)、标准形。
- quant-ph/0507174v1，Gottesman：操作性距离（main.tex 137–143 行）。
- 1008.1029v1，Bravyi：bare 与 dressed。
- quant-ph/0604161v2，Klappenecker–Sarvepalli：一般规范群的 dressed 距离（main.tex 435–472 行）。
- quant-ph/0506069v1，Nielsen–Poulin：子系统纠错条件。
- quant-ph/0504189v3，Kribs–Laflamme–Poulin–Lesosky：Kraus 族形式的纠错条件。
- 2605.29137v1（CC BY 4.0）：统一措辞，Def. 4.10、Def. 6.1、Thm 3.1。

**码层**
- quant-ph/9707021v1，Kitaev：环面码（anyons.tex 191–228 行）。
- quant-ph/0703272v1，Bombin–Martin-Delgado；1404.3747v3，Tomita–Svore：旋转表面码的实例。
- 2103.06309v2，Breuckmann–Eberhardt：CSS 与复形、LDPC。
- 2607.28795v2：超图积、提升积的统一矩阵写法，非交换系数的展开（main.tex 951–1041 行）。
- 1904.02703v3、2111.03654v2，Panteleev–Kalachev（CC BY 4.0）：广义自行车码、模上的提升积。
- 2407.03973v1，Eberhardt–Steffan（CC BY-NC-SA 4.0）：一般 BB 码。
- 2012.09271v3，Breuckmann–Eberhardt：平衡积。
- 2203.04262v2，Kapshikar–Kundu：量子码最小距离问题的难度。

**线路层**
- 2103.02202v3，Gidney（CC BY 4.0）：探测器、可观测量、泡利帧的用词。
- 0811.0898v2，Van den Nest：仿射支撑与 Gottesman–Knill 的证明。
- quant-ph/9807006v1，Gottesman：以经典位为条件的 Clifford。
- 2108.10457v2，Gidney 等（CC BY 4.0）：具名噪声模型与调度实例。
- 背景：2302.02192v2（稳定子流）、1411.3334v5（线路到码）。

**计数与容错**
- 2411.03683v2，Tamiya–Koashi–Yamasaki：逐位置速率（Def. 2）。
- 2411.03632v2，Nguyen–Pattison：枚举子形式的第二处定位。
- quant-ph/0703230v2，Aliferis 学位论文：层级约化（threshold/threshold.tex 87–96 行，引理 3）与泄漏（threshold/leakage/leakage.tex 228–236 行，定理 6）。
- quant-ph/0504218v3，Aliferis–Gottesman–Preskill：扩展矩形。
- quant-ph/0511065v5，Aliferis–Terhal：局部泄漏故障的阈值（leak14.tex 578–587 行，定理 1；555–558 行，Lemma 2）；以后的主文献候选。
- 1711.08351v2（main.tex 922–951 行，引理 27、推论 28）、1808.03821v1，Fawzi–Grospellier–Leverrier：更紧的连通集计数；两种速率与簇覆盖族。
- 1002.0115v1，Borgs–Chayes–Kahn–Lovász：子树计数（main.tex 353–384 行）。
- 1412.6172v1，Dumer–Kovalev–Pryadko：擦除加泡利的阈值，簇论证；1208.2317v2，Kovalev–Pryadko：擦除阈值与退极化阈值（ft-def26.tex 292–300、337–345 行）。
- 1904.01502v1，Bravyi–Gosset–König–Tomamichel：局部随机噪声的封闭性。
- 2602.20238v2，Yoshida–Lake–Yamasaki：D2 的参照常数。

**机器、丢失、资源**
- 机器卡：2604.25987v1（CZ 的丢失数，main.tex 172 行）；2112.03923v1（不交叉）。2312.03982v1、2506.20661v1 见文献 2。
- 丢失：2502.20558v3（门删去、线路级超校验）；quant-ph/9610042v2（擦除判据）；2201.03540v1、2208.05461v1（当场预示的擦除）。
- 编译与资源：2405.15095v2、2409.07870v2、1905.09749v3、2603.28627v1、2505.15907v1（移动时长，main.tex 144–174 行）；教程 0905.2794v4。

## 7. 未核实与待定

**未核实**：列在路线图 4；另有一项：2508.08246v2 第 3 节（main5.tex 320 行起）的 Def. 3.13–3.15 的编号由 TeX 计数器推出，未全部与排版本对照〔未〕。

**待定**（建议各一行）

| 事项 | 选项与定位 | 建议 |
|---|---|---|
| 丢失原子在二值记录里的结局位 | 均匀随机位（2603.04156v3，text/4_methods.tex 38–44 行；2312.14060v1 附录 A (ii)；2502.20558v3，main.tex 645 行）；0（2506.20661v1，main.tex 787–794 行）；1（2112.03923v1，main.tex 136 行） | 均匀随机位：记录仍是仿射子空间上的均匀分布，`records_sound`† 的形状不变 |
| `Zone` 的形状 | 四个构造子（2506.20661v1，main.tex 76 行）；每类可多个（2411.11784v4，main.tex 266–272 行）；功能区加储备区（2603.28627v1，main.tex 157–188 行） | `Zone` = 类别 × 下标，类别取 2506.20661v1 的四个 |
| 重装载在线路层的写法（路线图 4 第 25 项） | 新指令；或新载体上的 `reset`（2603.04156v3，text/2_background.tex 19–35 行） | 新载体上的 `reset`，`reloadedAt` 指向它 |
| [[1152,580,≤12]] 目录行的下界是否引用另一篇论文的计算 | 只引 2604.16209v2 的上界；或另找印出下界的来源 | 先只引上界；H1 留作本库的研究目标 |
