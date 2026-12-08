# FTQCLean：定义（未编译草图）

**状态。** 设计文档；Lean 声明还不在仓库里，Lean 片段都是未编译的草图。本文件是全部规范定义，按层分为小节 3.1–3.12（§3 指到这里）。分工、引用写法和标记见 `docs/architecture.md` 开头。

**出处。** 规则见文献 1，约定见文献 3，声明与来源的对照（含全部设计选择）见文献 4。有来源陈述的草图在文档串或紧邻的注释里带“出处：”（短式，版本由文献 2、6 钉住）；没有来源陈述的注明“设计选择”；来源没有覆盖的情形由库的约定补上，记在 `docs/paper-gaps/`。

**缩写。** AFT 指算法容错（2406.17653v2）；HNP 指 He–Nguyen–Pattison（2508.08246v2）。

**草图。** 草图引用的 QICLean 声明（`Circuit`、`GateFamily`、`outcomeProb`、`card_connected_induce_mem_le` 等），签名对照过当前的检出〔核〕。“定义在内核里”的“内核”指只依赖 Mathlib 的下半（§1.1），不是 Lean 的内核；DEM 指 `dem`（叫法见 I4）。

**模块行。** 每小节先列主文献（指向文献 4 的小节），再列模块行：模块（相对 `FTQCLean/`）、记号、内容。◆ = 属于规格环：定义在同名目录的 `Defs.lean`，证明在同目录的其他文件。◇ = 有待补的定义被某条冻结陈述展开后用到，它们随该陈述冻结进规格环（§2.6）。“待补：”之后只有名字和一行意图，签名未定；草图用到而未定义的名字汇总在定义 3.12。ForMathlib、Cert、Catalogue、ForQICLean 的模块行在文末。

## 3.1 Binary

主文献：本层是数据表示，`F2`、`Enum`、`PMat` 是设计选择（文献 4.1）；Binary/Span 的线性代数对照 quant-ph/9512032v2（文献 4.2）。

```
Binary/F2      ◆ F2、Enum
Binary/Packed  ◆ PMat、PMat.toMatrix、PMat.mul_sound；待补：PMat.mul、按位运算、popcount 及其与矩阵运算相等的引理
Binary/Span      待补：秩见证、核的基、对偶见证的数学（证书格式 1、2、4 的可靠性用）
```

```lean
abbrev F2 := ZMod 2
/-- 理论（任意有限指标类型）到数据（位向量）的唯一一扇门。 -/
class Enum (ι : Type) [Fintype ι] where
  equiv : ι ≃ Fin (Fintype.card ι)
/-- 位压缩矩阵：每行一个以 `Nat` 为底的位向量，行放在 `List` 里。 -/
structure PMat (c : ℕ) where
  rows : List (BitVec c)
def PMat.toMatrix … : Matrix ρ γ F2
theorem PMat.mul_sound : (A.mul B).toMatrix = A.toMatrix * B.toMatrix
```

- 理论一律对任意有限指标类型陈述，`Fin n` 只出现在压缩层〔评〕。
- 检查器只用对 `List` 的结构递归折叠：没有良基递归，没有 `Array`/`Vector` 下标，循环里不带证明字段；实例定理用 `decide +kernel` 收尾〔评〕。
- `BitVec` 的运算归约到 `Nat.xor`、`Nat.land`、`Nat.shiftRight`，内核对大自然数的这些运算有 GMP 加速〔未：凭记忆〕；popcount 没有加速，要用大数算术自己写，它是热循环〔评〕。
- 冻结条件：阶段 0 的基准（宽度 144、1152、2304；路线图 2.1）入库后，才冻结 `PMat` 和证书格式（§5.3）。

## 3.2 Pauli

主文献：quant-ph/9608006v5、2007.05992v3、1310.6813v4、quant-ph/0304125v1、2307.05810v2（文献 4.1）；quant-ph/0406196v5（文献 4.3）。

```
Pauli/Symp       待补：Symp ι := ι ⊕ ι → F2（Sum.inl = X 部；库里唯一的辛向量写法，StabCode.symp 与 U1 都用它；约定见文献 3）、辛形式、辛补、辛权重（每个量子比特计一次）、Matrix.J 在 ZMod 2 上等于 [[0,1],[1,0]] 的引理
Pauli/Basic    ◆ Pauli、Group (Pauli ι)；待补：toSymp、对易判据、PauliString（Instr 用的数据表示；配一条与 Pauli 对应的引理，不是第二个泡利类型）
Pauli/Clifford ◇ 待补：Clifford ι（固定标量的泡利群自同构）、它到 symplecticGroup 的同态（在辛商上的作用；满，核是泡利元素的共轭）、Cliff1（24 个单比特 Clifford）、cx、cz、置换的作用
Pauli/Tableau  ◇ 待补：Tableau（布局与符号见下）、测量更新
```

```lean
/-- 唯一的泡利类型：(x, z, k) 表示 i^k X^x Z^z（先 X 后 Z），于是 Y = iXZ 的坐标是 (1, 1, 1)。
    乘法：(x, z, k)(x′, z′, k′) = (x + x′, z + z′, k + k′ + 2·(z·x′))，z·x′ ∈ F₂ 经 a ↦ 2·a.val 进 ZMod 4。定义在内核里。
    出处：quant-ph/9608006v5 式 (2)（Eq1，e = i^λ X(a) Z(b)，表示唯一）。 -/
structure Pauli (ι : Type) where
  x z : ι → F2
  phase : ZMod 4
instance [Fintype ι] : Group (Pauli ι) := …   -- phase := k + k' + 2 * ((∑ i, z i * x' i : ZMod 2).val : ZMod 4)
def Pauli.scalar (k : ZMod 4) : Pauli ι := ⟨0, 0, k⟩   -- i^k；−1 = Pauli.scalar 2
```

- 符号不能写成 F₂ 线性泛函：Bell 对的稳定子里 XX·ZZ = −YY；生成元换基时符号对系数矩阵是二次的（quant-ph/0304125v1 第 5 节的基变换公式）〔核〕。带符号的对象是泡利群的子群，迷向子模只是它的表示。
- 酉矩阵和 `Tableau.state`（`records_sound` 用到，含 `ℂ`）只在 Semantics，归 `Semantics/Pauli`（定义 3.9）。
- Mathlib 的现状：`Matrix.J`、`symplecticGroup` 已有，指标是 `l ⊕ l`〔核〕；没有泡利或稳定子对象〔核〕。
- `Clifford ι` 取固定标量的泡利群自同构（1310.6813v4 Prop 3.1–3.3；quant-ph/0304125v1 以酉正规化子定义；设计选择：这一层不含 `ℂ`，到酉矩阵的桥在 `Semantics/Pauli`）。到 `symplecticGroup` 的同态取 2307.05810v2 Thm III.6；quant-ph/0304125v1 的公式要换块并换相位（文献 3）。`Cliff1`、`cz`、置换取 1310.6813v4，`cx` 与各门对表格的更新取 quant-ph/0406196v5（文献 4.1）。
- `Tableau` 照 quant-ph/0406196v5 命题 3：n 个消稳定子行在前、n 个稳定子行在后，每行 X 块在前、一位符号 r，存像 C P C†，不存原像。行 (x, z, r) 是 `Pauli` 的 (x, z, 2r + #{j : x_j = z_j = 1})（mod 4），因为 Y = iXZ。符号还可以取自由结局位的仿射函数（设计选择；`records` 和 `DeterministicCheck`、`records_sound` 的输入表格要用）；记录对自由结局位是仿射的，见 2309.08676v1 定理 4.2。

## 3.3 MinWeight

主文献：0903.0566v2、2303.15933v2、2401.12017v2（文献 4.3）。

```
MinWeight/DistProblem ◆ DistProblem、wt、IsLogical、minWt、le_minWt_iff、minWt_le_iff；待补：IsSparse r c（H 每行权重 ≤ r、每列权重 ≤ c，允许冗余行；2012.04068v2，文献 3）、adjGraph（邻接图，设计选择）、Symm（对称，设计选择）
MinWeight/Decoder     ◆ Decoder、Corrects、IsMinWeight、IsClusterHalving、IsMinWeight.isClusterHalving、correct_of_wt_add_lt
```

```lean
/-- 库里唯一的最小权重问题。
    出处：0903.0566v2 式 eq:distance；2303.15933v2；2401.12017v2 Def. III.1；dX、dZ 的命名取 2308.07915v2 引理 1 的证明。
    `Cell`、`w` 和 `L` 的索引是设计选择；`minWt = ⊤` 见下。 -/
structure DistProblem (ι : Type) [Fintype ι] where
  Con : Type                      -- 约束：校验或探测器
  Obs : Type                      -- 可观测量
  Cell : Type                     -- 事件：权重按事件计，不按坐标计
  [fc : Fintype Con] [fo : Fintype Obs] [fe : Fintype Cell] [de : DecidableEq Cell]
  H : Matrix Con ι F2
  L : Matrix Obs ι F2
  cell : ι → Cell
  w : Cell → ℕ
def DistProblem.wt (P : DistProblem ι) (f : ι → F2) : ℕ :=
  ∑ c ∈ (Finset.univ.filter (f · ≠ 0)).image P.cell, P.w c
/-- 设计选择。来源写成“核减行空间”（0903.0566v2 式 eq:distance）；`L` 取对面校验矩阵的整个核时两者等价，
    等价引理是 `CSSCode.isLogical_xProblem_iff`。 -/
def DistProblem.IsLogical (P : DistProblem ι) (f : ι → F2) : Prop := P.H *ᵥ f = 0 ∧ P.L *ᵥ f ≠ 0
/-- 没有逻辑元时取 ⊤（零码的最小距离为 ∞：0903.0566v2、2306.16400v1，文献 3）；量子码 k = 0 的情形见文献 3。 -/
noncomputable def DistProblem.minWt (P : DistProblem ι) : ℕ∞ :=
  ⨅ f : {f // P.IsLogical f}, (P.wt f : ℕ∞)
```

- `Cell` 的理由：权重若按坐标求和，非 CSS 码里一个量子比特上的 Y 会算成 2〔评〕。两种取法：稳定子码取“坐标 = 量子比特的 x 位和 z 位，事件 = 量子比特”；线路的 `dem`（定义 3.6）取“坐标 = 机制，事件 = 故障位置”，于是一次两比特相关故障是一个事件。
- 码的可观测量矩阵用对面校验矩阵的整个核索引，不选基；选基的表示另证相等〔评〕：逻辑基不完整会让下界证书不可靠。
- API 是 `le_minWt_iff` 和 `minWt_le_iff`。

```lean
/-- 出处：2303.15933v2（由 s = He 给出 c；成功当且仅当 L(c ⊕ e) = 0）。`none` 是设计选择。 -/
structure Decoder (P : DistProblem ι) where
  decode : (P.Con → F2) → Option (ι → F2)        -- `none` = 带预示的失败
def Decoder.Corrects (dec : Decoder P) (t : ℕ) : Prop :=
  ∀ f, P.wt f ≤ t → ∃ e, dec.decode (P.H *ᵥ f) = some e ∧ P.L *ᵥ e = P.L *ᵥ f
def Decoder.IsMinWeight (dec : Decoder P) : Prop := …
/-- AFT 证明里解码器唯一被用到的性质：`f + 修正` 的每个连通簇里，真实故障按权重至少占一半。
    设计选择；动机：2406.17653v2 SI 定理 10 的证明（“at least ⌈s/2⌉ faults”）、1310.2984v3 定理 3 的证明。 -/
def Decoder.IsClusterHalving (dec : Decoder P) (Γ : SimpleGraph P.Cell) : Prop := …
theorem Decoder.IsMinWeight.isClusterHalving : dec.IsMinWeight → dec.IsClusterHalving Γ
/-- 任何与校验子一致的修正，只要它的权重加上真实故障的权重小于最小逻辑权重，就是对的。
    出处：2401.12017v2 故障距离一节的论证。 -/
theorem correct_of_wt_add_lt (hc : P.H *ᵥ c = P.H *ᵥ f) (hw : P.wt c + P.wt f < P.minWt) :
    P.L *ᵥ c = P.L *ᵥ f
```

- 两个契约加一条引理：纠正权重 t 以内；最小权重（及其簇上的弱化）。`correct_of_wt_add_lt` 对任何解码器的输出成立，但前提含运行时看不到的真实故障权重：它是条件保证，不是运行时证书。
- 库不声称认证 BP、神经网络或 MIP 解码器：对实验里在用的解码器，库给带“常数因子最小性”假设的规格，有可检查证书处才给逐次证书，其余是 X 级。
- `IsClusterHalving` 读自 AFT 的证明〔核〕：最小权重解码、可匹配子图上的匹配（2505.13587，p₀ = 1/(2ze)²〔评〕）或以后的解码器各自只需证这一条。
- 据 2603.22064 的摘要，精确最小权重解码在这个场景里是 NP 难的〔未：只读了摘要〕；来源还假设“快速经典计算”，解码延迟作为具名假设出现。

## 3.4 Code

主文献：quant-ph/9512032v2、0903.0566v2、1802.01520v1、1512.07081v3、2012.04068v2、2308.07915v2（文献 4.2）；quant-ph/9608006v5、2007.05992v3、0904.2557v1、quant-ph/0508131v4（文献 4.1）。

```
Code/Linear       待补：把 LinearCode（ForMathlib/LinearCode/Basic）接到 PMat 和 DistProblem：校验矩阵表示 ofCheck、rowSpace、对偶、LinearCode.distProblem；minDist 等于 distProblem.minWt 的定理
Code/Complex    ◆ BasedComplex、BasedComplex.css；待补：Hom、覆盖、cone、tensor、F2[G] 的展开
Code/CSS        ◆ CSSCode；待补：xProblem、zProblem（xProblem 的 H = HZ，逻辑元是 X 型，minWt 是 dX；zProblem 对称）、isLogical_xProblem_iff（逻辑元 ⟺ ker HZ \ rowSpace HX；2308.07915v2 引理 1 的证明）、toChecks（X 型校验的行落在 Symp 的 inl 部）
Code/Stabilizer ◆ StabCode、StabCode.comm（定理）、StabCode.symp、StabCode.HasDim；待补：StabChecks（生成元族，可冗余）、toStabCode、StabCode.normalizer_eq_centralizer（quant-ph/9705052v1，文献 4.1）、StabCode.toSymp_injOn（S 到 Symp 单射，2007.05992v3 Lemma 2.9）、StabCode.distProblem（坐标 ι ⊕ ι，事件 = 量子比特；H 的行经辛形式取 symp，L 的行由 symp 的辛补全体索引；k = 0 见文献 3）
Code/Logical      待补：N(S)/S、LogicalBasis、选基表示与整核表示相等
Code/Subsystem    待补：SubsystemCode（一个 StabCode 加规范群 G：⟨S, i⟩ ≤ G ≤ N(S)，且 G 的中心是 ⟨S, i⟩；quant-ph/0508131v4）、dressed 的 DistProblem（N(S) ∖ G 在辛商上）；bare 距离不定义
Code/Params     ◆ Params；待补：HasParams（码与一份 Params 相符）
Code/Morphism     待补：直和、自同构、IsFiberwise π（唯一的横向性谓词，部件大小是参数）、诱导的逻辑作用
Code/Graph      ◇ 待补：Tanner 图（定义为 DistProblem 的 adjGraph；0903.0566v2，文献 3）、IsLDPC（定义为对应 DistProblem 的 IsSparse；2012.04068v2，另见 2103.06309v2）、围长、度界
```

```lean
/-- CSS 码：`HX` 的行是 X 型校验（探测 Z 错误），`HZ` 的行是 Z 型校验。
    出处：1512.07081v3 第 1.3 节（HX·ᵗHZ = 0）；2308.07915v2 sec:codedefinition；1802.01520v1 式 (2.19)–(2.22)。 -/
structure CSSCode (ι : Type) [Fintype ι] where
  X Z : Type
  [fx : Fintype X] [fz : Fintype Z]
  HX : Matrix X ι F2
  HZ : Matrix Z ι F2
  comm : HX * HZᵀ = 0
/-- 稳定子码：泡利群里不含 −1 的子群。带符号。交换性是定理 `StabCode.comm`，不是字段。
    出处：2007.05992v3 第 2.1 节的定义；0904.2557v1 Thm 5（thm:stabilizer）的假设。 -/
structure StabCode (ι : Type) [Fintype ι] where
  S : Subgroup (Pauli ι)
  neg_one_notMem : Pauli.scalar 2 ∉ S             -- −1 ∉ S
/-- 反对易的 a、b 给出 a b a⁻¹ b⁻¹ = −1 ∈ S。写成定理而不是字段是设计选择；推导一步（quant-ph/9608006v5 的
    ee′ = ±e′e），没有印出的陈述。 -/
theorem StabCode.comm (C : StabCode ι) : ∀ a ∈ C.S, ∀ b ∈ C.S, a * b = b * a
/-- 参数用表示：S 在 `toSymp` 下的像（F₂ 上的迷向子模）；维数写成加法形式以避免截断减法（设计选择）。
    出处：2007.05992v3 Thm 2.12（stabtheorem）、Lemma 2.13（fullrankus）。 -/
def StabCode.symp (C : StabCode ι) : Submodule F2 (Symp ι)
def StabCode.HasDim (C : StabCode ι) (k : ℕ) : Prop := Module.finrank F2 C.symp + k = Fintype.card ι
/-- 带基的复形：码从复形里取，元校验留在复形里。`d i` 作为线性映射把 `Cell (i + 1)` 映到 `Cell i`（降次）；
    `css i` 的量子比特在 `Cell (i + 1)`，HX = `d i`，HZ = `(d (i + 1))ᵀ`。
    出处：1512.07081v3 def:ChainComplex（有限维）、prop:ChainToCSS；1802.01520v1 式 (2.41)–(2.42)。
    ℕ 指标与不要求交换的系数环是设计选择；有限维取自来源。 -/
structure BasedComplex (R : Type) [Ring R] where
  Cell : ℕ → Type
  [fin : ∀ i, Fintype (Cell i)] [dec : ∀ i, DecidableEq (Cell i)]
  d : (i : ℕ) → Matrix (Cell i) (Cell (i + 1)) R
  sq : ∀ i, d i * d (i + 1) = 0
def BasedComplex.css (C : BasedComplex F2) (i : ℕ) : CSSCode (C.Cell (i + 1))

/-- 参数记录：没有裸的 `d`，只有分别认证的上下界。`dX` 是 X 型逻辑算符的最小权重（ker HZ \ rowSpace HX 上），`dZ` 对称。
    出处：2308.07915v2 引理 1 的证明；2306.16400v1 式 eq:d-CSS。区间写法是设计选择。 -/
structure Params where
  n k : ℕ
  dXlo dXhi dZlo dZhi : ℕ∞
```

- `CSSCode` 就是一对矩阵；复形经 `css` 供给码，元校验留在复形里供单发陈述用。环不要求交换，非交换群代数上的提升积也能写；`css` 只对 F₂ 定义。
- 1802.01520v1 只有 PDF，按印出的定义号、式号引用。
- Mathlib 的 `ChainComplex` 是导出的函子，不是定义；Mathlib 的映射锥是为 ℤ 指标的上链复形写的〔核〕，ℕ 指标要走 `HomotopyCofiber` 或重新编号〔估〕。Künneth 公式这类没有登记消费者的内容不做。
- 码分两层。群层是 `StabCode`（含义定理的对象，子群，不带生成元）；表示层是 `CSSCode` 和 `StabChecks`，由 `StabChecks.toStabCode`、`CSSCode.toChecks` 相连。LDPC 条件、提取调度、证书、AFT 对生成元的条件都对表示层陈述。
- 子系统码取 Poulin 的形式（quant-ph/0508131v4），距离是 dressed 距离。中心条件来自来源对规范群与逻辑群对易、规范生成元成对的要求；没有它，单个量子比特上 G = ⟨i, Z⟩ 就没有子系统结构。G 一般不交换、含 −1，所以不复用 `neg_one_notMem`。现在给定义，不给构造；眼下没有登记的消费者（路线图 4 第 30 项）。
- `Params` 的区间对应证书的等级〔核〕：大码的 n、k、CSS 条件和 d 的上界可以是 K 级（[[1152,580,≤12]] 的 k = 580，两个秩都是 286），内核外算出的下界是 X 级账本行，本库的传递或分块证书完成后升级（§5）；两个目录码的逐项等级见路线图 2.1 阶段 1b 的出口，[[1152,580,≤12]] 下界的出处见路线图 4 第 37 项。

## 3.5 Construct

主文献按构造各选，篇数上限也按构造计（文献 4.2）：2607.28795v2、0903.0566v2、1202.0928v3；Small 取 quant-ph/9512032v2、quant-ph/9605021v1；quant-ph/0110143v1、quant-ph/9811052v1、2306.16400v1、2308.07915v2、2012.04068v2、2601.08824v4、2604.16209v2，各自用在下表引到它的行；Koszul 未定。

```
Construct/   Repetition、Small、HGP、Surface、GroupAlgebra、BB、LiftedProduct、Koszul、PermLift
```

构造子各证一次：对易性对整族证明，实例不重证。消费者一列的编号见路线图 1（阶梯）和路线图 2.1（阶段）。

| 模块 | 内容 | 消费者 |
|---|---|---|
| Repetition | 重复码的校验矩阵：开链取 (L−1)×L 的相邻对矩阵（2607.28795v2 Example 1），环取 L×L 循环矩阵（0903.0566v2：环面图是两个圈之积，圈是重复码的 Tanner 图） | Surface（经 HGP） |
| Small | [[4,2,2]]、[[7,1,3]]；A3 的其余小码等路线图 4 第 23 项核实后再列 | 阶段 1a 的目录条目；A3 |
| HGP | 超图积：对两个校验矩阵用 Kronecker 积定义， HX = (H₁⊗I \| I⊗H₂ᵀ)、HZ = (I⊗H₂ \| H₁ᵀ⊗I)，量子比特 V₁×V₂ 在前（0903.0566v2 Def. 3）；对易性见命题 4；实例的 k 逐例用秩证书，不用 Künneth；待补：转置码、HGP.dim_eq（命题 14）、HGP.minWt_ge（定理 15）；与 `BasedComplex` 张量积相等的引理等 `Code/Complex` 的 tensor 有了再补 | Surface；C1、D1 的族参数 |
| Surface | 无旋转的表面码：两个 (L−1)×L 重复码的超图积，[[L²+(L−1)²,1,L]]（2607.28795v2 Example 1〔核〕；n、k 与 quant-ph/0110143v1 一致），d 由 0903.0566v2 定理 15 得出；待补：Surface.params；旋转的与 XZZX 的经 `StabChecks`，逐例；环面码（quant-ph/0110143v1；0903.0566v2） | 无旋转：阶段 1a、2 的实例，C1，D1；旋转与 XZZX：A3；环面：目录 |
| GroupAlgebra | 群代数码，对易性对整族证一次；有出处的是两块群代数码：A = L(a)、B = R(b)，HX = (A \| B)，HZ = (Bᵀ \| Aᵀ)（2306.16400v1 的 2BGA 码，取 F₂） | BB |
| BB | 双变量自行车码：x = S_ℓ⊗I_m、y = I_ℓ⊗S_m，A、B 由 x、y 的幂相加，HX = (A \| B)，HZ = (Bᵀ \| Aᵀ)（2308.07915v2 sec:codedefinition）；k = 2 dim(ker A ∩ ker B)（引理 1，lem:kd） | [[144,12,12]]；B2 的离子线路 |
| LiftedProduct | 提升积 LP(A,B)：HX = (A⊗I \| I⊗B)，HZ = (I⊗B* \| A*⊗I)，A、B 的元素两两可交换（2012.04068v2 eq:lp-ansatz、eq:temp-cond） | 目录 |
| Koszul | 三循环、四循环码；来源待定〔未〕，规格在读定一篇来源之后写 | B2、G1 |
| PermLift | 仿射置换矩阵对原模图的提升（广义 Hagiwara–Imai 码）：父矩阵与置换矩阵约定 F_{x,y} = 1 ⟺ f(x) = y 取 2601.08824v4，整族对易性是它的定理 3.1（thm:active-orthogonality）；2604.16209v2 的实例取 J = 3、L = 12（表 tab:apm-params） | 目录里 [[1152,580,≤12]] 一行；B2 的码率 1/2 小码；目录 v0；H1 |

- PermLift 在阶段 6 之前要有。构造子完成之前，它的实例先以显式校验矩阵进目录，CSS 条件由证书格式 3 检查。
- 留到以后：奇素数维泡利、Floquet 码、颜色码族、级联码、渐近好码理论、Künneth、量子重量枚举子、Singleton 与 Eastin–Knill 一类的界、希尔伯特空间上 Clifford 正规化子的一般理论（`Semantics/Pauli` 只陈述 1310.6813v4 Prop 3.3 的对应）、手术与码形变、杯积与三线性型（等 G1；模块到 G1 开工时再定）、子系统码的构造。

## 3.6 Circuit

主文献：2309.08676v1、2304.05943v2、2407.13826v3（文献 4.3）；丢失部分 2603.04156v3、0904.3556v1、2603.24237v2（文献 4.5）。

```
Circuit/Instr      ◆ Instr、StabCircuit；待补：Basis、Cond、MagicTag、numMeas、eraseIdle、Instr.map
Circuit/Strategy   ◆ DecodingStrategy
Circuit/Records    ◇ 待补：表格模拟、records（类型见下）、recordsWith、r₀、接受谓词
Circuit/Extraction ◇ 待补：ExtractionSchedule（由 StabChecks 生成提取线路）、存储实验
Circuit/Locations  ◆ LocClass、Locations、Locations.Mech；待补：Locations.Fault
Circuit/Detector   ◆ DetectorData、DetectorData.DeterministicCheck；待补：DeterministicCheck 的可判定检查器及可靠性、DetectorData.IsComplete（2407.13826v3 Def. 2.2 一节；B1 的上界和路线图 4 第 26 项用）
Circuit/Dem        ◆ dem、faultMinWt、dem_sound_comb
Circuit/Loss       ◆ LossPattern、StabCircuit.given、DetectorData.given、demGiven；待补：Locations.given、PauliEnvelope、带丢失权重的最小权重、故障图样的类型（定义 3.9 的 `e`，见定义 3.12）
```

```lean
/-- 平坦线路的指令。出处：2309.08676v1 Def. 2.3（c1、cx、cz、mpp、pauliIf；
    reset 是测量加条件泡利）。`oracle`、`cliffIf`、`magic`、`idle`、`tick` 是设计选择。 -/
inductive Instr (Q : Type)
  | c1 (g : Cliff1) (q : Q)                       -- 24 个单比特 Clifford
  | cx (c t : Q) | cz (a b : Q)
  | mpp (P : PauliString Q)                       -- 泡利乘积测量；向记录追加一位结局（b ↔ 本征值 (−1)^b）和一位丢失标志
  | reset (b : Basis) (q : Q)                     -- 向记录追加一位（复位前的测量结局），与 StabGate.reset 的结局一致
  | oracle (slot : ℕ)                             -- 向经典寄存器追加一位：解码器对此前记录的输出
  | pauliIf (c : Cond) (P : PauliString Q)        -- 条件是记录位与经典位的奇偶
  | cliffIf (c : Cond) (g : Cliff1) (q : Q)       -- Clifford 前馈；出了线性 DEM 片段
  | magic (tag : MagicTag) (q : Q)                -- 不透明的非稳定子输入
  | idle (q : Q) (ns : ℕ) | tick
abbrev StabCircuit (Q : Type) := List (Instr Q)
/-- 解码策略：每个经典槽位是此前记录的任意函数；`none` 是带预示的放弃。设计选择。 -/
structure DecodingStrategy (c : StabCircuit Q) where
  out : (slot : ℕ) → (Fin c.numMeas → F2) → Option F2
```

- 来源（AFT 的 SI Def. 1）允许魔术态输入和以解码结果为条件的 Clifford 操作，只以记录位奇偶为条件不够〔评〕。
- 线路平坦、记录长度固定；解码器经 `oracle` 槽位进入，条件操作读槽位。“结构随结局变化”只以条件操作出现；带预示的放弃是解码器返回 `none`。有界重试的工厂靠展开；不定长协议不在 v1 内。
- 丢失标志是单独一位，不把三值结局（0、1、丢失）当比特去异或〔评〕。
- Circuit 层的语义是表格模拟：没有 `cliffIf`、`magic`，且 `pauliIf` 只读记录位的无噪声线路从稳定子输入出发，测量记录是仿射子空间上的均匀分布（`records : AffineSubspace F2 (Fin c.numMeas → F2)`），概率直到故障分布才出现。出处：2309.08676v1 定理 4.2（v = v₀ + M o）；2304.05943v2 定理 1。

```lean
inductive LocClass | gate1 | gate2 | idle | move | transfer | meas | reset
  | lossHeralded | lossDelayed | lossPair        -- 丢失的三类：当场预示、延迟发现、两比特门上成对
-- 出处：当场预示 2502.20558v3；延迟发现 2603.04156v3 的背景一节；成对 2603.24237v2 第 II.B 节（文献 4.5）。
/-- 故障位置。出故障的位置上发生哪个泡利，由对手决定。
    出处：2304.05943v2 的线路故障一节；2407.13826v3 Def. 2.3。 -/
structure Locations (c : StabCircuit Q) where
  Loc : Type
  [fin : Fintype Loc] [dec : DecidableEq Loc]
  cls   : Loc → LocClass
  supp  : Loc → Finset Q                         -- 该位置能弄坏的量子比特
  flips : Loc → Finset (Fin c.numMeas)           -- 该位置能翻转的记录位
/-- 机制 = 位置 + 该位置上的一个具体故障；DEM 的坐标。具体故障模相位（2304.05943v2）；
    权重按位置计（2308.07915v2；文献 3）。 -/
abbrev Locations.Mech (Λ : Locations c) := Σ l : Λ.Loc, Λ.Fault l
```

- 噪声是局部随机模型（0904.2557v1 Def. 12；按位置类别给速率见 1310.2984v3）〔核〕：“出故障的位置集合 + 各位置上的故障”上的分布，只要求位置集合的边缘分布满足 `IsLocalStochastic`（定义 3.7）。速率按类别给：门、空闲、移动、转移、测量各一个，丢失三类各一个。
- 丢失的三类位置只给丢失图样的分布定速率，不进 `Mech`，不是 `dem` 的坐标。
- 现象学噪声和线路级噪声是同一定义的两种位置结构。独立机制模型（Stim 的那种；2303.15933v2）是特例，只在 `dem_sound_law`（定义 3.9）里用。

```lean
/-- 出处：2407.13826v3 Def. 2.1、2.2、2.10。`det` 是线性的，来源的常数偏置 bᵢ 放在 `r₀` 里。 -/
structure DetectorData (c : StabCircuit Q) where
  D : Type
  O : Type
  [fd : Fintype D] [fo : Fintype O]
  det : Matrix D (Fin c.numMeas) F2
  obs : Matrix O (Fin c.numMeas) F2
/-- 探测器与可观测量在无噪声时都取确定值。探测器一项：2304.05943v2 推论 2（结局码的对偶向量）、2407.13826v3 Def. 2.1。
    可观测量也须确定是设计选择，先例：2103.02202v3 的 Stim 说明里 `OBSERVABLE_INCLUDE` 与 `DETECTOR` 同样对待。
    按输入陈述是设计选择。 -/
def DetectorData.DeterministicCheck (δ : DetectorData c) (inp : Tableau Q) : Prop :=
  ∀ r ∈ c.records inp, ∀ r' ∈ c.records inp,
    δ.det *ᵥ r = δ.det *ᵥ r' ∧ δ.obs *ᵥ r = δ.obs *ᵥ r'
/-- 机制矩阵：泡利故障与读出翻转在机制上给出的最小权重问题，事件 = 位置。
    `dem_sound_law` 证出之后才称探测器误差模型（I4）。出处：2407.13826v3 Def. 2.9（H = DΩ）；
    2401.12017v2 故障距离一节。本库的约定：不合并效果相同的机制，不附加理想末轮，权重按位置计。 -/
def dem (c : StabCircuit Q) (δ : DetectorData c) (Λ : Locations c) : DistProblem Λ.Mech
noncomputable def faultMinWt (c δ Λ) : ℕ∞ := (dem c δ Λ).minWt
-- 出处：2401.12017v2 Def. III.1；2407.13826v3 Def. 2.11。Def. III.1 带理想末轮，本库不带（文献 3）。

-- 可靠性证两次，都只对泡利故障和读出翻转陈述。组合层（Circuit）：
-- 出处：2304.05943v2 命题 1（prop:fault_effects）、引理 3、4。
theorem dem_sound_comb : ∀ f : Finset Λ.Mech, ∀ r ∈ c.recordsWith f inp,
    δ.det *ᵥ (r - r₀) = (dem c δ Λ).H *ᵥ indicator f ∧
    δ.obs *ᵥ (r - r₀) = (dem c δ Λ).L *ᵥ indicator f
```

- 可靠性的第二次证明（分布层的 `dem_sound_law`）在 Semantics，草图见定义 3.9。
- `dem` 的压缩形式及其与 `dem` 相等的引理归 `Cert/FaultMinWt`，不在这一层。Cert 层（证书检查器，§5.3）紧接 Circuit，它的模块行见文末。

**丢失。** 丢失的原子让后续的门不发生，受影响的校验合并成超校验，效果不是固定探测器翻转的异或〔评〕。所以丢失不是 `Mech` 里的机制，而是索引一族条件模型：

```lean
/-- 丢失图样：每个原子从哪个位置起不在了（`none` = 没丢）、哪一次读出发现了它（当场预示时就是丢失的那一步）、
    以及它在哪一步被重新装载。`Q` 在一个丢失周期内标记一个原子；重新装载后再次丢失不在 v1 里（设计选择）。
    出处：2603.04156v3（一个原子至多丢一次，丢失的原子只由新原子替换）；`reloadedAt`：2506.20661v1。 -/
structure LossPattern (c : StabCircuit Q) where
  lostFrom   : Q → Option (Fin (c.length + 1))
  detectedAt : Q → Option (Fin (c.length + 1))
  reloadedAt : Q → Option (Fin (c.length + 1))
def StabCircuit.given (c : StabCircuit Q) (ℓ : LossPattern c) : StabCircuit Q     -- 丢失原子上的后续门删去，碰到丢失原子的两比特门整个删去（本库的约定，同 2603.04156v3）
def DetectorData.given (δ : DetectorData c) (ℓ : LossPattern c) : DetectorData (c.given ℓ)   -- 超校验（0904.3556v1）
def demGiven (c δ Λ) (ℓ : LossPattern c) := dem (c.given ℓ) (δ.given ℓ) (Λ.given ℓ)
```

- 陈述是“对每个丢失图样，条件模型可靠”；超校验取自 0904.3556v1（码容量情形），线路级的门删去写法取自 2502.20558v3，实验里的用法见 2506.20661v1〔核〕。
- 带丢失的线路级最小权重是“对丢失图样与泡利故障联合取最小，泡利事件权重 2，丢失事件权重 1”（设计选择）。对码，它对应擦除判据：纠 t 个错误的码纠 2t 个擦除（quant-ph/9610042v2）〔核〕。对延迟发现的丢失，n_l + 2n_p < d 是 2603.04156v3 的 Thm 2，假设是 Mid-SWAP 提取的表面码、Envelope-MLE 解码器、p → 0〔核〕；别的线路上没有来源陈述。
- 丢失有三种，速率和相关结构各不相同：当场预示的、延迟发现的、CZ 上部分成对相关的。2026 年那台机器的门基准（2604.25987v1）里，每原子每门丢失 0.054(2)%，超过 CZ 总丢失误差 0.087(5)% 的一半〔核〕。成对丢失取 2603.24237v2 第 II.B 节的 (p_l, p_c)，单原子边缘丢失率 (p_l/2)(1 + p_c)〔核〕；此律设门开始时两原子都在，已丢失一方时按门删去（本库的约定，同 2603.04156v3）。若把 0.087(5)% 读作 p_l、0.054(2)% 读作边缘丢失率，则 p_c ≈ 0.24，丢掉的原子里约四成有同伴一起丢〔估〕；读法是机器卡条目（路线图 4 第 47 项）。
- 三种从第一次提交起就在规格里：`detectedAt` 等于丢失那一步是当场预示，晚于它是延迟发现，生命周期到 `detectedAt` 为止，`reloadedAt` 对应机器语言的 `reload`；成对丢失是两比特门位置上的一个故障事件（`lossPair`），同时给两个原子的 `lostFrom` 赋值。
- 只有“独立、当场预示”一种的模型对这台机器是错的；这种错内核查不出，靠机器卡条目的出处来防（§5）。泄漏是另一类故障，以后再加，主文献候选 quant-ph/0511065v5（文献 6）。

**后选择。** 记录上加一个接受谓词；条件逻辑错误的陈述必须连同接受概率一起给出。统计区间在评估器里算，不进 Lean。实验里的接受率从 74% 到 0.24% 不等〔未：来自摘要〕。

## 3.7 Counting

主文献：2508.08246v2、0904.2557v1、1310.2984v3、quant-ph/0703264v2（文献 4.4）。

```
Counting/BadFamily       ◆ BadFamily、Avoiding、sum、prod、comp；待补：BadFamily.LE（⪯，2508.08246v2 Def. 2.9，基于 Def. 2.2）
Counting/Enumerator      ◆ enumerator
Counting/LocalStochastic ◆ IsLocalStochastic、prob_not_avoiding_le
Counting/Peierls           Peierls 引擎（增长常数为假设）、带擦除的版本（F1）
Counting/ClusterDecoding   待补：由 IsClusterHalving 把解码失败归入“没有避开坏集族”；clusteringSets（𝒞_(d,t)，2508.08246v2 Def. 6.4）；codeType（𝓑_c，同文 Def. 6.8）
```

```lean
/-- 坏集族：位置集的有限族。出处：2508.08246v2 Def. 2.1。 -/
abbrev BadFamily (Ω : Type*) := Finset (Finset Ω)
/-- 出处：2508.08246v2 Def. 2.1。 -/
def Avoiding (F : BadFamily Ω) (X : Finset Ω) : Prop := ∀ f ∈ F, ¬ f ⊆ X
/-- 多元权重枚举子；p 取常数 x 时即 W(F; x)。出处：2508.08246v2 Def. 2.3。 -/
def enumerator (F : BadFamily Ω) (p : Ω → ℝ) : ℝ := ∑ f ∈ F, ∏ i ∈ f, p i
/-- 出处：2508.08246v2 Def. 2.5。两族作为有限族的并；枚举子陈述为
    enumerator (F ⊞ G) ≤ enumerator F + enumerator G（p ≥ 0）（设计选择，见下文）。 -/
def BadFamily.sum  …   -- ⊞
/-- 出处：2508.08246v2 Def. 2.5；来源的 ⊛ 取在不交并 Ω₁ ⊔ Ω₂ 上，所以载体是 `Ω₁ ⊕ Ω₂`。 -/
def BadFamily.prod : BadFamily Ω₁ → BadFamily Ω₂ → BadFamily (Ω₁ ⊕ Ω₂)   -- ⊛
/-- 出处：2508.08246v2 Def. 2.7。 -/
def BadFamily.comp …   -- •
/-- 出处：0904.2557v1 Def. 12；来源另要 p_i < 1，本库不要（设计选择，见下文）。 -/
def IsLocalStochastic (μ : PMF (Finset Ω)) (p : Ω → ℝ) : Prop :=
  ∀ S : Finset Ω, (μ.toOuterMeasure {x | S ⊆ x}).toReal ≤ ∏ i ∈ S, p i
/-- 出处：2508.08246v2 命题 5.2 证明的第一式。 -/
theorem prob_not_avoiding_le (h : IsLocalStochastic μ p) (F : BadFamily Ω) :
    (μ.toOuterMeasure {x | ¬ Avoiding F x}).toReal ≤ enumerator F p
```

速率按位置给，均匀 p 是推论；来源的 p_i < 1 `prob_not_avoiding_le` 用不到，阈值陈述另设 0 ≤ p 的字段（定义 3.10）〔核〕。HNP 命题 2.6 是等式 W(F₁ ⊞ F₂) = W(F₁) + W(F₂)；本库的坏集族是 `Finset`，两族共有的成员合并成一个，所以只陈述 ≤，两族不交时的等式另作引理（设计选择）。概率只从 `prob_not_avoiding_le` 进入；此前都是有限陈述。

AFT（2406.17653v2）的概率部分用同一个引擎：它的失败事件“`e ⊕ κ` 有一个大小 ≥ d/t 的连通簇，其中至少一半是真实故障”，形式上是 `e` 没有避开 HNP Def. 6.8 的族在 c = 1 时的情形。这一等同是一种读法〔评〕，含两处替换：码的邻接图换成 AFT 的校验子邻接图，尺寸下限 d 换成 d/t；随分支变化的解码图不在其中。把 AFT 整个放进枚举子框架，HNP 列为未解决的方向〔核〕（路线图 1 的 C4）。

**连通集计数要重证。** QICLean 的 `card_connected_induce_mem_le`（`Algebra/Combinatorics/ConnectedSetCount`）给出 Δ^(2(s−1))〔核〕，够证明阈值存在；AFT 用的是 (ve)^(s−1)，由它得出 p₀ = 1/(96ecr)²。在现有引理上证出的是另一个常数（表面码上差约 8×10⁴ 倍〔核〕），按忠实性规则不是来源的定理。所以先证连通集计数 (Δe)^(s−1) 和簇覆盖计数，放 `ForMathlib/Combinatorics`（Counting 不能导入 QICLean），再提交 Mathlib。这是已知引理：quant-ph/0703264v2 引理 5（先证 t = 1；t 个标记点时为 e^(t−1)(ed)^(s−t)，簇覆盖由同一论证推出）〔核〕，AFT 以 SI 引理 9 引用它〔核〕；新的只是 Lean 证明。更紧的计数（1711.08351v2 引理 27、推论 28）不是 F0 的目标。

**增长常数是参数。** Peierls 引擎的陈述里，“过给定顶点、大小为 s 的坏簇不超过 A·λ^s 个”是假设，由计数引理或证书实例化；“认证枚举”（对具体的周期时空图用转移矩阵方法给出 λ 的内核级上界）由此接入。参照点见 §7 第 8 行。常数线的结局规则见路线图 1 的 D2。

**带擦除的 Peierls 界（研究目标，没有证明）。** 大小为 s 的簇里若有 j 个已知被擦除的位置，只需 (s − j)/2 个泡利故障；对 j 求和得 (p_E + 2√p_P)^s，阈值条件成为 λ·(p_E + 2√p_P) < 1。这是本库针对标准擦除模型的推导草图，没有证明；独立噪声下的同类界是 1412.6172v1 定理 2（单点因子 Υ_CSS = y + 2(1−y)√(p(1−p))）〔核〕。从真实丢失（非线性、延迟、部分成对相关）到这个擦除模型的归约排在丢失的含义定理（定义 3.9）之后，不是它本身；局部随机噪声下的检索与这一归约的状态见路线图 4 第 3 项〔未〕。

## 3.8 Machine

主文献：2306.03487v5、2506.20661v1、2411.11784v4、2312.03982v1、2611.23469v1、2411.05061v1（文献 4.5）。

```
Machine/Basic      ◆ Machine
Machine/Schedule   ◆ Schedule、Schedule.run；待补：Trace、事件冲突关系（2611.23469v1 Def. F.4）
Machine/Compiles   ◆ Compiles、compilesB、compilesB_sound；待补：MomentEquiv
Machine/AtomArray  ◆ Point、Params、Op；待补：Zone、PulseRule、Selector、合法性、移动中不交叉的定理、路由数与单步置换类（换成时间另作一步）
```

```lean
/-- 一台机器：构型、原始控制操作、可判定的合法性、每个操作发出的线路指令、时长。
    设计选择；先例：2611.23469v1 Thm 5.1。 -/
structure Machine where
  Q     : Type                         -- 物理载体（原子、离子）
  Conf  : Type
  Op    : Type
  valid : Conf → Op → Bool
  next  : Conf → Op → Conf
  emit  : Conf → Op → List (Instr Q)
  dur   : Conf → Op → ℕ                -- 纳秒

namespace AtomArray
abbrev Point := ℤ × ℤ                  -- 纳米
-- 出处：2306.03487v5 Impl. 1–11；区与 AOD 数依 2506.20661v1、2411.11784v4。
structure Params where                 -- 每个字段都要能追溯到机器卡上一个带出处的条目
  slm : List Point                     -- 静态阱
  zone : Point → Zone                  -- 存储、纠缠、读出、储备（2506.20661v1）
  nAOD : ℕ                             -- 可以有多个交叉 AOD
  rGate2 rSafe2 rClear2 : ℕ            -- 半径的平方：成门 r_b²（Impl. 8）、安全 (2.5 r_b)²（Impl. 10）、移动中与静态原子的间隙（设计选择）
  minSep : ℕ                           -- 同一阵列两行（列）的最小间距 d_s（Impl. 3）
  accel : ℕ                            -- 移动时长律 t = T₀√(D/D₀) 的比值 D₀/T₀²（2306.03487v5 附录 A）；单位与取整写在机器卡上
  translationOnly uniformComb : Bool   -- 只许整体平移；只许等间距梳（设计选择：比来源更严的选项，来源允许伸缩与平移，2112.03923v1）
  allowTransfer : Bool                 -- 线路中途是否允许 AOD 与 SLM 之间的转移
  pulse : PulseRule                    -- 脉冲规则是参数，以后可接纳三原子 CCZ 位点；默认只有不相交的对成门（Impl. 10）
  tPulse tTransfer tMeasure tDecode : ℕ   -- 纳秒
inductive Op (P : Params) (Atom : Type)
  | move (a : Fin P.nAOD) (xs' ys' : List ℤ) (ns : ℕ)
  | transfer (pairs : List (ℕ × Fin P.nAOD × ℕ × ℕ)) (toAOD : Bool)
  | rydberg                            -- 一次全局脉冲
  | raman (sel : Selector P) (g : Cliff1)
  | measure (z : Zone) | reinit (z : Zone) | reload (atoms : List Atom) | wait (ns : ℕ)
end AtomArray

abbrev Schedule (M : Machine) := List M.Op
def Schedule.run (M : Machine) (c₀ : M.Conf) : Schedule M → Option (Trace M)   -- 第一个非法操作处返回 none
/-- 编译关系：调度从 c₀ 出发合法，并逐时刻实现 C，允许时刻内不相交载体上的指令重排。
    设计选择；`compilesB_sound` 的形状取 2611.23469v1 Thm 5.1（离子穿梭、理想原语）。 -/
def Compiles (M : Machine) (c₀ : M.Conf) (σ : Schedule M)
    (C : StabCircuit L) (place : L ↪ M.Q) : Prop :=
  ∃ t, σ.run M c₀ = some t ∧ MomentEquiv t.circ.eraseIdle (C.map place)
def compilesB : … → Bool
theorem compilesB_sound : compilesB M c₀ σ C place = true → Compiles M c₀ σ C place
```

- `rydberg` 合法：纠缠区里每个原子至多属于一对，且不在别的对的安全半径内；它每对发出一个 `cz`。出处：2306.03487v5 Impl. 8–10；附录 D 的式 `eq:exactness`、`eq:exactness-empty`。
- `move` 的合法性只查端点和沿途对静态原子的间隙；移动中行列不交叉是定理，不是检查。出处：2306.03487v5 Impl. 6，由 Impl. 3（最小间距）推出；推导要轨迹连续，连续性是移动模型的假设。
- 时长是自然数纳秒，所以 QICLean 的 `Circuit.total`（ℕ 值〔核〕）不用改。
- 多个 AOD 是必须的：2607.28795v2 的估计假设 2 组或 4 对交叉 AOD〔评〕。
- 合法性的每个子句对应一条已发表的约束（2306.03487v5 Impl. 1–10 与附录 D 的约束式）。Impl. 11 是代价判断，进账本，不进合法性。
- 不取“编译后做位置重标再判相等”：层内任何重排都会破坏它，按 `mapSites` 的真实签名也写不出来〔评〕。
- 阈值定理对平台中立：离子阱是 `Machine` 的另一个实例，不是另一个库；v1 不写离子实例。
- 可选回波奇偶检查还没有进 `Params`。
- `Zone`、`PulseRule`、`Selector`、`Trace`、`MomentEquiv`、事件冲突关系、路由数见定义 3.12。

## 3.9 Semantics

主文献：quant-ph/9604034v1、quant-ph/9908066v1、quant-ph/0508070v2、2007.05992v3（文献 4.1）；2309.08676v1、2401.12017v2、2506.17181v4（文献 4.3）；2508.08246v2、0904.2557v1（文献 4.4）；2312.14060v1、2603.04156v3、2603.24237v2（文献 4.5）。

```
Semantics/Encoding      ◆ Encoding、Detects、distance
Semantics/Stabilizer      含义定理 I（StabCode.encoding）、含义定理 II（StabCode.distance_eq_minWt）；待补：StabCode.projector（码投影 |S|⁻¹ Σ M，2007.05992v3 Lemma 2.3）、StabCode.detects_iff（可探测 ⇔ 属于 ⟨i⟩S 或不在中心化子里，quant-ph/0508070v2 Lemma 11）
Semantics/Pauli         ◇ 待补：Pauli ι 到 U1 算符族的表示（群同态）、Cliff1 与 cz 的酉矩阵、Tableau.state、Pauli.trace_eq_zero（非标量泡利迹为零，2007.05992v3）、Pauli.span_supportedOperators（支撑在 D 上的泡利串张成 supportedOperators X D，quant-ph/9608006v5）、Clifford ι 与酉 Clifford 元素模相位的对应（1310.6813v4 Prop 3.3）
Semantics/Gate          ◆ StabGate、GateFamily 实例、StabGate.ev
Semantics/Denote        ◆ StabCircuit.denote、records_sound
Semantics/Noise         ◇ 噪声插入；待补：噪声律的类型、supportLaw、noisyCircuit、detObsLaw、productLaw、成对丢失律
Semantics/Dem           ◆ dem_sound_law；待补：IsDetector 及 DeterministicCheck 对它的可靠性、faultDistance
Semantics/Loss          ◇ 三能级、限制引理、丢失的含义定理
Semantics/Gadget        ◆ Gadget.IsExact；待补：Gadget、Gadget.IsFaultTolerant（2508.08246v2 Def. 4.8）
Semantics/FaultTolerant ◆ FaultTolerant、FaultTolerant.tv_le、FaultTolerant.abortProb_le；待补：runWith、outLaw、Aborts、abortProb
Semantics/Compile/        编译的含义（A2）
```

```lean
/-- 稳定子门族：QICLean `GateFamily` 的一个实例。位置是三能级：{0, 1, 丢失}。
    出处：2312.14060v1 附录 A；两比特门遇丢失能级时改为门删去，这是本库的约定（同 2603.04156v3）。 -/
inductive StabGate {Q : Type} : Finset Q → (Q → Type) → (Q → Type) → Type 1
  | c1 (g : Cliff1) (q : Q) : StabGate {q} (Qudits Q 3) (Qudits Q 3)
  | cz (a b : Q) (h : a ≠ b) : StabGate {a, b} (Qudits Q 3) (Qudits Q 3)
  | mpp (P : PauliString Q) : StabGate P.support (Qudits Q 3) (Qudits Q 3)
  | reset (b : Basis) (q : Q) : StabGate {q} (Qudits Q 3) (Qudits Q 3)
instance : GateFamily (S := Q) StabGate where
  Outcome g := match g with | .mpp _ => Bool × Bool | .reset _ _ => Bool | _ => Unit
  fintype g := by cases g <;> infer_instance
noncomputable def StabGate.ev : Interpretation (S := Q) StabGate := …      -- 每个门的 Kraus 算符
noncomputable def StabCircuit.denote (c : StabCircuit Q) (dec : DecodingStrategy c) :
    QuantumCircuit.Circuit (Geometry.subsets Q) StabGate (Qudits Q 3) (Qudits Q 3)
/-- Gottesman–Knill，记录分布层面：无丢失扇区上，表格模拟 = Kraus 语义。
    出处：记录仿射取 2309.08676v1 定理 4.2（对任意输入态）；条件分布均匀取同文问题 5.1 的结局完备模拟
    （无输入线路）。本库按稳定子输入表格 `inp` 陈述（相当于加一段制备前缀），这一取法的注记见文献 3。 -/
theorem records_sound (c : StabCircuit Q) (inp : Tableau Q) :
    (c.denote dec).recordLaw StabGate.ev inp.state = uniformOn (c.records inp)
```

指称落在 QICLean 已有的结构上〔核〕：`Circuit`（`Circuit/Core/Circuit`）的 `step L next` 里 `next : L.Index → Circuit …` 就是“后续线路依赖测量结局”，解码器落在这个元层函数里；`GateFamily` 提供 `Outcome`、`fintype`（`Circuit/Core/Layer`）；基类型可逐点不同（`X : S → Type`）；`Circuit.outcomeProb`（`Circuit/Core/Outcome`）给出结局概率。本库只加一个门族和一个指称；表格模拟是 `records_sound` 的一边，不是第二套语义。

`StabGate.ev` 和含义定理 I 都要 `Semantics/Pauli` 里 `Pauli ι` 到 U1 算符族（§6）的表示；U1–U6 在 ForQICLean，它的模块行见文末。

三能级从第一版就进语义翻译，否则以后要重证 Gottesman–Knill。无丢失扇区上的两能级图像是一条限制引理，Clifford 定理在那里陈述。门在丢失能级上是恒等，能分辨丢失的测量把标志位置 1，`reload` 把丢失映回 0。`reload` 是 `AtomArray.Op`（定义 3.8），`Instr`、`StabGate` 里没有对应指令，而 Threshold 不能导入 Machine（§2.3 的 R4）：重装载在 `Instr` 还是 `LossPattern.reloadedAt` 这一层写，未决（路线图 4 第 25 项）。

```lean
-- 分布层（Semantics）：独立机制下，真实带噪信道的（探测器，可观测量）联合分布 = 乘积测度的前推。
-- 陈述是本库的；动机见 2303.15933v2 与 2103.02202v3 对探测器误差模型的说明（文献 4.3）。
theorem dem_sound_law : (noisyCircuit c ν).detObsLaw δ =
    (productLaw ν).map (fun f ↦ ((dem c δ Λ).H *ᵥ f, (dem c δ Λ).L *ᵥ f))
```

噪声律的类型 `ν` 归 `Semantics/Noise` 而不归 Counting：它要 `Locations`，而 Counting 不能导入 Circuit。

**丢失的含义定理。**

> **丢失的条件分解（目标）。** 三能级带噪线路的（记录，标志）联合分布，等于“先按丢失律抽一个丢失图样 ℓ，再在条件线路 `c.given ℓ` 上按泡利故障律运行”的联合分布。

它成立所需的条件（丢失后的门怎样作用、探测在哪一步、标志的假阳性率、丢失概率是否依赖计算态）就是机器卡条目；它不是关于“擦除转换”这一硬件技术的陈述。条件分解是本库的陈述；最近的来源陈述是 2603.04156v3 的 Def. 3（泡利构型按 P_p、丢失构型按 P_l 抽取时的逻辑错误率）和 Thm 1，允许二者相关是本库的推广。“丢失律与计算态无关”是具名假设：2603.24237v2 记下丢失依赖于态，其模拟不计入这一点。到擦除模型的归约见定义 3.7。

```lean
/-- 码的语义定义：等距嵌入（写成等距矩阵是设计选择）。
    出处：quant-ph/9604034v1 第 3.1 节的 encoding operator。 -/
structure Encoding (X : S → Type) (K : Type) where
  V : Matrix (Config X) K ℂ
  isometry : Vᴴ * V = 1
/-- 探测：Vᴴ A V 是标量；与 Π A Π = α Π（Π = V Vᴴ）等价，这条等价是一行引理，没有印出的陈述。
    出处：quant-ph/9908066v1；quant-ph/0508070v2（文献 4.1）。 -/
def Encoding.Detects (E : Encoding X K) (A : Matrix (Config X) (Config X) ℂ) : Prop :=
  ∃ z : ℂ, E.Vᴴ * A * E.V = z • 1
/-- 操作性距离：存在支撑在 d 个位置上而不被探测的算符的最小 d；全部可探测时为 ⊤（对支撑集取 ℕ∞ 是设计选择）。
    出处：quant-ph/9908066v1；quant-ph/0508070v2（文献 4.1）。与按泡利权重的定义相等要用
    线性（quant-ph/0508070v2 的 Remark (a)）和泡利串张成（quant-ph/9608006v5）。 -/
noncomputable def Encoding.distance (E : Encoding X K) : ℕ∞ :=
  ⨅ D : {D : Finset S // ∃ A ∈ supportedOperators X D, ¬ E.Detects A}, (D.1.card : ℕ∞)
-- 含义定理 I：稳定子码给出一个 2^k 维的 Encoding。
--   出处：2007.05992v3 Lemma 2.3（sumthemall）、Thm 2.4（qubitdim）。
-- 含义定理 II。出处：2007.05992v3 Thm 2.12（stabtheorem）的 k ≠ 0 分句；
--   证明路线取 quant-ph/0508070v2 Lemma 11（th:detectable，假设 dim Q > 1）。k = 0 见文献 3。
theorem StabCode.distance_eq_minWt (C : StabCode ι) : C.encoding.distance = C.distProblem.minWt

/-- 结局依赖的逻辑作用：每个分支 p 上，物理 Kraus 算符在码空间上等于某个逻辑 Kraus 算符的编码。设计选择；无故障情形对应 0904.2557v1 Def. 4 的 Gate B。 -/
def Gadget.IsExact (g : Gadget Ein Eout) (logical : KrausFamily _ _)
    (π : g.circ.Index → logical.Index) : Prop :=
  ∀ p, ∃ z : ℂ, g.circ.kraus ev p * Ein.V = z • (Eout.V * logical.op (π p))
```

含义定理 II 证出之前，账本里的数字叫“最小逻辑权重”〔评〕。I、II 不是新结果（§7）；目标期见路线图 1。

QICLean 的 `IsImplementationOn`（`Circuit/Model/Measurement`）要求所有分支共用一个固定矩阵 `W`〔评〕，表达不了逻辑作用依赖结局的情形（隐形传态、测量型门控件），所以只用于各分支逻辑作用相同的门控件，一般情形用 `IsExact`。探测器的含义也在语义层定义：记录奇偶是探测器（`IsDetector`）当且仅当它在真实线路语义下取确定值，`DeterministicCheck` 对它证明可靠。`IsDetector`、这条可靠性定理和 `faultDistance`（I4 点名的语义层名字）归 `Semantics/Dem`；`faultDistance` 与 `faultMinWt` 之间的含义定理没有草图，也没有目标期（路线图 4 第 26 项）。两者的出处见文献 4.3。

```lean
/-- 避开坏集族时输出分布等于理想分布且不放弃。出处：2508.08246v2 命题 5.1。放弃子句是设计选择（预示失败见 2406.17653v2 SI Def. 5）。 -/
structure FaultTolerant (c : StabCircuit Q) (dec : DecodingStrategy c)
    (ideal : PMF Out) (F : BadFamily Λ.Loc) : Prop where
  correct : ∀ e, Avoiding F e.support → (c.runWith dec e).outLaw = ideal ∧ ¬ (c.runWith dec e).Aborts
/-- 结局在 `Option Out` 上的分布（`none` = 放弃）与理想分布经 `some` 的前推之间的全变差距离，不超过枚举子。
    出处：2508.08246v2 命题 5.2；放弃作为结局 `none` 计入全变差是设计选择。 -/
theorem FaultTolerant.tv_le (h : FaultTolerant c dec ideal F)
    (hν : IsLocalStochastic ν.supportLaw p) :
    tvDist (c.outLaw dec ν) (ideal.map some) ≤ enumerator F p
/-- 推论：放弃概率不超过同一个界。 -/
theorem FaultTolerant.abortProb_le (h : FaultTolerant c dec ideal F)
    (hν : IsLocalStochastic ν.supportLaw p) : c.abortProb dec ν ≤ enumerator F p
```

每个阈值定理都是同一个形状：存在坏集族，避开它时程序正确，枚举子有上界。结论取 `Option Out` 上的全变差距离（放弃是结局 `none`），不取逻辑错误概率，因为“逻辑错误”在有随机测量结局的自适应线路里不是一个事件〔核〕；放弃概率的界是它的推论。不陈述以“不放弃”为条件的界：局部随机噪声以接受为条件之后不再是局部随机的（quant-ph/0703264v2，文献 4.4）〔核〕。“解码失败事件的概率”只对存储保留，作为推论；不设 `HasThreshold`（解码失配概率）〔评〕。

故障图样 `e` 只有泡利、读出翻转与丢失，而来源允许出故障的位置上发生任意的量子操作；F2、C1 因此各带一条 Scope restriction，去除办法（2508.08246v2 引理 4.12）见文献 3。

门控件的容错定义 v1 只取一种：可复合的 `Gadget.IsFaultTolerant`（2508.08246v2 Def. 4.8）。按 t 计数、分纠错、门、制备、测量的一套门控件性质（0904.2557v1 Def. 1–5）还不在库里（文献 5）。

其余草图用到而没有定义的名字见定义 3.12。

## 3.10 Threshold

主文献：2406.17653v2、2508.08246v2、1206.0800v2（文献 4.4）。

```
Threshold/Statements/   ◆ 旗舰陈述和它们的假设结构（具名字段）
Threshold/ 的其余文件      证明和居留元
```

- **AFT 按印出来的样子陈述**（出处：2406.17653v2 SI 定理 10；常数见式 eq:p0、eq:c）〔核〕：数据–校验子型的局部随机噪声，单位权重的最小权重解码，SI Def. 5 的解码策略，界 `M·B·T·(4n−k)/(4ecr)·(p/p₀)^(d/(2t))`，条件 `p < (121/144)·p₀`，`p₀ = 1/(96ecr)²`〔核〕。
- 陈述里的两条假设是结构的具名字段：探测器的度有界；噪声与测量随机性独立、解码时不出故障。速率范围 0 ≤ p 也是字段，不放进 `IsLocalStochastic`。
- 先证无旋转表面码。定理 11 印出来的是带魔术态输入、指数 d/4 的版本（SI 定理 11，p₀ = 1/(1536e)²）〔核〕；指数 d/2 的陈述是定理 10 在 t = 1 的情形，需要自己的标签。
- **线路级和机器级的 AFT 是另一个蓝图条目，标为本库的陈述，不挂来源的标签**：来源定理的噪声是数据–校验子噪声（SI 定理 10 的假设）〔核〕。C1 的噪声字段取 `IsLocalStochastic`（0904.2557v1 Def. 12 的包含形式，本库的约定），它与 SI 定理 10 的噪声条件的对应写进 C1 的 paper-gap 注记；C1 的陈述冻结和目标期取决于这份注记（路线图 4 第 8 项）。
- HNP 用网络形式写线路，本库用 `StabCircuit` 和 QICLean 的 `Circuit`；两种表示的对应写成一份表示说明，放 `docs/paper-gaps/`，F2 冻结之前写定，它不是与来源的出入。
- 假设结构与它的陈述放在一起，在 `Threshold/Statements/`（定义 3.11）。

## 3.11 Resource

主文献：2211.07629v1、1808.02892v3、2308.08648v1（文献 4.5）。

```
Resource/   假设账本（每个假设字段的登记：机器卡条目、检验规程、居留元的声明名）、资源陈述
```

- 每个条件定理的物理假设是结构的具名字段（H 级），各挂三样：数学陈述；机器卡上的对应条目；在可达误差率下检验它的规程（配统计量和样本复杂度）或“目前不可检验”的说明。不承诺每条假设都能检验。
- 每个假设结构必须登记一个内核检验过的居留元（如“d = 3 的表面码满足这些假设”），防止定理空真；居留元是带蓝图条目的实例定理。
- 资源陈述把每个因子标成 K、V、X 或 H。资源账本不是旗舰。
- 归属：假设结构是旗舰陈述的一部分，放 `Threshold/Statements/`（Resource 排在 Threshold 之后，陈述引用不到它）；Resource 放账本和资源陈述。居留元放在它的假设结构旁边，实例计算取自 Construct 和 Cert；它不能导入 Catalogue（§2.3 的 R5），同一对象的计算会与 Catalogue 重复一次。

## 3.12 待补草图的名字

草图用到而没有定义的名字。归属模块是规则。

| 名字 | 归属模块 | 意图 |
|---|---|---|
| `PMat.mul` | Binary/Packed | 压缩矩阵的乘法（`mul_sound` 的对象） |
| `Symp`、`PauliString`、`Cliff1`、`Tableau` | Pauli/Symp、Pauli/Basic、Pauli/Clifford、Pauli/Tableau | 见定义 3.2 |
| `PauliString.support` | Pauli/Basic | 泡利串非平凡作用的量子比特集合（`StabGate.mpp` 的载体） |
| `toSymp` | Pauli/Basic | 忘掉相位，到 `Symp ι`（`StabCode.symp` 用；2007.05992v3） |
| `CSSCode.isLogical_xProblem_iff` | Code/CSS | 见定义 3.4（`DistProblem.IsLogical` 的文档串用） |
| `StabCode.distProblem` | Code/Stabilizer | 见定义 3.4 |
| `Basis`、`Cond`、`MagicTag` | Circuit/Instr | 复位的基；记录位与经典位的奇偶条件；不透明非稳定子输入的标签 |
| `numMeas` | Circuit/Instr | 线路的记录长度 |
| `eraseIdle`、`Instr.map` | Circuit/Instr | 删去 `idle` 指令；沿量子比特的映射重标指令（`C.map place` 用） |
| `records`、`recordsWith`、`r₀` | Circuit/Records | 无故障线路的记录集合（类型见定义 3.6）；带故障集的记录集合；无故障时的参考记录 |
| `Locations.Fault` | Circuit/Locations | 一个位置上可能发生的具体故障：`supp` 上模相位的泡利（`Symp`）与 `flips` 上的翻转位（`Mech` 用） |
| `DetectorData.IsComplete` | Circuit/Detector | 探测器张成全部确定的奇偶 |
| `Locations.given` | Circuit/Loss | 条件线路 `c.given ℓ` 上的位置结构 |
| 故障图样的类型（草图里的 `e`） | Circuit/Loss | 泡利与读出翻转的 `Finset Λ.Mech` 加丢失图样；带 `support` |
| `PauliEnvelope` | Circuit/Loss | 丢失构型的泡利包络；2603.04156v3 Def. 2（`def:pauli-bounded`） |
| `BadFamily.LE`（⪯） | Counting/BadFamily | F₁ ⪯ F₂：F₂ 的每个成员包含 F₁ 的某个成员 |
| `clusteringSets`、`codeType` | Counting/ClusterDecoding | 𝒞_(d,t) 与 𝓑_c |
| `clusterCovers` | ForMathlib/Combinatorics/ConnectedSetCount | 𝓜(S)：包含 S、各连通分支都与 S 相交的集合 |
| `Zone`、`PulseRule`、`Selector` | Machine/AtomArray | 区（存储、纠缠、读出、储备）；里德堡脉冲的成门规则；`raman` 作用的原子的选择 |
| 路由数、单步置换类、反转集 | Machine/AtomArray | E1 用，按步数计；2411.05061v1 Def. S1–S3、S7 |
| `Trace`、`Trace.circ` | Machine/Schedule | 合法运行的轨迹；它发出的指令序列 |
| 事件冲突关系 | Machine/Schedule | 两个事件占用同一载体时不能同时发生，由 `emit` 的载体导出 |
| `MomentEquiv` | Machine/Compiles | 两条线路逐时刻相等，允许时刻内不相交载体上的指令重排 |
| `recordLaw`、`tvDist` | ForQICLean（U3） | 读出的 `PMF`；全变差距离 |
| `withNoise` | ForQICLean（U4） | 门后和空闲位置上插入 Kraus 族 |
| `Tableau.state` | Semantics/Pauli | 表格表示的稳定子态（含 `ℂ`） |
| `StabCode.encoding` | Semantics/Stabilizer | 含义定理 I 给出的 2^k 维 `Encoding` |
| 噪声律的类型（草图里的 `ν`）、`supportLaw` | Semantics/Noise | 故障图样上的 `PMF`；出故障位置集合的边缘分布 |
| `noisyCircuit`、`detObsLaw`、`productLaw` | Semantics/Noise | 按噪声律插入故障的带噪线路；（探测器，可观测量）的联合分布；独立机制的乘积测度 |
| 成对丢失律 | Semantics/Noise | (p_l, p_c) 与边缘丢失率 (p_l/2)(1 + p_c)，设门开始时两原子都在；已丢失一方的约定见定义 3.6 |
| `faultDistance` | Semantics/Dem | 语义层的故障距离 |
| `Gadget`、`Gadget.circ` | Semantics/Gadget | 两个 `Encoding` 之间的门控件；它的物理线路 |
| `Gadget.IsFaultTolerant` | Semantics/Gadget | 对每个避开坏集族的泡利故障，门控件按输入、输出码型模拟理想操作 |
| `runWith`、`outLaw`、`Aborts`、`abortProb` | Semantics/FaultTolerant | 带故障图样的运行；输出分布（一次运行在 `Out` 上，噪声下的 `c.outLaw dec ν` 在 `Option Out` 上，`none` = 放弃）；放弃谓词；放弃概率 |
| `indicator`、`uniformOn` | 取自 Mathlib 或在所用模块里定义，待定 | 故障集的指示向量；有限集上的均匀分布 |

## 其余四层的模块行

ForMathlib、Cert、Catalogue、ForQICLean 的内容见：定义 3.4 和 3.7（ForMathlib 的两个模块）、§5.3（Cert 的证书格式）、§2.5（Catalogue 与 `FTQCLeanCert` 的分界）、§6（ForQICLean 的 U1–U6）。

```
ForMathlib/Combinatorics/ConnectedSetCount   连通集计数 (Δe)^(s−1)、簇覆盖计数（F0；quant-ph/0703264v2 引理 5）；待补：clusterCovers（𝓜(S)，1808.03821v1 Def. 22）
ForMathlib/LinearCode/Basic                  待补：LinearCode（线性码作为子模）、LinearCode.minDist（Hamming 最小距离，零码取 ⊤；quant-ph/9512032v2；2306.16400v1；文献 3）
Cert/         Rank、Kernel、CSSCond、NotInSpan、Upper、SearchTrace、Chunked、Transfer、Decode（证书格式 1–9，一种一个模块）；待补：FaultMinWt（dem 的压缩形式及其与 dem 相等的引理；把格式 5–7 接到 dem；阶梯 B1 的检查器）
Catalogue/    码与调度的轻的实例定理，一个对象一个模块
ForQICLean/   U1 泡利算符族；U2 具名泡利信道和擦除信道；U3 读出的 PMF（recordLaw）与全变差距离（tvDist）；U4 withNoise；U5、U6
```

## 书本层的模块行

书本层（`docs/architecture.md` §9）中按 Trivedi 讲义和容错塔新加的模块。格式同上：模块（相对 `FTQCLean/`）、记号、内容；出处在各文件的模块文档串里。讲义的勘误与本库的修正见 `docs/paper-gaps/trivedi_*.tex`。

```
Classical/Tanner                 Tanner 码 tannerCode，速率 ≥ 2r_B − 1，距离界（NAT7038 Recap）
Classical/TannerDecoding         比特翻转解码器，并行解码（Recap 定理 5.1）
Classical/Varshamov              Gilbert–Varshamov 的 Varshamov 形式 varshamov、varshamov_clog
Classical/GoodLDPC               tannerCheck；独立校验行；好 LDPC 码 exists_check_tannerCode
Classical/ProductCode            乘积码 productCode（张成）；NAT7038 HGP 讲义 (2.6)–(2.8)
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
