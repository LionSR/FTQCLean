# FTQCLean：量子纠错与容错量子计算的 Lean 4 库（架构 v1）

**状态。** 设计文档；文中的 Lean 声明还不在仓库里；全部 Lean 片段是未经编译的草图。设计文档共四份，本文件是 `docs/architecture.md`：库是什么，和它的规则。定义在 `docs/definitions.md`；定理目标、构建顺序、规模和未核实事项在 `docs/roadmap.md`；主文献、约定和声明到来源的对照在 `docs/references.md`。四份文件用同一种引用写法：“§n”“§n.m”指 `docs/architecture.md` 的节，“定义 3.x”指 `docs/definitions.md` 的小节，“路线图 n”“路线图 n.m”指 `docs/roadmap.md` 的节，“文献 n”“文献 n.m”指 `docs/references.md` 的节。论文的节写“第 n 节”，论文的编号定义写“Def. n.m”。来源的文件名与行号只在 `docs/references.md` 里出现；其余三份文件引用来源只写“<arXiv 编号>v<版本> <印出的编号或标签>”（如“2007.05992v3 Thm 2.4”），可加“（文献 4.x）”。QICLean 里的路径相对 QICLean 仓库的根，带源码目录（例如 `QICLean/Circuit/Core/Outcome.lean`），只写到文件，不写行号。

**标记。** 〔核〕在原文或源码里确认过；〔评〕取自二手阅读，没有独立核对；〔估〕估计；〔未〕没有核实。

“〔核：检索级〕”指检索之后没有找到，不是证明了不存在。别的带冒号的写法（〔核：重算过〕、〔未：只读了摘要〕、〔未：凭记忆〕、〔估：…〕等），冒号后面写的是这个标记的依据或限度。设计决定不带标记。

## 1. 库是什么

### 1.1 定位与产品

FTQCLean 是一个家族里的第三个库：QICLean（有限维量子信道）、TNLean（张量网络）、FTQCLean。一个仓库，一个 Lake 包。Lean 依赖是 Mathlib 和 QICLean，连同 QICLean 自己要求的依赖（它带来 Gametheory〔核〕），外加两个兄弟库同样用的蓝图检查工具 checkdecls；不导入 TNLean，也不导入任何第三方的量子纠错库（I8）。

- **产品是两样：判定和定理。** 判定：对一台具体机器上的一个具体调度，回答“合法吗、实现的是哪个线路、故障的最小权重至少多少”，带信任等级和反例。定理：对一整类协议，在逐条写明的物理假设之下，逻辑失败概率的上界；每条假设标明能否在实验可达的误差率下检验，能检验的配统计量和样本复杂度，不能的照实列出。
- **结构是沙漏。** 下半是只依赖 Mathlib、可执行、不出现 `ℂ` 的内核（F₂ 数据、码、Clifford 线路、探测器模型、机器与调度、检查器）。中间只有一扇门通向 QICLean：线路指称为 QICLean 的 `Circuit`，噪声指称为 Kraus 族的插入。上半是定理脊柱：Peierls 计数引擎（它在 [M] 层，不可执行）、纠错门控件与存储阈值、算法容错（AFT，2406.17653v2）、带丢失的版本、认证常数。腰部是八个冻结的声明（§4）。
- **数据在腰下，含义在腰上。** 下半里与物理量对应的数值和谓词，名字不带物理词（叫“最小逻辑权重”，不叫“距离”；结构名另列白名单，见 I4）；“距离”“探测器”“故障距离”只在语义层定义，由含义定理（含义定理 I、II 和丢失的含义定理，定义 3.9）与下半的数据相连。含义定理没证之前，账本里的数字就叫最小逻辑权重。阈值定理的结论一律是：放弃记为结局 `none`，输出在 `Option Out` 上的分布与经 `some` 推出的理想分布的全变差距离 ≤ 界（`FaultTolerant.tv_le`）；放弃概率 ≤ 界是推论（`FaultTolerant.abortProb_le`）。
- **信任四级，没有 native 级。** K 内核、V 已验证的检查器、X 外部、H 假设；检查器编译后运行的结果只进账本，只有 K 级叫定理（§5）。
- **静态码层（Binary、Pauli、MinWeight、Code、Construct、Cert）是本库自己的。** 理由：线路、探测器误差模型、解码器、阈值、机器这些上层需要同一套定义、同一个证明标准、同一条工具链；现有开发用的工具链不同，稳定子码的定义互不兼容〔核〕（§7）。优先级：静态层做到上层和目录需要的程度，新定理不在这一层。
- **丢失不是线性故障。** 原子丢了之后，后面的门就不发生了，探测器集合本身也变了。所以丢失不能作为一种机制塞进一个线性的探测器模型；它索引一族条件模型（定义 3.6）。丢失占 2026 年 CZ 误差的约六成〔核〕。

### 1.2 不变量

| 编号 | 不变量 | 由谁强制 |
|---|---|---|
| I1 | **一个概念一个定义。** 最小权重问题只有 `DistProblem`；线路只有一个平坦的中间表示和一个到 QICLean `Circuit` 的指称；泡利算符只有一个 `Pauli ι`；随机噪声只有带位置类别速率的 `IsLocalStochastic`。三处相邻的定义这样处理：`PauliString` 是 `Pauli` 的数据表示，配一条与 `Pauli` 对应的引理，不是第二个泡利类型；`IsLDPC` 定义为对应 `DistProblem` 的 `IsSparse`，Tanner 图定义为它的 `adjGraph`；`LinearCode.minDist`（ForMathlib 的候选，不能提 `DistProblem`）与 `LinearCode.distProblem.minWt` 相等是 `Code/Linear` 里的定理。 | 人工审阅 + 重复定义检查 |
| I2 | **下半只依赖 Mathlib。** [M] 层里不出现 `ℂ`，不出现 QICLean 的名字；只有 [Q] 层可以导入 QICLean。 | 对展开后的常量做 lint；导入层检查脚本；规则 R2（§2.3、§2.4） |
| I3 | **定理 = 三条标准公理下的内核声明。** 没有 `sorry`、`admit`、新公理、`native_decide`、`bv_decide`、`unsafeCast`，也没有“隔离的 native 包”。 | CI 对所有蓝图挂钩的声明做公理审计 |
| I4 | **物理词只属于有含义定理的定义。** [M] 层里凡与物理量对应的数值和谓词，名字以 `Data`、`Wt`、`Check` 结尾（`faultMinWt`、`DetectorData`、`DeterministicCheck`）；结构名（`StabCode`、`CSSCode`、`StabChecks`、`SubsystemCode`、`LinearCode`、`Decoder`、`dem`）列入白名单，`dem` 在 `dem_sound_law` 证出之前文档里称“机制矩阵”（指库的文档和文档串；`docs/definitions.md` 的草图注释为行文方便仍写 DEM）；`distance`、`IsDetector`、`faultDistance` 只在语义层定义。经典线性码的 Hamming 最小距离 `LinearCode.minDist` 是组合定义，可以在下半叫“最小距离”。 | 命名检查（带结构名白名单）+ 审阅 |
| I5 | **脊柱规则。** 每个定义写明消费它的已登记旗舰定理、评估器功能或目录条目；每周出可达性报告；连续 60 天不可达的定义删除，或移到 `ForMathlib`。旗舰陈述不得早于它依赖的定义冻结。 | 脚本（报告，不是合并闸门） |
| I6 | **忠实于来源。** 沿用 TNLean/QICLean 的忠实性规则：来源陈述里没有的假设不许加；来源的不等式逐字转写（例如 `p < (121/144) p₀`）；范围受限的版本另立蓝图条目；新数学不得挂在来源的标签下。 | 蓝图审阅；paper-gap 注记 |
| I7 | **家族标准。** 与 QICLean、TNLean 同一套约定：忠实性规则及其标记、文档串里的来源引用、paper-gap 注记、蓝图、导入层检查、证明完整性闸门。 | 家族的 CI 检查与审阅（§6） |
| I8 | **不依赖第三方的量子纠错 Lean 开发。** 不导入、不移植、不要求。 | 规则 R5；外部根的许可表（§2.4） |
| I9 | **静态码层自有。** 二元线性代数、泡利与 Clifford、码、构造、参数和证书检查器都在本库里定义和证明。 | 规则 R5；范围按 I5 |
| I10 | **账本条目的等级只看本库自己查过什么。** 别处证过而本库没有重证或重查的结果是文献，记 X 级（§5.2）。 | 账本检查脚本（§5.5） |
| I11 | **基础层立在主文献上。** 没有脊柱书：每个模块（Construct 按构造）各选少数几篇读过原文的主文献，钉到确切的 arXiv 版本（文献 1–2）。每个定义的文档串带“出处：”，否则在文献 4 列为设计选择；有来源的定理，Lean 陈述的假设与所引陈述完全一致，所引陈述没有覆盖的情形，库的约定记在 paper-gap 注记里。 | 出处检查（§2.4 第 5 条）+ 审阅 |

I3 的背景〔核〕：自 Lean 4.29.0 起，每次 `native_decide` 或 `bv_decide` 都生成一条自动命名的公理；4.35.0 删除了旧的共享声明。所以“只有三条标准公理”自动把两者排除。

## 2. 层、目录树、导入规则

### 2.1 顶层目录树

[M] = 只依赖 Mathlib；[Q] = 可以导入 QICLean。库模块名以 `FTQCLean.` 开头。

```
FTQCLean/                     仓库根；一个 Lake 包
├ FTQCLean/                   lean_lib FTQCLean，默认目标
│ ├ ForMathlib/   [M]  Mathlib 的候选：连通集计数、线性码
│ ├ Binary/       [M]  F₂ 数据：F2、Enum、PMat，秩与核的数学
│ ├ Pauli/        [M]  辛空间、泡利群、Clifford、表格
│ ├ MinWeight/    [M]  DistProblem 和解码器契约
│ ├ Code/         [M]  线性码、复形、CSS/稳定子/子系统码、逻辑算符、参数
│ ├ Construct/    [M]  码族的构造
│ ├ Circuit/      [M]  平坦线路、表格模拟、位置、探测器数据、dem、丢失
│ ├ Cert/         [M]  证书检查器及其可靠性（格式 1–9）
│ ├ Machine/      [M]  Machine、原子阵列、调度、Compiles
│ ├ Counting/     [M]  坏集族、枚举子、局部随机噪声、Peierls 引擎（有 ℝ、PMF）
│ ├ Catalogue/    [M]  轻的 K 级实例定理，每条对应一行账本
│ ├ ForQICLean/   [Q]  QICLean 的候选（U1–U6）
│ ├ Semantics/    [Q]  Encoding、指称、噪声、含义定理、FaultTolerant
│ │ └ Compile/    [Q]  编译的含义；Semantics 里唯一导入 Machine 的前缀
│ ├ Threshold/    [Q]  旗舰阈值定理
│ └ Resource/     [Q]  假设账本、资源陈述
├ FTQCLeanCert/               lean_lib，非默认：生成的重型 K 级证书定理
├ Eval/                       lean_exe fteval：解析、命令行、输出
├ verification/               每个旗舰一个目录：Challenge、Solution、comparator.json
├ data/certs/                 证书数据（含已发表的，带出处、许可证、哈希）
├ data/ledger/                信任账本
├ data/machine-cards/         机器参数卡、实际运行过的调度、噪声模型
├ data/bench/                 容错陈述的保真度基准
├ blueprint/  docs/  scripts/ 同两个兄弟库；paper-gap 与 machine-gap 注记在 docs/ 下
├ Papers/  References/        来源与不提交的本地镜像（文献 1）
└ spec.lock                   规格文件的哈希
```

层的顺序：ForMathlib < Binary < {Pauli, MinWeight} < Code < Construct < Circuit < {Cert, Machine} < Catalogue；Counting 是侧枝；ForQICLean < Semantics < {Semantics/Compile, Threshold} < Resource。

### 2.2 层的内容与可执行性

层的内容以 §2.1 的树为准，不另列层表。“可执行”指该层的数据和检查器编译后能运行，列在 §2.3 的许可表里：Counting 的概率用 Mathlib 的 `PMF`，不可执行，仍无 `ℂ`；Catalogue 只有定理；[Q] 层不可执行。

### 2.3 许可表与规则 R1–R5

一个模块可以直接导入的本库层：

| 层 | 可以直接导入 | 可执行 |
|---|---|---|
| ForMathlib | 无 | 否 |
| Binary | ForMathlib | 是 |
| Pauli | ForMathlib、Binary | 是 |
| MinWeight | ForMathlib、Binary | 是 |
| Code | ForMathlib、Binary、Pauli、MinWeight | 是 |
| Construct | ForMathlib、Binary、Pauli、MinWeight、Code | 是 |
| Circuit | ForMathlib、Binary、Pauli、MinWeight、Code、Construct | 是 |
| Cert | ForMathlib、Binary、Pauli、MinWeight、Code、Circuit | 是 |
| Machine | ForMathlib、Binary、Pauli、Circuit | 是 |
| Counting | ForMathlib、Binary、MinWeight | 否 |
| Catalogue | 全部 [M] 层 | 否（只有定理） |
| ForQICLean | 无（只导入 QICLean） | 否 |
| Semantics | [M] 层除 Machine、Catalogue；ForQICLean | 否 |
| Semantics/Compile | Semantics 及其许可；Machine | 否 |
| Threshold | Semantics（不含 Semantics/Compile）及其许可 | 否 |
| Resource | 除 Catalogue 外的全部 | 否 |

- **R1（许可表）** 库内的每一条直接导入（聚合模块展开之后）都在许可表里。记录在案的违规表从空开始，只减不增。
- **R2（QICLean 线）** 只有 ForQICLean、Semantics、Threshold、Resource 的模块可以导入 QICLean 的模块。[M] 层、`Eval`、`FTQCLeanCert` 的导入闭包里没有 QICLean 的模块；它们的声明展开后的常量里没有 `ℂ`（展开到哪一步见 §2.4 第 4 条）。
- **R3（可执行线）** `Eval` 只导入 [M] 层，它的导入闭包里没有 Counting 和 Catalogue 的模块。
- **R4（阈值不导入机器）** Threshold 的导入闭包里没有 Machine、`Semantics/Compile`、Catalogue 的模块。
- **R5（叶子与外部）** 除 Catalogue 自己和 `FTQCLeanCert` 外没有模块导入 Catalogue；库模块不导入 `FTQCLeanCert`、`Eval`、`verification/`；全库不导入 TNLean 和任何第三方的量子纠错库；lakefile 里直接 `require` 的只有 mathlib、QICLean 和蓝图检查工具 checkdecls（§1.1）。

许可表的三个后果：Construct 与 Cert 互不导入（两者都要的实例放 Catalogue）；Counting 不被 Circuit、Cert、Machine 导入（它们与 Counting 在 Semantics 相遇）；ForMathlib 和 ForQICLean 不导入本库的任何层。

另有三点：

1. Circuit 可以导入 Construct，是为了族一级的线路（例如 C1（路线图 1）要的无旋转表面码族的提取线路）：Threshold 不能导入 Catalogue（R4），所以旗舰用到的码族及其线路必须在 Construct 和 Circuit 里，不能只在 Catalogue 里。
2. 许可表不传递：Cert 可以导入 Circuit，Circuit 可以导入 Construct，但 Cert 不可以直接导入 Construct。QICLean 的脚本对顶层的 `ALLOWED` 也是逐层明写、不取传递闭包（它只对层内子目录的顺序取闭包）〔核〕，移植时保持这样。
3. Catalogue 是 [M] 层，陈述不了 `distance`、`IsDetector`、`faultDistance` 这些语义层的名字，库里也没有模块能同时导入 Catalogue 和 Semantics（R5）。所以“某个码的距离是 d”在 v1 里是账本上的复合（Catalogue 的 `minWt` 定理加含义定理 II），不是一条 Lean 定理。

### 2.4 强制手段

1. 移植 QICLean 的 `scripts/check_import_layers.py`，填 `LAYERS` 和 `ALLOWED`。它按模块名前缀归层，先匹配的前缀拥有模块〔核〕，所以 `FTQCLean.Semantics.Compile` 排在 `FTQCLean.Semantics` 之前。
2. 给脚本加一张外部根的许可表。现在的脚本只解析以本库名开头的导入，外部导入不在检查范围内〔核〕；不加这张表，R2 无从检查。
3. 脚本查的是聚合模块展开之后的直接边，不是闭包〔核〕。R2、R3、R4 是闭包性质，另写闭包断言，放在仿 QICLean `scripts/test_architecture_policies.py` 的测试里。
4. `ℂ` 和公理不是导入性质：仿 QICLean 的 `lint_style`（一个 `lean_exe`〔核〕）写两个检查程序，一个查 [M] 层声明用到的常量，一个查蓝图挂钩声明的公理。命名检查（I4 的白名单）是第三个脚本。“声明用到的常量”要定清楚展开到哪一步：只看声明自身的类型和值里直接出现的常量，不穿进 Mathlib 的定义。否则 F0（路线图 1）的常数 e 过不了检查：Mathlib 的 `Real.exp` 据记忆是经 `Complex.exp` 定义的〔未：凭记忆〕。
5. 出处检查（I11）：[M] 层和 Semantics 里每个定义的文档串带“出处：”一行（短式，不带文件名和行号），或者该声明在文献 4 列为设计选择。

### 2.5 Lake 目标、命名空间、工具链

- 固定的目标三个：默认库 `FTQCLean`；非默认库 `FTQCLeanCert`；可执行程序 `fteval`。另外每个旗舰在 `verification/` 下有一个比较器用的库目标，做法同 TNLean 的 `verification/area-law`（`Challenge`、`Solution`、`comparator.json`，`lake comparator`）〔核〕。
- Catalogue 与 `FTQCLeanCert` 的分界：实例定理所在模块的编译时间在家族的上限之内（改动模块 50 秒；单文件 1,000 行〔核〕）就放 Catalogue，否则放 `FTQCLeanCert`，只在发布时构建，结果以声明全名记入账本。
- 本库的声明放在 `namespace FTQC` 里；草图里的名字不带前缀。例外是 ForMathlib 和 ForQICLean：上游候选用目标库的命名空间，否则提 PR 时要全部改名。
- 工具链：`lean-toolchain` 与 QICLean 逐字节相同；QICLean 按发布标签钉；升级时 QICLean 先行（QICLean 的 `docs/UPGRADE_RUNBOOK.md`）。

### 2.6 三个环

- **规格环**：冻结的定义与旗舰陈述（各模块的 `Defs.lean` 和 `Threshold/Statements/`），文件登记在 `spec.lock`，1.0 版不超过 3,000 行，硬上限 5,000 行。范围是腰部声明、旗舰陈述，以及旗舰陈述展开后用到的定义；只有目录在用的构造不冻结。
- **检查环**：可执行的检查器、评估器和它们的可靠性定理，约 10–15 万行〔估〕。
- **证明环**：其余证明，可以重新生成，只长在已登记旗舰或目录条目的依赖锥里。

## 3. 定义

全部规范定义都在 `docs/definitions.md`，是按层分组的未编译草图，小节编号 3.1–3.12。每个定义在那里有唯一的归属模块；本文件只引用，不重复。

| 小节 | 层 | 主要声明 |
|---|---|---|
| 定义 3.1 | Binary | `F2`、`Enum`、`PMat`、`PMat.toMatrix`、`PMat.mul_sound` |
| 定义 3.2 | Pauli | `Pauli`、`Symp`、`PauliString`、`Cliff1`、`Clifford`、`Tableau` |
| 定义 3.3 | MinWeight | `DistProblem`、`wt`、`IsLogical`、`minWt`、`Decoder`、`Corrects`、`IsMinWeight`、`IsClusterHalving` |
| 定义 3.4 | Code | `CSSCode`、`StabCode`、`StabChecks`、`BasedComplex`、`Params`、`LinearCode`、`SubsystemCode`、`IsLDPC` |
| 定义 3.5 | Construct | Repetition、Small、HGP、Surface、GroupAlgebra、BB、LiftedProduct、Koszul、PermLift |
| 定义 3.6 | Circuit | `Instr`、`StabCircuit`、`DecodingStrategy`、`Locations`、`DetectorData`、`dem`、`faultMinWt`、`LossPattern`、`demGiven` |
| 定义 3.7 | Counting | `BadFamily`、`Avoiding`、`enumerator`、`IsLocalStochastic`、`prob_not_avoiding_le` |
| 定义 3.8 | Machine | `Machine`、`AtomArray.Params`、`AtomArray.Op`、`Schedule`、`Compiles`、`compilesB_sound` |
| 定义 3.9 | Semantics | `StabGate`、`StabCircuit.denote`、`records_sound`、`dem_sound_law`、`Encoding`、`StabCode.distance_eq_minWt`、`Gadget.IsExact`、`FaultTolerant` |
| 定义 3.10 | Threshold | 旗舰陈述的写法与假设结构（`Threshold/Statements/`） |
| 定义 3.11 | Resource | 假设账本、资源陈述 |
| 定义 3.12 | 各层 | 草图用到而还没有定义的名字：名字、归属模块、意图 |

ForMathlib、Cert、Catalogue、ForQICLean 四层没有单独的小节；它们的模块行在该文件末尾的“其余四层的模块行”。每个声明的主出处或“设计选择”的归类在文献 4（按层组分为文献 4.1–4.5）。

## 4. 腰部与规格变更

腰部是内核、语义门和定理脊柱之间的全部接口：八个冻结的声明，草图在定义 3.3、3.6–3.9。

| 声明 | 所在层 | 一句话 | 消费者 |
|---|---|---|---|
| `DistProblem` | MinWeight | 约束矩阵 `H`、可观测量矩阵 `L`、把坐标归入“事件”的映射和事件的权重：库里唯一的最小权重问题 | 码、线路、带擦除、手术的最小权重；全部证书 |
| `dem` | Circuit | 线路 + 探测器数据 + 故障位置给出的 `DistProblem`（泡利故障与读出翻转）；`dem_sound_law` 证出之前文档里称它“机制矩阵”（I4） | 解码器、故障最小权重、阈值 |
| `BadFamily` / `Avoiding` | Counting | 有限个“坏”故障位置集 | 每一个阈值定理 |
| `enumerator` | Counting | 坏集族的权重枚举子 | 概率的唯一入口 |
| `IsLocalStochastic` | Counting | 对位置集合的界，每类位置有自己的速率 | 每一个阈值定理 |
| `FaultTolerant` | Semantics | 避开坏集族时，程序的输出分布等于理想分布且不放弃 | 阈值定理 = `FaultTolerant` + 枚举子上界 |
| `Machine` | Machine | 构型、操作、合法性、发出的指令、时长 | 调度检查、移动复杂度、资源账本 |
| `Compiles` | Machine | 调度合法，并逐时刻实现给定线路（允许时刻内不相交载体上的重排） | 从真实调度到故障距离定理的链条 |

- **冻结的含义。** 改动要走陈述审阅，更新 `spec.lock` 的哈希，并重新过一遍对展开后陈述的比较器。
- **第二把钥匙。** 规格文件的改动要两人签字，其中一人是没有参与这次改动的物理学家。
- **陈述卡。** 每个规格定义一页，四项：数学表述、例子、反例、出处（文献 4）；另配一份给不读 Lean 的物理学家读的回译。
- **冻结的次序。** 旗舰陈述不早于它依赖的定义冻结（I5；各陈述的冻结点见路线图 2.2）。
- **稳定性。** 腰部和规格环之外不承诺稳定的 API，与 TNLean 的做法一致〔核〕。

## 5. 信任、账本、证书

### 5.1 四个等级

| 等级 | 可信基 | 形式 | 可否对来源标签标 `\leanok` |
|---|---|---|---|
| **K** 内核 | Lean 内核，三条标准公理 | `theorem`；包括由内核求值一个已证明可靠的检查器而得到的实例定理，以及不含计算的族定理 | 可以 |
| **V** 已验证的检查器 | K，加上 Lean 编译器和运行时 | 没有定理；一条账本行：证书哈希、检查器提交号、`fteval` 的退出状态 | 不可以 |
| **X** 外部 | 求解器、采样、论文表格 | 带出处的账本行；在定理里只能以具名假设的形式出现 | 不可以 |
| **H** 假设 | — | 结构的具名字段，标明可否检验；能检验的挂着检验规程 | — |

评估器对没有任何证据的量打印 U。**只有 K 级叫定理。** 编译后运行的结果永远不通过 `native_decide` 或 `bv_decide` 进入逻辑，哪怕放在隔离的包里也不行：那样每个结果都是一条公理。可靠性在内核里，求值在账本里。

V 级的可信基还包括 `Eval/` 的输入解析：解析错了，账本行说的就是另一个对象。

### 5.2 外来的结果怎样进入

- (a) 论文按论文形式化，带引用和 paper-gap 注记。
- (b) 别的 Lean 开发里证过、本库没有重证或重查的定理是文献：在账本里是一条引用论文的 X 级行，与纸面上证的结果、外部程序算出的结果同样对待。
- (c) 已发表的证书数据（见证向量、搜索迹）可以作为不可信输入喂给本库自己的、验证过的检查器。这是数据，不是代码依赖。
- (d) 一个条目是 K、V、X 还是 H，只看本库自己查过什么；没有“别处已经认证过，所以这里不再认证”的条目。大码的账本从诚实的较低等级起步，本库自己的证书完成后升级；做得到哪一步见 §5.4。

### 5.3 证书格式

格式 1–9 针对 `DistProblem` 或 `PMat`；格式 10 针对调度。

1. **秩**：`A`、`B`、阶梯形 `E`，满足 `E = A·H`、`H = B·E`，`E` 有 r 个主元。检查是两次压缩乘法。
2. **核的基**：`K` 满足 `H·Kᵀ = 0`，加秩证书。
3. **CSS/链条件**：`HX·HZᵀ = 0`，用按位与再数奇偶。
4. **不在行空间里**：对偶见证 `w`，`G·w = 0` 且 `w·v = 1`（2610.03214 的配对）。
5. **上界**：一个见证 `x`，`H x = 0`，权重 ≤ d，加一个证明 `L x ≠ 0` 的对偶见证。
6. **下界，搜索迹**：带对称性根的分支定界树；可靠性是 2607.14091 引理 2 和定理 2 的形式化，自同构群本身也是被检查的数据。
7. **下界，分块**：树的每一块是一条有内核时间预算的 K 级定理，另有一条覆盖引理说各块穷尽了所有根；各块并行。
8. **下界，传递**：沿覆盖或链映射从较小的或符号的复形把下界传过来（2611.21236 用双覆盖组合子对 [[144,12,12]] 的做法；2610.03214 再经逐项矩阵等式把这条下界搬进自己的 GF(2) 表示〔核〕）。
9. **解码结果**：一个修正，连同它的校验子等式和权重。
10. **调度合法性**：不需要证书，直接求值 `Schedule.run`。

检查都设计成对证书大小线性；搜索从不在内核里跑。格式 1–9 的检查器和可靠性定理在 `Cert/`，一种一个模块；格式 10 的求值在 `Machine/Schedule`。生成证书的程序不在可信基里。

### 5.4 可达范围

| | 内容 | 依据 |
|---|---|---|
| **K 级可达** | n 到数千的 n、k、CSS 条件、校验权重、围长、自同构；所有上界；已发表的完整调度的合法性；探测器的确定性；故障最小权重的上界 | 〔估〕，由操作数推算，阶段 0 的基准会改写这一行 |
| **分块后 K 级可达** | 对称约化后的搜索迹在约 10⁹ 个节点以下的下界（按 An–Yang（2610.03214）每步 2.2 秒计约合 70 个单核年；这一行只在每节点开销降到毫秒量级时成立，上限由阶段 2 的内核计时决定）；d = 3 到 7 的存储和小门控件的线路级故障最小权重 | 〔估〕；An–Yang 测得内核重放每步约 2.2 秒，[[144,12,12]] 的两份证明对象分别需约 37 和 44 个单核日（该文注明都是下界）〔核〕 |
| **今天到不了 K 级** | 码率 1/2、n 超过一千的穷举下界：[[1152,580,≤12]] 在权重低于 12 处约有 1.1×10²⁶ 个候选（n = 144、d = 12 时是 1.0×10¹⁶）〔核：重算过〕；另见 §7 第 2 行 | 要靠结构性定理（格式 8） |
| **今天到不了 K 级** | gross 码标准调度的线路级下界 10：K 级只能给出上界（一个显式故障集，复现 2611.08247 的数字），下界是 V 或 X 级 | 〔评〕 |
| **不做** | BP 类解码器的保证；任何数值结论 | — |

等级的定义（§5.1）从阶段 0 起就有（阶段见路线图 2.1）。阶段 2 在 n ≈ 20、40、60 上测故障最小权重证书的内核时间，计时说明入库；对规模的任何承诺，以及哪种规模落在哪个信任等级，都在这次计时之后才定〔评〕。

### 5.5 账本和数据

- 账本在 `data/ledger/`：一行一个（对象，量），字段是值或区间、等级、证据。K 写 Lean 声明全名（声明在 Catalogue 或 `FTQCLeanCert` 里）；V 写证书哈希、检查器提交号、`fteval` 的退出状态；X 写论文和表号；H 写假设字段名。
- `scripts/check_ledger.py` 查三项：K 行的声明存在；V 行的哈希对得上 `data/certs/`；引用别的 Lean 开发的行最高是 X。
- `data/certs/` 里已发表的数据带出处、许可证和哈希，一律当作不可信输入。检查器和可靠性定理在库里；`Eval/` 只有解析、命令行和输出。
- 忠实性规则延伸到硬件。机器卡在 `data/machine-cards/`：每台机器一张，每个参数带出处，起步是 X 级。模型与真实机器不符之处写成 machine-gap 注记，放在 `docs/` 下。
- 2025 年与 2026 年两台机器的数据分开引用，各归各的卡，不合成一组参数。

### 5.6 强制手段

- CI 对每个蓝图挂钩的声明做公理审计（检查程序见 §2.4）。
- 每个旗舰定理在 `verification/` 下有一个目录。其中单文件的 `Challenge.lean` 只依赖 Mathlib、（需要时）QICLean 和规格文件，陈述该定理；`lake comparator` 按 `comparator.json` 核对 `Solution` 证的是同一条陈述，并且只用三条标准公理。
- 每次发布跑 `lake check --paranoid`（Lean 4.35.0 起，内置 `lean4lean`、`nanoda` 等独立内核〔核〕），每个旗舰在独立内核上重放。理由：2026 年官方内核修了多处可靠性问题，其中 4.33.1 的一处可以扩展成 `False` 的证明〔核〕。
- `spec.lock` 记录规格文件的哈希，比较器比对展开后的陈述；改动规格文件的规矩见 §4。

## 6. 上游与约定

**QICLean。** QICLean 只收通用量子信息，不含码、探测器、解码器、原子这些词。候选先在 `ForQICLean/` 里成形，再向 QICLean 提 PR；上游的审阅周期不在关键路径上。U3 在阶段 4，U1 的 PR 在 2027 Q3，U2 在 2027 年内（阶段见路线图 2.1）。

| 项 | 内容 | 为什么属于那里 |
|---|---|---|
| U1 | 规范的泡利算符族，按 `V ⊕ V → ZMod 2` 索引（左和项 = X 部，与 `Symp V` 同一写法；X(a)、Z(b) 的作用取 quant-ph/9608006v5 式 Eq1，文献 4.1）；同态性；与现有定义相等的定理 | 仓库里有五个泡利定义，分成三组，组与组之间没有等式定理：`pauli`（`QICLean/Algebra/SpinCover/Basic.lean`）与 `pauliMatrices`（`QICLean/Channel/LorentzNormalForm/QubitNormalForm.lean`）已由 `pauliMatrices_succ`（`QICLean/Channel/LorentzNormalForm/SpinorAction.lean`）相连；`pauliTensor`（`QICLean/Channel/Entanglement/BellBasis.lean`，已经是 n 比特泡利串）按定义就是 `bellPauli`（同一文件）的张量积；`pauliMatrix`（`QICLean/Channel/Entanglement/QubitRecurrence.lean`）与前两组都没有等式；外加 `weyl`（`QICLean/Channel/Twirl/WeylTwirl.lean`）和 `threePauliKraus`（`QICLean/Kraus/Wielandt/ZeroErrorCapacity.lean`）〔核〕。`Pauli ι` 这个群本身定义在 Pauli 层，QICLean 只收算符族 |
| U2 | 作为 `KrausFamily`（`QICLean/Channel/KrausMap/KrausFamily.lean`〔核〕）值的具名泡利信道和擦除信道；擦除信道取 quant-ph/9701015v2 的定义（文献 4.5）：以概率 ε 换成与计算子空间正交的旗态〔核〕 | 仓库里约十个文件各自处理退极化映射，没有统一入口〔评〕；这一项要和它们对齐，不是另起一套 |
| U3 | 读出作为 `PMF`：`Circuit.outcomeProb` 的打包，和全变差距离 | 每个阈值定理的结论类型；`outcomeProb` 已在 `QICLean/Circuit/Core/Outcome.lean`〔核〕 |

下面三项不在首批：U5、U6 等消费者登记时再做（U5 的消费者是 C1，阶段 7）。

| 项 | 内容 | 消费者 |
|---|---|---|
| U4 | `Circuit.withNoise`：门后和空闲位置上插入 Kraus 族 | `dem_sound_law`（路线图 1 的 A1）；先在 `ForQICLean/` 里，上游 PR 在 `dem_sound_law` 证完之后 |
| U5 | 穿过泡利帧反馈的光锥 | AFT 的传播引理；现有的 `dual_mem_supportedOperators_lightCone` 要求 `IsUnbranched`〔核〕 |
| U6 | Knill–Laflamme：错误乘积 E_a†E_b 张成的子空间（`confusabilitySpan`，名字是设计选择）里每个算符都被码探测，当且仅当存在恢复信道；出处 quant-ph/9604034v1 Thm 3.2，线性闭包 Thm 3.1；陈述形式参照 0904.2557v1 Thm 3（文献 4.1） | 第一个需要恢复信道的定理 |

现在不做：菱形范数、振幅阻尼（等到登记了非泡利噪声的定理）；把 `Circuit.total` 推广到有序幺半群（时长用自然数纳秒就够了〔评〕）；希尔伯特空间上 Clifford 正规化子的一般理论（`Semantics/Pauli` 只陈述它与泡利群自同构的对应，定义 3.2）。

U1 会统一现有的三组、五个定义，是会影响 TNLean 的改动（TNLean 有 1,640 个文件导入 QICLean〔核〕）：按 QICLean 的下游兼容规则，保留一轮 `@[deprecated]` 别名，或者同批提交 TNLean 的标签升级。QICLean 的 `docs/UPGRADE_RUNBOOK.md` 和下游兼容规则现在只写了 TNLean〔核〕，要加上 FTQCLean。

**Mathlib。** Mathlib 的审阅周期不在关键路径上。候选放在 `ForMathlib/`：连通集计数 (Δe)^(s−1)（及含 t 个指定点的形式）和簇覆盖计数（F0；quant-ph/0703264v2 引理 5，文献 4.4）；线性码作为子模及其最小距离。Mathlib 今天没有线性码、泡利或稳定子对象，但有同调复形、映射锥和 Hoeffding 不等式〔核〕；`hammingDist` 已有〔核〕。

**第三方。** 不向第三方的量子纠错库提 PR。

**约定。** 沿用 QICLean 和 TNLean 的约定，这里不重写：`lean-conventions`、忠实性规则及其标记、paper-gap 注记、蓝图规范、单文件和编译时间的上限、不写测试夹具。本库特有的只有四样：腰部与第二把钥匙（§4）、账本与证书格式（§5）、QICLean 线（§2）、I4 的白名单。先写注记再写证明：一条来源定理的 paper-gap 注记在它的证明动工之前起草。引用格式、版本与许可的依据、蓝图章节的次序见文献 1–2。

与家族约定有两处出入：

- TNLean 的 `docs/related_libraries.md` 为别的 Lean 库设衔接文件（bridge file）的做法〔核〕，本库不沿用（I8）。
- 实例测试由 `fteval` 在 CI 里对 `data/` 的文件跑，居留元写成带蓝图条目的实例定理；这样不违反家族“不写测试夹具”的规则〔核〕。

## 7. 现有工作

概况：六个开发（其中五个有稳定子码对象），已知五条工具链（v4.30.0、v4.33.1、v4.34.0、v4.35.0、v4.36.0-rc2；PC-QEC 的 Lean 版本没有公布），五种结构上不同、不经对应定理不能互换的稳定子码定义〔核〕。逐项如下。

1. QECLean（2611.21236）：Lean v4.36.0-rc2，三条标准公理，约 5.7 万行加约 31 万行证书〔核〕；静态码族，其中 [[144,12,12]] 的下界用双覆盖组合子传递。
2. An–Yang（2610.03214）：Lean v4.34.0〔核〕；GF(2) 证书，五条把它们连到 Lean-QEC 的定理，和从 QECLean 搬来的 [[144,12,12]] 下界〔核〕；该文说明 n = 1152 的下界是“计算而不是证书”，n = 2304 的上下界都不是内核断言〔核〕。
3. Lean-QEC（2605.16523）：Lean v4.30.0；用 `bv_decide` 和 `native_decide`〔核〕。
4. QECert（2611.05047）：Lean v4.33.1〔核〕；子空间码、Knill–Laflamme、“物理距离 = 代数距离”〔评〕；Bravyi–Kitaev 魔术态蒸馏的阈值结果、局域随机输入噪声下的蒸馏界、一族好码上的横向 CCZ〔核〕。
5. PC-QEC（2611.12985）：Lean 版本没有公布；有线路级距离，Lean 部分是串行表面码和环面码、单线故障，其余靠 OCaml 检查器〔核〕。2611.09822：动态线路的库，语义没有读全〔未〕。
6. 机器一侧：QCCDCert（2611.23469）是 Lean 里验证过的、对硬件参数化的离子穿梭编译器；Weaver（2409.07870）有可执行的移动与等价检查器，未经机器检验；2025 年有一篇硕士论文在 Lean 里写了不交叉的定义〔核〕。
7. 探测器误差模型：纸面上的 Stim 语义（2603.20127）、等式理论（2606.14677）、MerLean（2602.16554）里的 `DetectorCollection` 与 `spacetimeFaultDistance`〔评〕；MerLean 的时空故障距离定理以下界为假设〔核〕；2611.20501 报告了三个生产工具链里的六处探测器误差模型缺陷〔核〕。
8. 阈值与尾界：2607.13062 在 Lean 里为推测式窗口解码证了一个以一条归约假设为条件的 Peierls 型尾界〔核〕；2602.20238 在纸面上严格证明了表面码上并查集解码器在线路级局部随机噪声下的阈值，p_th > 6.6×10⁻²⁵/ξ，是常数线的参照点〔核〕。
9. 丢失与泄漏：2603.04156v3（Pauli Envelope）对任意丢失律证明逻辑错误率不超过泡利包络上的失败概率（Thm 1）；Mid-SWAP 表面码上 Envelope-MLE 的丢失距离 d_loss ∼ d（Thm 3）、Envelope-Matching 的 d_loss ∼ 2d/3（Thm 4）；相关丢失见 Lemma 10、Thm 9；阈值来自线路级模拟〔核〕（文献 4.5）。quant-ph/0511065v5（Aliferis–Terhal）证明了局部泄漏故障的阈值定理，经泄漏约化单元归为普通故障（Lemma 2、Thm 1）；同一结果见 quant-ph/0703230v2 定理 6〔核〕（文献 6）。
10. 资源估计与自动形式化：2607.14082 在 Lean 里做了逻辑层的资源估计〔核〕；另一个针对中性原子 Shor 估计的项目只在搜索摘要层面见到〔未〕；Nielsen–Chuang 的自动形式化（2609.05157、2612.02353）把阈值定理留在范围之外〔核〕。

已有、须引用的：探测器误差模型的纸面语义（第 7 行）；子空间码、Knill–Laflamme、“物理距离 = 代数距离”的 Lean 版本（第 4 行，含义定理 I、II 要引用）；离子穿梭和原子移动的检查器（第 6 行）；连通集计数（quant-ph/0703264v2 引理 5〔核〕）。

检索之后没有找到机器检验的容错（存储或计算）阈值定理或算法容错定理〔核：检索级〕；相邻的已有结果是第 4 行的蒸馏结果和横向 CCZ。本库书本层自己的级联阈值定理见 §9，以固定片段的六条性质为条件，具体控件还没有全部满足它们。其余“没有找到机器检验的版本”的记录在路线图 1 阶梯各行的“数学状态”里。这些开发的结果按 §5.2 进入，不导入（I8）。

## 8. 风险与不做的事

未核实的事项和未决的问题不在这里，列在路线图 4。

**技术风险。**

| 风险 | 预警信号 | 对策 |
|---|---|---|
| 内核做不了 n ≥ 100 的故障最小权重 | n ≈ 40 时超过 24 小时 | 等级的定义从一开始就有；哪种规模落在哪一级，阶段 2 的计时之后才定；太慢则 n ≥ 40 的数一律按 V 级带标签发布，转向族定理和对称约化 |
| 两个世界（平坦表示与 QICLean `Circuit`；组合与语义）各自漂移 | 含义定理落后于内核超过一个季度 | 含义定理有日期（路线图 1：I 在 2027 Q2，II 在 2027 Q3，`records_sound` 在 2027 年内，`dem_sound_law` 在 2027 Q3–Q4）；物理词只给有含义定理的定义 |
| 丢失模型对真实机器不对 | 数据里有非局域相关 | 丢失三型从第一次提交起就在规格里（`LocClass` 的丢失类别、`LossPattern` 的三个字段）；每个假设标明可否检验；条件模型而非线性模型 |
| C1 的日期取决于它的 paper-gap 注记（路线图 1 的 C1 行），注记拖期 | 阶段 4 出口时注记还没有写定 | C1 的陈述在注记写定之前不冻结；C1、C2 的目标期随注记重定；结论只记在 `docs/paper-gaps/` |
| 三个库的同步：QICLean 的 Circuit、Sites 模块变动 | 一次版本升级耗费两个工程周以上 | 只有 [Q] 层导入 QICLean；十来个接口名字冻结 |
| 认证常数到不了有用的量级 | 2028 Q2 复现不了 Fowler 型计数 | 结局预先定好（2029 Q2）：在 p ≥ 10⁻⁴ 成立的认证的线路级陈述；或者相对同一模型的并集界改进不到 100 倍，记为障碍结果。中途检查（2028 Q4）只要求 D1 机器检验并报告改进倍数；不到 10 倍就提前转向障碍结果 |
| 自建静态层挤占脊柱 | F2 的 `Solution` 的导入闭包里出现只属于阶段 1b 的模块 | 阶段 1a、1b 分开；F2 不依赖 1b，由闭包断言检查 |
| 重型证书的内核时间拖垮默认构建 | 实例定理所在模块的编译时间超过家族的上限 | 放进非默认的 `FTQCLeanCert`，只在发布时构建 |
| `fteval` 的链接成本没有量过〔未〕 | 阶段 0 的实测结果 | 阶段 0 量链接时间；规则 R3 已把 Counting 和 Catalogue 挡在 `Eval` 的导入闭包之外 |

**不做。** 渐近好码理论；解码器动物园；BP 或神经解码器的定理；数值模拟器；重新判定培育（cultivation）的故障距离（2026 年 9 月已有解析结果和精确确认〔核〕）；不定长的自适应协议；Floquet 码（推迟）；泄漏（作为具名假设进入，模型以后按 quant-ph/0511065v5 再加）。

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
