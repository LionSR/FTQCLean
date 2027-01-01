# One shared core for FTQCLean: inventory, canonical choices, migration

> **Post-merge status (December 2026):** Historical snapshot from 2026-12-23 prior to merging the
> feature branches. All branches inventoried below—except the superseded
> `codex/pr-195-gkp-integration`—have since been merged onto `main` (8,052 reachable modules;
> `ForMathlib/` has 279 modules with zero non-`ForMathlib` `FTQCLean` imports, including `ForMathlib/Combinatorics/Latin/Vizing.lean`,
> `GroupTheory/SLThreeGap.lean`, `ForMathlib/Combinatorics/Walks/SitePercolation.lean`, and the tight `K(d)` connected-set bounds in
> `ForMathlib/Combinatorics/Walks/ConnectedSetCount.lean`). The structural inventory
> and long-term deduplication notes below are retained for reference.

Audit of 2026-12-23: which definition each development uses, which one is canonical, and how each
branch moves onto it. Cluster J (§3) and §2.1 concern the Aharonov–Ben-Or development.

Read-only audit of 2026-12-23. Sources: `origin/main` (239f5bfd, 2,851 Lean files) and the remote
branches named below, read with `git grep` / `git show` / `git diff`. Nothing was compiled; every
statement about a definition is from its signature. Line numbers are those of `origin/main` unless a
branch is named. "ours" = `claude/affectionate-franklin-3fzvmv` (3,528 files; 680 added, 349 modified
against main).

## 0. Findings in one page

1. **The branches are not symmetric.** ours, `claude/beautiful-noether-k0j2ue` (ABO, 81 commits) and
   `claude/serene-newton-zqkayw` (Fowler, 23 commits) are fast-forwards of main. `astra/*` and
   `lean/abo-comparator-coherence` are 2 commits behind main. `claude/funny-goodall-ih2cwq`,
   `codex/pr-195-gkp-integration` and `claude/clever-franklin-7dxeyh` forked 1,566 commits ago.
   `beautiful-noether` contains all of `astra/abo-physical-threshold` plus 20 commits that merge its
   2,025 flat ABO modules into 279 topical ones: it is the ABO branch to align with.
2. **Main already has one core at both ends, used by every branch unchanged**:
   Pauli/stabilizer objects at the bottom (`GenPauli`, `Symp`, `StabCode`, `CSSCode`, `QCode`) and the
   threshold interface at the top (`NoisyCircuit`, `AdvNoise`, `LevelReduction`, `IsLocalStochastic`).
   `git diff` of these files against main is empty on ours, both ABO branches and both surface branches.
3. **The middle is where the parallel centres are**: the circuit, the operator family, the code of a
   block, the gadget table and "is fault tolerant", the noise realization. Main itself has several of
   each (32 structures named `…Circuit/Spec/Prog`, 18 named `…Realization`, 12 named `…Level`); ours
   raised that to 47 / 27 / 22; ABO added an independent stack (`Ports`/`Alphabet`/`Net`/`Book`/`Coding`).
4. **Most of what our branch calls its own frameworks is not a second core.** `HilbertMB`, `MemTower`,
   `CSSTower`, `BitTower`, `STower`, `QSpec` are namespaces of main that we extended (HilbertMB: 39 → 272
   files). `QHam`, `Kit`, `MFKit`, `MeasKit`, `StabKit`, AGP and `PlanarCode` are new, but each is built on
   main's types and (except Fowler, which has no levels) ends in `LevelReduces`/`AdvNoise`. The real
   duplications are listed in §1.11.
5. **Three true conflicts need the user** (§5): the Fowler circuit threshold exists twice at the same
   path; ABO's gadget stack and ours cannot be one structure soon; the old flat ABO layout is edited by
   three branches while a fourth deleted it.

## 1. Concept inventory

Columns: definition (file:line on main unless marked) · users = files mentioning the name on
main / ours / ABO (beautiful-noether) / surface (astra) / funny-goodall.

### 1.1 Systems, registers, Pauli operators
| definition | where | users |
|---|---|---|
| `GenPauli ι φ` (the one Pauli type; qubit, qudit, field, even field are abbrevs) | `Pauli/Basic.lean:57`; `Pauli` `Pauli/Qubit.lean:48`; `QuditPauli`, `FieldPauli`, `EvenFieldPauli` `Pauli/Qudit.lean:52,57,63` | `Pauli` 733 / 999 / 730 / 838 / 1030 |
| `Symp ι K := ι ⊕ ι → K` | `Symplectic/Basic.lean:53` | 302 / 348 / 302 / 302 / 534 |
| `Pauli.toMatrix` (the only bridge to `ℂ`) | `Pauli/Matrix/Qubit.lean:92`, `Qudit.lean:92,218,309` | — |
| register as a product: `∀ i, X i`, `ι → F2`; `ManyBody.Config X`, `QubitSystem`, `LossSystem` | QICLean `ManyBody/Sites`; `Semantics/CircuitBridge.lean:100,1888` | `ManyBody.` 106 / 110 / 79 / 106 / 278 |
| ABO: `Ports`, `Wire A Q := A → Q`, `side`, `grid`, `words` | beautiful-noether `FT/AharonovBenOr/Network/Circuit/Substitution.lean:35–60` | ABO only |
| ours: `Cfg L Q := (L → Bool) × (Q → F2)` (cells + qubits) | `FT/Tower/Coherent/Clifford/CoherentClifford.lean:79` (main) | 150+ files of `FT/Hamiltonian` |

All identical on every branch. `Ports` is a bundled `Fintype`+`DecidableEq` type; `Wire A Q` is the
function register `A → Q` of every other development: a special case in other notation, not a new notion.

### 1.2 Stabilizer, CSS, subsystem codes; logical operators; distance
| definition | where | users |
|---|---|---|
| `StabCode ι` | `Stabilizer/Basic.lean:54` | 230 / 311 / 230 / 235 / 266 |
| `CSSCode ι`, `CSSCode.toStabCode` | `Stabilizer/CSS.lean:70,168` | 233 / 257 / 233 / 240 / 420 |
| `SubsystemCode ι` | `Stabilizer/CodeFamilies/Subsystem.lean:98` | 6 everywhere (10 funny) |
| `QuditStabCode`, `FieldStabCode`, `EvenFieldStabCode`, `EAQECC`, `QConvCode` | `Stabilizer/Qudit/Prime.lean:364`, `PrimePower.lean:220`, `EvenField.lean:223`, `EAQECC.lean:741`, `Convolutional.lean:553` | ABO uses `FieldStabCode` |
| `StabCode.LogicalFrame`, `StabCode.Frame`, `ZeroState` | `Stabilizer/Logical.lean:56`, `Frame.lean:55`, `Hilbert/Encoder.lean:53` | `LogicalFrame` 54 / 74 / 54 / 54 / 59 |
| `StabCode.normalizer`, `DistGE`, `distance` | `Stabilizer/Normalizer.lean:50`, `Distance.lean:141,151` | — |
| `QCode n := Submodule ℂ (n → ℂ)`, `Detects`, `Corrects`, `DistGE`, `distance`, `HasParams` | `Quantum/Code/Basic.lean:53,115,143`, `Distance.lean:64,161,241` | 100 / 160 / 100 / 100 / 96 |
| `StabCode.codeSpace : QCode (ι → F2)` (the bridge) | `Stabilizer/Hilbert/CodeSpace.lean:154` | — |
| `DistProblem Con Obs ι`, `IsLogical`, `DistGE` (minimum-weight problem of a check matrix) | `FT/Counting/Peierls.lean:307,319,324` | 69 / 75 / 69 / 99 / 28 |
| `HilbertMB.BlockCode Y Lb Rb` (unitary \*-decoder + filters) | `FT/ExRec/Hilbert/BlockCode.lean:278` | 29 / 123 / 29 / 29 / 30 |
| ABO `Coding Q S` (isometry `encode`, TP family `decode`, a `Boundary`) | beautiful-noether `FT/AharonovBenOr/Network/Circuit/Occurrences.lean:38` | ABO only |
| ours `WCode`, `BCode` (a pair of `BlockCode`s: qubit block and bit block) | ours `FT/MeasurementFree/Universal/TwoCode/Compile.lean`, `FT/MFGeneral/BitRead.lean` | ours only |
| `FrameGadgets.DistGE` | `FT/Gadget/FrameGadgets.lean:159` | local duplicate of `StabCode.DistGE` on a submodule |

Relations: `CSSCode ⊂ StabCode` (by `toStabCode`), `StabCode → QCode` (by `codeSpace`). `BlockCode` is a
`QCode` with a chosen unitary decoder (code space = image of `Dᴴ` on `Lb × {zero}`); `Coding` is the
same data with an isometry and a measuring decoder instead of a unitary. `WCode`/`BCode` are
`Bool`-indexed families of `BlockCode`. No bridge `StabCode → BlockCode` exists as a general
definition; each tower builds its own (Steane, Bacon–Shor, `stabKit`).

### 1.3 Circuits, locations, layers, schedules, classical control, records
| definition | where | users / size |
|---|---|---|
| QICLean `Circuit Γ G X Z` (adaptive: `done`, `step L next`), `Layer`, `Geometry`, `GateFamily`, `Interpretation` | QICLean `Circuit/Core/Circuit.lean:64`, `Layer.lean:55,94`; 6,020 lines | 7 FTQCLean files |
| `CircuitInstr ι`, `FlatCircuit ι := List (CircuitInstr ι)` (stabilizer circuits; `gate`, `mpp`) | `Circuit/Dem.lean:86,94`; denotation into QICLean in `Semantics/CircuitBridge.lean` (2,519 lines) | 95 / 121 / 95 / 95 / 27 |
| `Moment`, `MomentCircuit`, `Machine`, `Schedule` | `Machine/Schedule.lean:163,166,923,946` | few |
| `LocCircuit`, `LocKind` | `FT/Noise/Location/Circuit.lean:61`, `Kind.lean:28` | 6–7 everywhere |
| `HilbertStrip.StripCircuit n L Out` (isometries on one register) | `FT/ExRec/Hilbert/LevelReduction.lean:280` | 18 / 32 |
| `ChCircuit n L Out` (projective instruments) | `FT/ExRec/Hilbert/ChannelCircuit.lean:309` | 6 / 24 |
| `CMCircuit n L M Out` (instruments + noiseless classical memory) | `FT/ExRec/Hilbert/Memory/ClassicalMemory.lean:398` | 10 / 59 |
| Pauli-frame chain `BitTower.BitCircuit` ⊂ `CSSTower.Circuit` ⊂ `HTower.Circuit` ⊂ `STower.Circuit`; `FCircuit` (feed-forward), `ACircuit`, `UCirc` | `FT/Tower/BitCircuit/Circuit.lean:602`, `PauliCircuit.lean:311`, `HadamardCircuit.lean:306`, `PhaseCircuit.lean:195`, `MagicTower.lean:82`, `AdaptiveThreshold.lean:85`, `BaconShor5Universal.lean:237` | `CSSTower` 121 / 365; `STower` 71 / 181; `FCircuit` 29 / 113 |
| measurement-free: `MOp`, `Circuit`, `MInstr`, `MCircuit`, `QSpec`, `GSpec`, `DSpec`, `ASpec` | `FT/MeasurementFree/QuantumModel.lean:90,427`, `CoherentTower.lean:104,875`, `FT/ExRec/Hilbert/Memory/Compile.lean:351`, … | `QSpec` 10 / 57 |
| extraction schedules `Sched V`, `TSched V T`; `Valid`, `IsProper` | `FT/CircuitMemory/Extraction.lean:52`, `FT/CircuitMemory/TimeVarying/Extraction.lean:39`, `FT/ConstantOverhead/Protocol/ExtractionSchedule.lean:38`, `FT/CircuitMemory/CSSExtractionSchedule.lean:48` | 36 (`TVExtraction`) |
| addressed histories `Gate X`, `Step X`, `Slot`, clocks (written for ABO) | `Circuit/AddressedFaultSupport.lean:21`, `AddressedFaultHistory.lean:20`, … | flat ABO on main / ours / astra |
| other one-off `Circuit`s | `FT/Noise/Architecture/FrameRefinement.lean:246`, `FT/Threshold/Postselection/PostSelectDag.lean` (ours), `FT/Threshold/Steane/Syndrome/ScheduledEC.lean:92`, `BaconShorCircuits.lean:605` | local |
| **ours, new**: `Kit.Alphabet`, `Kit.Prog`, `Kit.ACircuit` | ours `FT/Generic/Kit/Base.lean:203,233` | 67 downstream modules |
| **ours, new**: `WLoc`, `WSpec`, `WGad`, `MLoc`, `MRun`, `CTSpec`; `TSpec`, `LSpec`†, `MCircuit`, `LCircuit`, `ACircuit` (`FT/Universal`); `FCirc`; `UnitaryModel.Circuit`; `ParallelSched`†, `PlanarCode.Gate`; `PulseOp` | ours `FT/MFUniversal`, `FT/MFGeneral`, `FT/Universal`, `FT/LineCP5`, `FT/FowlerCircuit/LayeredCircuit.lean:50`, `FT/NeutralAtoms` | ours only |
| **ABO, new**: `Alphabet Q`, `Net G J A B` (`gate`, `thenDo`, `both`, `wires`), `Hardware`, `Program`, `Layout`, `Book` | beautiful-noether `FT/AharonovBenOr/Network/Circuit/Substitution.lean:612,619,628,808`, `FT/AharonovBenOr/Network/Induction/RegisterPrograms.lean` | ~230 ABO files |
| **serene, new**: `TimedOp`, `TimedCircuit` (steps with idles; `flat : FlatCircuit`) | serene `Circuit/Timed.lean` (393 lines) | serene Fowler files |
| **surface, new**: `Instrument n m`, `Act`, `Gadget`, `Program`, `Circuit` | astra `FT/Surface/Register/Instrument.lean`, `FT/Surface/Register/Gadget.lean`, `FT/Surface/Register/Parallel/Adaptive.lean`, `FT/Surface/Register/Thresholds/CliffordT.lean` | astra `FT/Surface*` (929 files) |

Relations. `StripCircuit ⊂ ChCircuit ⊂ CMCircuit` (unitary ⊂ instrument ⊂ instrument with memory;
`ChCircuit.shadow`, `Prog.cm0` are the existing maps). `Kit.Prog` is a `CMCircuit` whose locations are
placed letters of an alphabet (`Prog.cm0` produces the `CMCircuit`). The Pauli-frame chain is a chain of
`extends`. `ParallelSched V A B` is `Sched V` with `W = 4` and disjointness fields; `TimedCircuit` is the
general object of which both are schedules. `Net` is a string diagram of trace-preserving Kraus
families with typed input/output ports and **no classical control**; `CMCircuit`/`Prog` have classical
control and **square letters only**. QICLean's `Circuit` has both (outcome-dependent continuation, and
`X ≠ Y` basis types) and nobody's gadget stack uses it.

### 1.4 Kraus maps, channels, instruments
| definition | where | users |
|---|---|---|
| QICLean `KrausFamily α β` (`Index`, `op : Index → Matrix β α ℂ`), `IsTP`, `comp`, `prod`, `reindex`, `map` | QICLean `Channel/KrausMap/KrausFamily.lean:55` | 166 / 173 / 240 / 170 / 172 |
| recorded/branching instruments `bind`, `onOutcome`, `readAfter`, `discardWork` | `Circuit/RecordedKraus.lean:28`, `QuantumRecordInstrument.lean:68,118`, `ProjectiveRecord.lean:24,53` | ABO, surface |
| `HilbertStrip.KFam X` (`idx`, `op : idx → Matrix X X ℂ`), `IsTP`, `app`, `IsProj` | `FT/ExRec/Hilbert/LevelReduction.lean:107`, `FT/ExRec/Hilbert/ChannelCircuit.lean:91` | 27 / 80 |
| `CKFam X M` (family + memory update) | `FT/ExRec/Hilbert/Memory/ClassicalMemory.lean:92` | with `CMCircuit` |
| ABO `Device Q A B := KrausFamily (Wire A Q) (Wire B Q)`, `SupportedChannel` | beautiful-noether `Substitution.lean:60`, `FT/AharonovBenOr/Foundation/SupportedChannel.lean` | ABO |
| surface `Instrument n m` | astra `FT/Surface/Register/Instrument.lean` | surface |

`KFam X` is `KrausFamily X X` field for field (up to the transpose-free index order); there is no
bridge lemma anywhere. 360 modules (167,000 lines) of ours sit downstream of the file that defines it.

### 1.5 Noise models
| definition | where | users |
|---|---|---|
| `faultWeight`, `IsLocalStochastic w p` | `FT/Noise/Models/LocalStochastic.lean:56,101` | 189 / 206 / 190 / 258 / 225 |
| `basicFaultWeight`, `exclusiveWeight`, `IsLocallyBounded` (amplitudes) | `FT/Noise/Models/BasicModel.lean:32`, `Exclusive.lean:52`, `Amplitude.lean:44` | — |
| `NoisyCircuit Loc Out` (realizations per fault path), `AdvNoise N I` (adversarial local stochastic, hidden variable) | `FT/Threshold/Noise/NoisyCircuit.lean:56,82` | `AdvNoise` 111 / 169 / 111 / 111 / 140 |
| `BadFamily`, `enumerator`, `halfBad` (Peierls counting) | `FT/Counting/Peierls/BadFamily.lean` | surface, toric, Fowler |
| `FaultModel c` (elementary Pauli+readout mechanisms of a `FlatCircuit`), `DetectorData` | `Circuit/Dem.lean:592,684` | 19 / 27 / 19 / 19 / 9 |
| `FaultRecordLaw Loc Ω` | `FT/Threshold/Noise/CorrelatedFactory.lean:25` | surface, ABO factories |
| CP fault paths: `Realization`, `LocalRealization`, `AnyLocalRealization` — once each for `StripCircuit`, `ChCircuit`, `CMCircuit`, plus `ViewRealization`; `MBSim.Realization`, `StripSim.Realization` | `FT/ExRec/Hilbert/LevelReduction.lean:340,730`, `FT/ExRec/Hilbert/LocalNoise.lean:191,209`, `FT/ExRec/Hilbert/ChannelCircuit.lean:358,466,472`, `FT/ExRec/Hilbert/Memory/ClassicalMemory.lean:467,663,669`, `FT/ExRec/Hilbert/Memory/ViewNoise.lean:97,183,189`, `FT/ExRec/Hilbert/MultiBlock.lean:338` | 18 structures on main |
| ours add: `CohRealization`, `CohLocalRealization`, `AnyCohRealization`, `EnvRealization`, `AnyEnvRealization`, `JointRealization`, `MFReal`, `CPReal`, `GadReal…` | ours `FT/MeasurementFree/Universal/Wires/Coherent.lean`, `FT/ExRec/SharedEnvironment/Base.lean`, `FT/Universal/JointInput.lean`, `FT/MeasurementFree/CPModel.lean`, `ClassicalCPTower.lean` | 27 structures on ours |
| coherent / Hamiltonian on main: `CoherentNoise D H`, `AKPNoise`, `DDNoise` (bit circuits); `QNoise D H q`, `QAKPNoise`, `QDDNoise` (`STower`); `FFNoise lv H`; `NonMarkovianModel.Model Q B` (`HS`, `HB`, `HT`) | `FT/Tower/Coherent.lean:940`, `FT/Tower/Coherent/AKP.lean:645`, `DecoupledWaits.lean:521`, `CoherentClifford.lean:225`, `FT/Tower/Coherent/Clifford/AKP.lean:601`, `FT/Tower/Coherent/Clifford/DD.lean:461`, `FT/Tower/Coherent/FeedForward.lean:326`, `FT/Hamiltonian/NonMarkovian/Model.lean:122` | 9 structures on main |
| ours add: `QHam.HamModel D H r`, `HamModelReg`†, `FFHamModel`†, `FFHamModelReg`†, `SpanHam`†, `BathMixture`; `Kit.HamModel`; `UNoise` (twice), `DiamNoise`, `KNoise`, `UDiamNoise`, `UKNoise`, `ChanNoise` | ours `FT/Hamiltonian/Model.lean:58`, `RegAllModel.lean`, `MagicModel.lean`, `RegAllFFModel.lean`, `General157Model.lean`, `MixedBath.lean`, `FT/Generic/NoiseThresholds/HamiltonianModel.lean:227`, `FT/Hamiltonian/Coherent/UnitaryNoise.lean`, `FT/LineCP5/*`, `FT/Tower/Coherent/ChannelNoise.lean` | 24 structures on ours |
| ABO: `Hardware G J` (a TP replacement per location), `Net.path h` (span of operators with the marked locations free), `PostGate`/joint noise, `Replay` | beautiful-noether `Substitution.lean:628,650`, `FT/AharonovBenOr/Network/Response/JointNoise.lean`, `FT/AharonovBenOr/Threshold/Replay/ReplayedNoise.lean` | ABO |
| serene: timed depolarizing noise, push-forward of laws | serene `FT/Noise/Models/TimedDepolarizing.lean`, `Pushforward.lean`, `EventProb.lean` | serene Fowler |
| ours: `OpRates` (per-operation rates) | ours `FT/FowlerCircuit/OperationNoise.lean` | ours Fowler |
| leakage and loss: `IsLRU`, `leakProj`, `resetLRU`, `qubitLeakChannel`; `LossPattern`, `CorrectsErasure`, `superchecks`; `LossSystem`; `KrausFamily.IsErasures` | `FT/Noise/Models/NoiseModels.lean:393–773`, `Circuit/Loss.lean:132,210,440`, `Semantics/CircuitBridge.lean:1888`, `Semantics/LossSemantics.lean`, `Quantum/Channel/Noise.lean:270` | identical on all branches |

Relations. Everything stochastic is (or pushes forward to) `IsLocalStochastic`; `AdvNoise` is the
closure needed for level reduction, with independent noise as `AdvNoise.ofIndependent`. Each
`…Realization` family is the same idea (operators arbitrary at the locations of `Φ`, ideal elsewhere,
joint with an environment) restated per circuit type; each is packaged into a `NoisyCircuit` by a
`noisy…` definition. `QNoise` is the discrete-location form of what `HamModel` derives from a
Hamiltonian (the content of Theorem 15.6); the two `HamModel`s of ours are the same fields over two
circuit types (`STower.Circuit` and `Kit.ACircuit`). ABO's `Net.path h` is the environment-free form of
a realization: the span of all operators that are arbitrary on the marked locations.

### 1.6 Decoders and ideal decoders
| definition | where | users |
|---|---|---|
| `Decoder P`, `ErasureDecoder P` (syndrome → correction for a `DistProblem`) | `FT/Counting/Peierls.lean:441,569` | toric, surface, Fowler |
| `DecoderSpec M δ` (Pauli-frame decoder of a check family) | `FT/ExRec/Generic.lean:285` | 5 |
| `QCode.IdealDecoder C t L` (Definition 10.5: decoder with filters, on a `QCode`) | `FT/Gadget/StabilizerCode/Gadgets.lean:550` | 23 / 43 |
| `BlockCode.D`, `filt` (the same in decoded coordinates, unitary) | `FT/ExRec/Hilbert/BlockCode.lean:278`; bridge `IsStarDecoderOf` `FT/ExRec/Hilbert/ProtocolSim.lean:74` | 29 / 123 |
| ABO `Coding.decode`, `Coding.report`; `Reader`, `Terminal` | beautiful-noether `Occurrences.lean:38`, `FT/AharonovBenOr/Network/Read/RecursiveReadout.lean` | ABO |
| ours `IsCircuitDecoder`, `IsSpanDecoder`, `IsFFDecoder`, `IsRegDecoder` (Lemma 15.7 hypotheses) | ours `FT/Hamiltonian/*157*` | ours |
| serene `IsMatchingDecoder`, `MinCostDecoder`, `DecoderLaw` | serene `FT/Surface/FowlerCircuit/Threshold.lean`, `FT/Decoding/Matching/MinCostDecoder.lean`, `FT/Decoding/DecoderLaw.lean` | serene |

`IdealDecoder` and `BlockCode` are bridged on main (`IsStarDecoderOf`). `Decoder` (classical, on
syndromes) is a different notion from the ideal decoder (a quantum map used in proofs) and both stay.

### 1.7 ExRecs: good, bad, malignant
| definition | where |
|---|---|
| Pauli frame: `ECGadget`, `GateGadget`, `PrepGadget`, `MeasGadget`, `…exRec`, `…ExRecCorrect`, `Located`, `Malignant` | `FT/ExRec/Generic.lean:195–482` (803 modules downstream on ours) |
| circuits of exRecs: `LocatedProtocol`, `Branches`, `LogicalFaults`, `GoodCorrect`, `ExRecSizeLE` | `FT/ExRec/Simulation.lean:95–515`; multi-block `FT/ExRec/MultiBlock.lean`, `MultiBlockSimulation.lean` |
| bad rectangles: `exRec`, `inExRec` | `FT/ExRec/BadRectangles.lean:132,380`, `MultiBlock.lean:133,331` |
| Hilbert: `IsBenign`, `IsMalignant`, `HilbertMB.Malignant`, `GoodData`, `GoodDataCh`, `GoodLoc` | `FT/ExRec/Hilbert/Correct.lean:1064,1071`, `FT/ExRec/Hilbert/Benign.lean:158`, `FT/ExRec/Hilbert/PerBlock.lean:167`, `FT/ExRec/Hilbert/ChannelLevel.lean:199`, `FT/ExRec/Hilbert/Memory/Sim.lean:231` |
| the interface: `LevelReduction.bad`, `.malignant`, `.exists_disjoint_witness` | `FT/Threshold/Reduction/LevelReduction.lean:72` |
| one-off: `PhaseCodeThreshold.ExRec`, `exRecBad`, `MalignantCounts` | `FT/Noise/BiasedNoise/PhaseCodeThreshold.lean:650`, `FT/Gadget/ThresholdTheorem.lean:213`, `FT/Gadget/MalignantCounts.lean` |
| ours: AGP `Spec`, `Cert`, `Pic`, `Step`; `PostSelect.ExRec`; `CohGoodData`, `LevelWitnessMal`† | ours `FT/Threshold/AGP/Malignant/OneBlock.lean`, `OneBlockReduction.lean`, `FT/Threshold/Postselection/PostSelectExRec.lean`, `FT/MeasurementFree/Universal/TwoCode/Simulation.lean`, `FT/ExRec/Hilbert/MalTower.lean` |
| ABO: bad rectangles, `Book.LocalRule`, `Schedule`, `Procedure`, `Repair` | beautiful-noether `FT/AharonovBenOr/Foundation/BadRectangles.lean`, `Substitution.lean:817`, `FT/AharonovBenOr/Network/Induction/Threshold.lean` |

All of main's and ours' variants deliver the three fields of `LevelReduction`. ABO's does not: its
level reduction is a namespace `FTQCLean.AharonovBenOr.LevelReduction` (the name collides with the
shared structure; 2 ABO files mention the shared one).

### 1.8 Gadgets, level reduction, concatenated towers
| definition | where | users |
|---|---|---|
| FT properties on a `QCode`: `IsFTGate`, `IsFTPrep`, `IsFTEC`, `IsFTBlockGate`, `IsFTConv`, `FTProtocol C t L N₀` (gates universal on `N₀` or more blocks, default `0`), `BranchGadget` | `FT/Gadget/StabilizerCode/Gadgets.lean:659,670,697`, `MultiBlock.lean:436`, `Protocol.lean:66,102,220` | `FTProtocol` 29 / 39 |
| the same in decoded coordinates: `BlockCode.IsGab`, `IsECb`, `IsGaMB`, `IsGabP`, `IsGaMBP`, `FTSpec` | `FT/ExRec/Hilbert/BlockCode.lean:311,321,466`, `FT/ExRec/Hilbert/PerBlockCode.lean:252,264`, `FT/ExRec/Hilbert/PerBlockProtocol.lean:478` | — |
| stabilizer / CSS instances: `StabProtocol.*Branch`, `CSSProtocol.*Branch` | `FT/Gadget/StabilizerCode/StabProtocol.lean`, `CSSProtocol.lean` | ours `Magic133*` |
| `LocGadget Q Loc W` | `FT/Gadget/Hilbert/Lift.lean:103` | 24 / 34 |
| levels: `HilbertLevel`, `ChLevel`, `CMLevel`, `CMLevelV`, `LevelWitness`, `ChWitness` | `FT/ExRec/Hilbert/CPTower.lean:82,115`, `FT/ExRec/Hilbert/ChannelCircuit.lean:651`, `FT/ExRec/Hilbert/Memory/ClassicalMemory.lean:725`, `FT/ExRec/Hilbert/Memory/ViewNoise.lean:262`, `FT/ExRec/Hilbert/ChannelLevel.lean:413` | — |
| tower levels in the frame model: `Level`, `ILevel`, `ULevel`, `JLevel` (twice), `IGood`, `UGood`, `JGood` | `FT/Tower/Clifford/AdaptiveThreshold.lean:118`, `MagicTower.lean:113`, `BaconShor5Universal.lean:272`, `FT/Tower/Magic/InjectTower.lean:282`, `BaconShor5InjectTower.lean:369` | `ILevel` 21 / 50 |
| `Layout n B Lk`, `MBSim`, `StripSim` | `FT/ExRec/Hilbert/MultiBlock.lean:221,302`, `FT/ExRec/Hilbert/LevelReduction.lean:701` | — |
| **ours**: `Kit A W Sc Rb`, `Kit.IsFT`, `IsFTF`, `KSpec`, `SegLevel`, `SegProtocol`, `ConcatProtocol`, `DecSim` | ours `FT/Generic/Kit/Base.lean:333`, `KitFT.lean`, `FT/Generic/Kit/UnivFrag.lean`, `CompileBase.lean`, … (56 files, 18,835 lines) | 33 more downstream |
| **ours**: `MeasKit t`, `stabKit`, `MFTable`, `MFKit t`, `MeasKit.toMFKit` | ours `FT/MeasurementFree/General/Measured/Gadgets.lean:63`, `FT/MeasurementFree/General/Stabilizer/Threshold.lean:122`, `FT/MeasurementFree/General/Kit/Tower.lean:103`, `FT/MeasurementFree/General/Measured/ToMeasurementFree.lean:157` | 54 files, 15,494 lines |
| **ours**: `CohLevel`, `CohLevelF`, `CMLevelF`, `HilbertLevelMal`, `Lvl`, `LvlT`, `TLev`†, `IsFTM`, `IsFTE` | ours `FT/MFUniversal`, `FT/ExRec/*146*`, `FT/Hamiltonian/Universal/UnivTower.lean` | ours |
| **ABO**: `Book G S m` (one recipe `Net` per letter), `Book.LocalRule`, `Book.grow`/`compile`, `Level G c m`, `Definition20` | beautiful-noether `Substitution.lean:808–822`, `Computation/Concatenation/*`, `Computation/Code/*` | ABO |
| **funny-goodall**: `FT.Gadget`, `FT.CodeReg`†, `UnitaryReg`†, `Tower.Gadgets` | funny `FT/Gadget/` (19 files), `FT/Schema/` (14) | funny only |

The four gadget tables compared (verified against the signatures; see also
`design_g15.kit_stab.md`, whose claims were checked one by one):

| | letters | program | control | code | "is FT" | ends in |
|---|---|---|---|---|---|---|
| `FTProtocol` (main) | fixed gate set | none (operators with fault counts) | by branches | `QCode` + `IdealDecoder` | `IsFTGate/Prep/EC` | `LocatedProtocol` → `LevelReduction` |
| `Kit` (ours) | any `Alphabet`: square, projective, parametrized, with visible outcomes | `Prog` (ordered locations) | classical memory | one `BlockCode` | `Kit.IsFT t` | `CMLevelV` → `LevelReduction` |
| `MeasKit` / `MFKit` (ours) | fixed (`MLoc` / `WLoc`) | lists | bit record / none | one / two `BlockCode`s | fields `sim`, `ec_sim` / `correct` | `CohLevel` → `LevelReduction` |
| `Book` (ABO) | any `Alphabet`: TP `KrausFamily`, input ≠ output ports | `Net` (series, parallel, rewiring) | none | `Coding` | `Book.LocalRule cut k` | its own induction, not `LevelReduction` |

Checked claims of the writer's note: `FT/Threshold/Reduction/LevelReduction.lean` and `FT/ExRec/Hilbert/BlockCode.lean`
are byte-identical on main, ours, both ABO branches and both surface branches (funny-goodall: 3/3 and
128/110 changed lines) — true. `Kit` needs `rdW_dec` (a noiseless readout of the block determines the
logical value, `FT/Generic/Kit/Base.lean:339`) — true, and it excludes non-CSS codes. `gadFTAt_of_isGaMB`
(`FT/Generic/Steane/Bridge.lean:96`) requires `[Unique (A.O σ)]` — true, so shapes with outcomes lack the lemma.
`MFKit` has a code per wire type (`BCode`, `code true`/`code false`) — true. ABO's `Net` has no
outcome-dependent constructor — true. No file of `FT/Generic`, `FT/MFGeneral`, `FT/MFUniversal` mentions
`KrausFamily` or QICLean's `Circuit` — true. `Magic133.Kit` is a second structure named `Kit` — true.

### 1.9 Threshold statements
| statement | where |
|---|---|
| `LevelReduces I N₁ N₀ q q'`, `LevelReduction.levelReduces`, `enumerator_mul_pow_le` | `FT/Threshold/Reduction/LevelReduction.lean:63` |
| `ConcatThreshold.levelErr`, `threshold_exists_level`; `thresholdRate`, `statDist_le_thresholdRate_pow_of_exRecs`; `ProtocolFamily.threshold`, `codeThreshold` | `FT/Gadget/ThresholdTheorem.lean`, `FT/Gadget/GenericThreshold.lean:130–200`, `FT/Threshold/ThresholdValue.lean:81–358` |
| space-time overhead: `CircuitLayout`, `Sim`, `GadgetLayout` | `FT/Threshold/SpaceTimeOverhead.lean:76,156,337` |
| matching thresholds: `BadFamily.prob_exists_halfFaulty_le`, Fowler path counting | `FT/Counting/Peierls/BadFamily.lean`, `FT/Surface/FowlerCircuit/FowlerThreshold.lean` (920 lines) |
| ours: AGP `levelReduces_*`, `Kit` thresholds, Hamiltonian thresholds (Thm 15.5–15.7), Fowler `prob_fails_le` | ours `FT/Threshold/AGP/*Reduction.lean`, `FT/Generic/Kit*Threshold.lean`, `FT/Hamiltonian`, `FT/Surface/FowlerCircuit/Threshold.lean` |
| ABO: `theorem14`, `Book.Overhead`, `Bounds`, `Cost` | beautiful-noether `FT/AharonovBenOr/Computation/Concatenation/Threshold.lean:56`, `FT/AharonovBenOr/Network/Induction/Threshold.lean`, `FT/AharonovBenOr/Network/Basis/Threshold.lean` |
| serene: `eightStep_logicalFail_le`, `sixStep_logicalFail_le` (both bases, `p₀ = 1/980`, `1/760`) | serene `FT/Surface/FowlerCircuit/Threshold.lean` |

Our branch states every concatenated threshold through `LevelReduces` (AGP: 5 files; Generic 2;
MFUniversal 7; Hamiltonian 3; LineCP5 3). ABO states its theorem on `Net` with its own cost
structures and uses only `IsLocalStochastic` from the shared layer (6 files).

### 1.10 Magic states and distillation
| definition | where |
|---|---|
| codes and factories: triorthogonal / Reed–Muller, `MagicFactories` | `Codes/Quantum/Transversal/ReedMullerTriorthogonal.lean`, `Codes/Quantum/Distillation/MagicFactories.lean` |
| gadgets on `FTProtocol`: `MagicSource`, `MagicTBranch`, `L135Branch`, `TeleSlot`, `DistTree`, `IsFTBlockPrep` | `FT/Gadget/StabilizerCode/CSSMagicTGadget.lean:216–347`, `DistillationGadget.lean:280–993`, `DistillationStepsSteane.lean:1027` |
| frame-model towers: `FCircuit`, `ILevel`, `MagicIn`, `JLevel`, `Fac`, `DistillTower` | `FT/Tower/Magic/Tower.lean`, `FT/Tower/Magic/InjectTower.lean:459`, `DistillFactory.lean:208`, `DistillTower.lean` |
| Hilbert: `FT/ExRec/Hilbert/Steane/TInjection.lean`, `FT/Gadget/Hilbert/MagicInjection.lean`, `TExRecBranch` | `FT/ExRec/Hilbert/Steane/TInjection.lean`, `FT/Gadget/Hilbert/MagicInjection.lean`, `FT/ExRec/Magic.lean:104` |
| `EncodedDistillation`, `SteaneMagicTGadget`, `GateTeleportation` | `FT/Magic/Distillation/EncodedDistillation.lean`, `FT/Magic/Distillation/SteaneMagicTGadget.lean`, `FT/Gadget/Teleportation/GateTeleportation.lean` |
| ours: `Magic133Det.*` (22 files); `Distill134.Round`, `Tree`; `Lemma135.*`; `LateMagic.MagicIn`, `Sched`; `Kit.Distills`; `MFUniversal/Dist*` | ours `FT/Magic133`, `FT/Magic133Det`, `FT/Distill134`, `FT/Lemma135`, `FT/LateMagic`, `FT/Generic/Kit/UnivDistill.lean` |
| ABO: none (universality by Toffoli/Fourier gates). surface: `SurfaceFactory*` (19 files), `SurfaceCliffordT*` | astra |

Ours' `Magic133*`, `Distill134`, `Lemma135`† are stated on main's `StabCode.Frame` + `FTProtocol` +
`IdealDecoder` (19 of 24 files of `Magic133Det` use them): layers on the shared core, not parallel to
it. Duplicated trees: `DistTree` (main), `Distill134.Tree`, `Magic133.KTree`†; duplicated magic inputs:
`MagicIn` (main `FT/Tower/Magic/InjectTower.lean:459`) and `LateMagic.MagicIn`.

### 1.11 Largest duplications (lines of Lean)
1. **Fowler circuit threshold, twice at `FT/FowlerCircuit/`**: ours 40 files, 12,235 lines (+ `FT/NeutralAtoms`
   1,567) on `ParallelSched`†; serene 6 files, 2,257 lines + `Circuit/Timed.lean` 393 + `FT/Noise/Timed…` 633
   on `TimedCircuit`. Same source (Fowler, 1206.0800), `Threshold.lean` exists in both with different
   content. Ours: X errors only (a `Scope restriction`), thresholds 5/6776 and 5/11616, plus reused
   ancillas, per-operation rates, Born-rule laws. Serene: both bases, 1/980 and 1/760.
2. **Gadget stacks**: ABO `Network/` + `Computation/` + `Gadget/` ≈ 180,000 lines (beautiful-noether diff:
   +179,715) against our `FT/Generic` + `FT/MFGeneral` + `FT/MFUniversal` + `FT/Universal` = 76,516 lines on
   main's `FT/ExRec` (37,575 lines in `HilbertMB`).
3. **Hamiltonian noise restated per circuit type**: `QHam` 160 files, 62,897 lines on `STower.Circuit`;
   `Kit.HamModel` + Kit threshold ≈ 960 lines on `Kit.ACircuit`; `FFHamModel`†, `HamModelReg`†,
   `FFHamModelReg`†, `SpanHam`† are four more copies of the field list of `HamModel`.
4. **Circuit-with-realizations triple** on main: `StripCircuit`/`ChCircuit`/`CMCircuit`, each with
   `Realization`, `LocalRealization`, `AnyLocalRealization`, a `Level` and a level theorem: 3,130 lines of
   definitions (`FT/ExRec/Hilbert/LevelReduction.lean` 1,461 + `FT/ExRec/Hilbert/ChannelCircuit.lean` 814 + `FT/ExRec/Hilbert/Memory/ClassicalMemory.lean` 855),
   and ours added six more realization families.
5. **`KFam` against `KrausFamily`**: one 20-line structure, but 360 modules (167,247 lines) of ours and all
   of `HilbertMB` are written against the copy.
6. **Kits**: `MeasKit` + `stabKit` + `MFKit` (54 files, 15,494 lines) beside `Kit` (56 files, 18,835 lines).
7. **Extraction schedules**: `Sched`, `TSched`, `ParallelSched`†, `TimedCircuit`, `ExtractionSchedule.Valid`,
   `CSSExtractionSchedule.IsProper`, `FlagSchedule` — seven notions of "which check touches which qubit when".
8. **Flat ABO on four branches**: main 310 files (86,235 lines on ours, of which ours modified some, e.g.
   `CatVerification.lean` 222/232 lines); astra/abo 2,025 files; `lean/abo-comparator-coherence` +8 files;
   beautiful-noether deleted 242 and renamed/merged the rest.

## 2. Canonical choice per concept

| concept | canonical definition | why | generalization needed |
|---|---|---|---|
| Pauli operators | `GenPauli` and its abbrevs `Pauli`, `QuditPauli`, `FieldPauli`, `EvenFieldPauli`; `Symp`; `Pauli.toMatrix` | on main, unchanged on every branch, 730–1,030 files | none |
| registers | function types `ι → X` / `∀ i, X i` with QICLean `ManyBody.Config`; qubits `ι → F2` | every development uses them; `Ports`/`Wire` reduce to them | ABO keeps `Ports` as local notation; lemma `Wire A Q = (A → Q)` is `rfl` |
| stabilizer / CSS / subsystem code | `StabCode`, `CSSCode` (+ `toStabCode`), `SubsystemCode`; qudit: `QuditStabCode`, `FieldStabCode`, `EvenFieldStabCode` | main, all branches | none |
| logical operators | `StabCode.normalizer`, `LogicalFrame`, `Frame` | main | none |
| distance | `StabCode.DistGE`/`distance`; `QCode.DistGE`/`distance`; `DistProblem` for check matrices and detector models | main | delete `FrameGadgets.DistGE` in favour of the first |
| code as a subspace | `QCode n` with `StabCode.codeSpace` | main | none |
| code of a block in a tower | `HilbertMB.BlockCode` | main, identical on 6 branches, used by all our kits | add **one** constructor `StabCode.blockCode` (frame + syndrome basis → `BlockCode`), now rebuilt per tower; add `BlockCode.ofCoding`† for ABO's `Coding` when `decode` is the measurement of a unitary |
| operator family, channel, instrument | QICLean `KrausFamily α β`; instruments with records: `Circuit/RecordedKraus`, `QuantumRecordInstrument` | used by main, ABO, surface; `KFam` is its square case | `KFam X` becomes `abbrev KFam X := KrausFamily X X` (or gets `KFam.toKraus` with `app = map`, `IsTP ↔ IsTP`); `IsProj` moves to `KrausFamily` |
| stabilizer circuit | `CircuitInstr` / `FlatCircuit` with its denotation `Semantics/CircuitBridge` | main, 95–121 files, all surface/toric work | none |
| timed circuit, layers, idles, schedules | `TimedCircuit` (serene, `Circuit/Timed.lean`): steps of disjoint operations with idles and a `flat` | main has nothing general; two branches each have one; `TimedCircuit` is the general one and already maps to `FlatCircuit` | add `Sched.timed`, `TSched.timed`, `ParallelSched.timed : … → TimedCircuit` with `flat` equal to the existing circuits |
| general circuit (non-Clifford, adaptive) | **semantics**: QICLean `Circuit` (`Layer`, `Geometry`, `GateFamily`); **working forms**: `CMCircuit` for the Hilbert towers, the chain `BitCircuit ⊂ CSSTower.Circuit ⊂ HTower.Circuit ⊂ STower.Circuit ⊂ FCircuit` for the frame towers | QICLean's is the only one with both classical control and changing bases; `CMCircuit` is the top of main's triple and what `Kit` compiles to | `StripCircuit` and `ChCircuit` become constructors of `CMCircuit` (`M = Unit`, unitary letters); every working form gets a `kraus : KrausFamily` and, where it has layers, a `toCircuit` into QICLean with `kraus` preserved |
| locations | the index type `Loc` of `NoisyCircuit`; kinds by `LocKind`; QICLean `Layer.Location` (`Circuit/LayerLocations.lean`) | main | none |
| classical control and records | the memory `M` of `CMCircuit` / `Prog`; records of flat circuits `Fin c.numMeas → F2` | main | none |
| local stochastic noise | `IsLocalStochastic`, `faultWeight` | main, all branches (ABO too) | none |
| adversarial CP fault paths | `NoisyCircuit` + `AdvNoise`; realizations: the `CMCircuit` family with the view form (`ViewRealization`, `CMLevelV`) | main, 111–169 files | the realization families of `StripCircuit`/`ChCircuit` and ours' `Coh…`, `Env…`, `Joint…` become instances or restrictions of one `CMCircuit.Realization` parametrized by (a) the ideality predicate at non-faulty locations and (b) the set of environment blocks |
| coherent / Hamiltonian noise | discrete: `QNoise` (`STower`) and `CoherentNoise` (bits); continuous: **one** `HamModel` over a circuit interface | `QNoise` is main; `HamModel` exists only on ours, four times | define `HamModel` once over the data it uses: a location type, `time`, supports, ideal `KrausFamily` per location, `k`, bath terms; `QHam.HamModel D` and `Kit.HamModel` become its instances for `STower.Circuit` and `Kit.ACircuit`; `…Reg` variants become a predicate `IsRegular` on it |
| non-Markovian model | `HamNoise.HamModel` (Def. 15.2: any bath Hilbert space, integrable terms); `NonMarkovianModel.Model` deleted 2026-12-24 | main | none |
| leakage, loss | `IsLRU` and the channels of `FT/Noise/Models/NoiseModels.lean`; `LossPattern`, `CorrectsErasure`, `LossSystem` | main, identical everywhere | none |
| circuit-level Pauli fault model | `FaultModel c`, `DetectorData` on `FlatCircuit`; counting by `BadFamily` | main | serene's `TimedDepolarizing` and ours' `OpRates` become two `FaultModel`s of `TimedCircuit.flat` (rates per `TimedOp` kind; uniform = constant function) |
| classical decoder | `Decoder P` on `DistProblem`; matching decoders as predicates on it | main | serene's `MinCostDecoder`/`IsMatchingDecoder` adopted (weighted); ours' `WeightedMatching` restated on it |
| ideal decoder | `QCode.IdealDecoder`, with `BlockCode` as its decoded-coordinate form (`IsStarDecoderOf`) | main | none |
| exRec, good/bad/malignant | Pauli frame: `FT/ExRec/Generic.lean` + `Simulation.lean`; Hilbert: `HilbertMB.MBSim.Malignant` + levels; both through `LevelReduction.bad/malignant` | main | none; AGP's `Spec` stays a certificate format with its soundness theorem |
| FT gadget properties | `QCode.IsFTGate/IsFTPrep/IsFTEC` (+ `FTProtocol`) and their decoded form `BlockCode.IsGab/IsECb/IsGaMB` | main | none |
| gadget table | `Kit` (ours), promoted to the shared table for everything built on `CMCircuit` | built from main's `BlockCode`, `CMCircuit`, `CMLevelV`; has the classical memory that Ch. 10–15 of the book need; the others of ours are special cases | (1) replace `rdW`/`rdW_dec` by a readable part `rdL : Lb → Rd` (`Rd = Unit` allowed) so non-CSS codes qualify; (2) lemma runs → `GadFTAt` for shapes with outcomes; (3) `code : Ty → BlockCode` with typed letters, which absorbs `MFKit`; `MeasKit` becomes a constructor `Kit.ofMeas` |
| level reduction, tower | `LevelReduction` / `LevelReduces`; levels `CMLevelV`; frame towers `ILevel` | main, identical on 6 branches | ABO must export `Book.levelReduction : LevelReduction (noisy (P.grow u)) (noisy u)` from `LocalRule` |
| threshold statement | `LevelReduces` chains → `ConcatThreshold.threshold_exists_level`, `statDist_le_thresholdRate_pow_of_exRecs`, `ProtocolFamily.threshold`; matching: `BadFamily` Peierls bound | main | none |
| magic states, distillation | codes: `ReedMullerTriorthogonal`, `MagicFactories`; gadgets: `FTProtocol`-based (`MagicSource`, `DistillationGadget`); towers: `FCircuit`/`ILevel`/`MagicIn`/`Fac` | main | one distillation tree: keep `DistTree`, make `Distill134.Tree` and `Magic133.KTree`† instances; rename `Magic133.Kit` to `Magic133.DistillKit`†; `LateMagic.MagicIn` extends main's `MagicIn` |

### 2.1 `Kit` or `Book`: the settlement

Neither can host the other today, and no common structure should be written now.

- `Book` cannot host `Kit`: `Net` has no outcome-dependent constructor, so measurement followed by a
  classically chosen gate (Definition 10.1 item 5, every gadget of Ch. 12–13) is not a `Net`.
- `Kit` cannot host `Book`: its letters are square projective instruments on `Fin (ar σ) → Lb`
  (`gate_proj`, `FT/Generic/Kit/Base.lean:216`); ABO's letters are arbitrary trace-preserving families with
  `input g ≠ output g`. A dilation would change every statement of ABO's Section 7.
- A common generalization exists and is already in the dependency: QICLean's `Circuit` (adaptive
  `step L next`, basis types that change along the circuit, `KrausFamily` at free sites). It is the
  place where the two meet, as **semantics**, not as a replacement of either program type.

Decision. (a) `Kit` is the shared gadget table for work on Gottesman's book and for any new code
family; (b) `Book` stays inside `FT/AharonovBenOr` as the object of that paper (its Definition 20 and
Section 7 are about exactly this), and is not used outside it; (c) the two are tied at three fixed
points, so that no theorem is stated on a private notion of circuit, noise or threshold:

1. letters: both alphabets consist of `KrausFamily`s (ABO already; `Kit.Alphabet.gate σ p` after the
   `KFam` bridge);
2. semantics: `Prog.kraus` and `Net.run` are `KrausFamily`s; where a statement compares circuits it
   compares these;
3. threshold: both export a `NoisyCircuit` and a `LevelReduction`, and the final theorems are
   corollaries of `LevelReduces` chains. For ABO: `Net.noisy (u) : NoisyCircuit J Out` with
   `Real Φ := {d : Hardware G J // …}` and `out` the readout law of `u.run (· ∈ Φ) d`; `bad` and
   `malignant` are its bad rectangles (`FT/AharonovBenOr/Foundation/BadRectangles.lean`).

A fourth, optional tie when a writer needs it: `Book.ofKit`† for kits without memory use and
`Kit.Alphabet.ofSquare`† for ABO alphabets whose letters are square projective instruments. Neither is
needed for any theorem now; do not write them speculatively.

## 3. Migration plan for our branch

Rule for all clusters: a theorem that cites the book or a paper keeps its name, hypotheses and
conclusion; a cluster changes what the names in it unfold to, or adds an instance/bridge beside it.
"Thin" = new definitions/lemmas beside existing code, no proof rewritten. "Deep" = proofs change.
Downstream counts are import closures on our branch.

| # | cluster | what | files | size | must rebuild | kind |
|---|---|---|---|---|---|---|
| A | **Kraus bridge** | `KFam.toKraus : KFam X → KrausFamily X X`, `ofKraus`, `app_eq_map`, `isTP_iff`, `IsProj` on `KrausFamily`; `CMCircuit.kraus`, `Prog.kraus`, `STower.Circuit.kraus` | new `FT/ExRec/KrausBridge.lean`; 1 new file each in `FT/Generic`, `FT/Tower` | ~400 lines | nothing (new leaves) | thin, first |
| B | **Fowler on the shared timed circuit** | adopt serene's `Circuit/Timed.lean`, `FT/Noise/{EventProb,Pushforward,TimedDepolarizing}`, `FT/Counting/{WeightedMatching,MinCostDecoder}`, `FT/Decoding/DecoderLaw.lean` unchanged; move ours to `FT/FowlerCircuit/Planar/` (namespace `PlanarCode` kept) so the paths no longer collide; add `ParallelSched.timed`† + equality of `flat` with `ParallelSched.circ`†; restate `OpRates` as a `FaultModel` of it; then prove ours' X-error theorem and serene's Z-basis theorem are the same statement on the common circuit, and derive the reused-ancilla, per-operation-rate and Born-law results for both bases | ours `FT/FowlerCircuit` 40 files (12,235 lines), `FT/NeutralAtoms` 5 | move: mechanical; bridge ~800 lines; both-bases extension of ours ~2,000 | `FT/FowlerCircuit`, `FT/NeutralAtoms` (45 modules) | move + bridge thin; unification of the two threshold proofs deep (after §5.1) |
| C | **One realization family** | `StripCircuit.toCM`, `ChCircuit.toCM` and transport of `Realization`s; `CohRealization`, `EnvRealization`, `JointRealization`, `MFReal`, `CPReal` as restrictions of `CMCircuit.ViewRealization` (predicate on the non-faulty locations / set of environment blocks) | `FT/ExRec/Hilbert{LevelReduction,ChannelCircuit,ClassicalMemory,MemoryViewNoise}.lean`; ours `FT/MeasurementFree/Universal/Wires/Coherent.lean`, `FT/ExRec/SharedEnvironment/Base.lean`, `FT/Universal/JointInput.lean`, `FT/MeasurementFree/{CPModel,ClassicalCPTower}.lean` | bridges ~1,500 lines; later deletion of ~2,000 | thin stage: nothing; deep stage: 254–360 modules (106,000–167,000 lines) | thin now (bridges as new files); deep later (make the old ones `abbrev`s), only together with main because these are main's files |
| D | **Kit as the one gadget table** | D1 weaken `rdW_dec` to `rdL` (KitBase, KitCode, KitLevel, Lemma157Decoder, Steane kit); D2 lemma runs → `GadFTAt` with outcomes (drop `[Unique (A.O σ)]`); D3 `Kit.ofMeas : MeasKit t → Kit …` and `stabKit` through it; D4 typed codes `code : Ty → BlockCode`, then `Kit.ofMF`†; D5 rename `Magic133.Kit` | `FT/Generic` (56 files), `FT/MFGeneral` (54), `FT/Magic133/MagicDistill.lean` | D1 ~600 changed lines in 5–8 files; D2 ~500; D3 ~1,500; D4 ~4,000; D5 mechanical | D1: 67 modules (21,820 lines) below `FT/Generic/Kit/Base.lean`; D3: 11 below `MeasKit`; D4: 16 below `FT/MeasurementFree/General/Kit/Tower.lean` + `FT/Generic` | D1, D2, D5 thin; D3 medium; D4 deep (do last, or not at all if `MFKit` stays the only two-code user) |
| E | **One Hamiltonian model** | `HamModel` over an interface (locations, times, supports, ideal `KrausFamily`, `k`, bath); instances `QHam.HamModel D`, `Kit.HamModel`; `HamModelReg`†, `FFHamModelReg`† as `IsRegular`; `FFHamModel`† as the instance for `ILevel`; `UNoise`/`DiamNoise`/`KNoise`/`ChanNoise` as constructors of `QNoise` | new `FT/Hamiltonian/Model/NoiseModel.lean`; `FT/Hamiltonian/{Model,RegAllModel,MagicModel,RegAllFFModel,General157Model}.lean`, `FT/Generic/NoiseThresholds/HamiltonianModel.lean`, `FT/LineCP5/{DiamondLine,DiamondNoise,UnivChannel,UnivNoise}.lean`, `FT/Hamiltonian/Coherent/UnitaryNoise.lean`, `FT/Tower/Coherent/ChannelNoise.lean` | interface + 2 instances ~900 lines; variants ~1,200 | thin stage: nothing; deep stage: 160 modules (60,004 lines) below `Hamiltonian/Model` | thin now (interface and `ofSTower`†/`ofKit`† equivalences); deep only if `QHam.HamModel` is turned into an `abbrev` |
| F | **Codes into the towers** | `StabCode.blockCode` (frame → `BlockCode`), and the existing per-tower constructions restated as its values; delete `FrameGadgets.DistGE` | new `FT/ExRec/StabBlockCode.lean`; `FT/MFGeneral/Stab*.lean` (24 files), `FT/Generic/KitSteane*.lean` | ~700 lines new; ~300 changed | `FT/MFGeneral` (53) | thin |
| G | **Magic and distillation names** | one tree (`DistTree`); `Distill134.Tree`, `Magic133.KTree`† as instances; `LateMagic.MagicIn extends MagicIn` | `FT/Distill134` (5), `FT/Magic133` (5), `FT/LateMagic/Tower.lean` | ~500 lines | 17 (`Magic133Det`) + 14 (`LateMagic`) | thin |
| H | **AGP certificate soundness on the shared frame circuit** | check that `AGP.Spec.steps` is proved equal to a `CSSTower.Circuit` run (the `levelReduces_*` theorems already end in `LevelReduces`); if the link is only through `PostSelectExRec`, add the lemma | `FT/Threshold/AGP/{FrameCircuit,OneBlock,OneBlockReduction}.lean` | ≤ 400 lines | none (no downstream) | thin |
| I | **Semantics in QICLean** | `CMCircuit.toCircuit`, `TimedCircuit.toCircuit` with `krausFamily` preserved; no proof moved onto it | new files in `Semantics/` | ~1,500 lines | none | thin, optional, last |
| J | **ABO ties** (not our branch; for the ABO session) | `Net.noisy`, `Book.levelReduction`, rename namespace `AharonovBenOr.LevelReduction` → `AharonovBenOr.Network`, `BlockCode.ofCoding`† | beautiful-noether `Network/`, `Threshold/` | ~2,000 lines | ABO only | thin for them |

Status (24 December 2026). A, B, F, G: done. H: the AGP model is the shared
`CSSTower.Circuit`; its compile, decoder reading and exRec counts are done, selections among
verified attempts are an extension of it (`FT/Tower/CSS/Circuits/SelectCircuit`); the AGP tower
(`PSFT.correct`, the level reduction) is open. C: done; the old realizations are abbreviations of
`CMCircuit.ViewRealization` with `Meets` (`NoisyCircuit.RealizedIn`); `MFReal` stays, for the reason in
its docstring. D: done; codes by type through `BlockCode.ofDecoding` and `WCode`; no `Kit.ofMF`†, since
measurement-free kits are a different model (`QSpec.not_realizedIn_mfNoisy`). E: done; the only Hamiltonian model is `HamNoise.HamModel`: `QHam.HamModel` and
`QHam.FFHamModel`† are deleted, and the theorems for scheduled Clifford and feed-forward levels are on
`HamModel (cliffordData D)` and `HamModel (levelData lv)`; the channel, Kraus and diamond-norm noise types are subtypes of the shared noise types;
`QDDNoise` and `SpanHam`† are folded in; `BathMixture` is an initial state, not a noise model.
Tower levels: `SimLevel`/`FragLevel`, with the older level structures as abbreviations. I: done (`CMCircuit.toCircuit`, `TimedCircuit.toCircuit`, with Kraus operators, map and outcome law preserved). J: left to the ABO session.

Order and parallelism. A first (one writer, one day; everything else may cite it). Then in parallel,
on disjoint files: B (after the decision of §5.1), C-thin, D1+D2+D5, E-thin, F, G, H. Then D3. Then,
only with main's maintainers: C-deep and E-deep. D4 and I last.

What is already aligned and needs nothing: `FT/Threshold/AGP` (ends in `LevelReduces`), `FT/Magic133Det`,
`FT/Lemma135`, `FT/Ancilla` (on `StabCode`/`FTProtocol`/`IdealDecoder`), `FT/SurfaceUniversal`
(on `StabCode`), `FT/LocalCP`, `FT/GridCP`, `FT/Universal` (on `CMCircuit`/`STower`/`AdvNoise`),
`FT/Synthesis/SolovayKitaev/Theorem`, `FT/Synthesis/Exact/SingleQubit`, `FT/Synthesis`.

Before any merge: ours modified 349 files of main, among them flat `FT/AharonovBenOr/*` files that
beautiful-noether deleted or merged (`CatVerification.lean`: 222/232 lines changed by us). Those edits
must be dropped or re-applied on the new layout by the ABO session; our writers should stop touching
`FT/AharonovBenOr`.

## 4. Rules for writers (for `docs/guide/shared_definitions.md` and the brief)

```
1. Paulis: `Pauli`/`QuditPauli`/`FieldPauli` (`GenPauli`), vectors `Symp`. Registers: `ι → X`, `∀ i, X i`.
2. Codes: `StabCode`, `CSSCode`, `SubsystemCode`; subspace `QCode` via `codeSpace`; distance `DistGE`/`distance`
   of these, `DistProblem` for check matrices. Block of a tower: `HilbertMB.BlockCode`.
3. Operators, channels, instruments: QICLean `KrausFamily` (`KFam` only inside `FT/ExRec`, through its bridge).
4. Circuits: Clifford `FlatCircuit`; timed/layered `TimedCircuit`; with classical memory `CMCircuit`
   (programs: `Kit.Prog`); Pauli-frame towers `STower.Circuit`/`FCircuit`. Semantics: a `KrausFamily`.
5. Noise: `IsLocalStochastic`; adversarial `NoisyCircuit` + `AdvNoise`; Pauli faults `FaultModel`; coherent
   `QNoise`; Hamiltonian the one `HamModel`; leakage/loss `IsLRU`, `LossPattern`.
6. Decoders: classical `Decoder` on `DistProblem`; ideal `QCode.IdealDecoder` (= `BlockCode.D`, `filt`).
7. FT gadgets: `IsFTGate/IsFTPrep/IsFTEC`, `FTProtocol`; table of gadgets `Kit`. ExRecs: `FT/ExRec/Generic`,
   `HilbertMB.MBSim.Malignant`. `Book`/`Net` only inside `FT/AharonovBenOr`.
8. Levels and thresholds: every level theorem is a `LevelReduction` or a `LevelReduces`; every threshold is
   a corollary of `threshold_exists_level` / `statDist_le_thresholdRate_pow_of_exRecs` or a `BadFamily` bound.
9. Magic: `FCircuit`/`ILevel`/`MagicIn` in towers, `FTProtocol` gadgets, `DistTree` for distillation.
10. Do not declare a new `structure` for a circuit, a noise model, a code, a kit, a level or a realization.
    Search first: `git grep -nE 'structure .*(Circuit|Noise|Realization|Level|Kit|Code)' origin/main`.
11. If none fits: (a) add fields or a parameter to the canonical one, or (b) define yours as an instance
    of it with the map and the lemma that the canonical statement implies yours — in the same change.
12. If neither works, stop and report: the notion, the canonical one it is closest to, and what is missing.
```

## 5. Decisions for the user

1. **Fowler threshold, two sessions, same directory.** `claude/serene-newton-zqkayw` and ours both wrote
   `FTQCLean/FT/Surface/FowlerCircuit/Threshold.lean` with different content. Recommended: serene's
   `TimedCircuit` and its both-bases theorem are the canonical base (general circuit object, already on
   `FlatCircuit`, no scope restriction); ours moves to `FT/FowlerCircuit/Planar/` and is re-based on it
   (cluster B), keeping its extra results (reused ancillas, per-operation rates, Born law, neutral
   atoms). The alternative — ours as base — keeps a scope restriction in the main theorem. The two cannot
   both stay at the same path, and the constants differ (1/980 against 5/6776 and 5/11616), so one
   session must be told to stop extending its own circuit.
2. **`Kit` and ABO's `Book`.** They cannot be merged into one structure without rewriting either
   ~76,000 lines of ours or ~180,000 lines of ABO. Recommended (§2.1): keep both, `Book` confined to
   `FT/AharonovBenOr`, tied by `KrausFamily`, `NoisyCircuit` and `LevelReduction`; this needs the ABO
   session to do cluster J. If the user wants a single structure regardless, the only candidate that
   has both features is QICLean's `Circuit`, and that is a rewrite of both.
3. **Flat ABO files.** `claude/beautiful-noether-k0j2ue` replaced the 310 flat modules by 279 topical
   ones; `lean/abo-comparator-coherence` (+8 flat files), `astra/abo-physical-threshold` and ours
   (edits to flat files) still write to the old layout. One layout must win; recommended:
   beautiful-noether's, the others re-apply on it.
4. **`claude/funny-goodall-ih2cwq`** (forked 1,566 commits ago; 467 files in `FT/Tower`, own `FT/Gadget`,
   `FT/Schema`; edits `BlockCode`) cannot be merged. Recommended: treat it as a source to port from,
   theorem by theorem, onto the canonical definitions; no new work there.
5. **`astra/surface-threshold`** (929 flat `FT/Surface*` files with their own `Instrument`/`Act`/`Gadget`/
   `Program`) shares only `KrausFamily`, `FaultRecordLaw` and `IsLocalStochastic` with the rest. It does
   not conflict with ours, but its `Instrument n m` should be stated as a `KrausFamily` with a record
   (`Circuit/QuantumRecordInstrument`), and its 2-commit lag behind main fixed, before it grows further.
6. **Changes to main's own files** (C-deep, E-deep, `KFam` as an `abbrev`) touch files every branch
   shares unchanged today. They should be made once, on main, by one session, after the other
   branches have merged — not on our branch.

## 6. Not verified

Nothing was compiled. Equivalences are judged from field lists; in particular `KFam ≃ KrausFamily`
(index conventions of `op`), `ParallelSched ⊂ TimedCircuit` and `HamModel` over an interface are
designs, not checked terms. Sizes of bridges are estimates. User counts are files matching the name as
a word, so they include docstring mentions.
