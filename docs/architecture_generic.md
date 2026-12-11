# A generic architecture for FTQCLean

Status: design proposal, written against the tree as it stands (1418 Lean files, 569,541 lines
under `FTQCLean/`; QICLean pinned at `ece1340b`). Nothing in this document has been implemented.
All counts were obtained by text scans (file names, `import` lines, binder patterns) and are
approximate; where a file was not read, this is said. Lean code in this document is a signature
sketch: field names and universe details must be fixed against the cited files when a unit is
carried out.

**Later change (single-block constant-overhead line removed).** The single-block
constant-overhead line built on the witnessed-region decoder analysis has since been deleted: the
files `FT/ConstantOverhead{AncillaHGP,AncillaTower,ChainRun,CircuitBoth,CircuitBothWitness,
Existence,Gate,GateChain,GateFamily,GateHGP,GateWitness,JointNoise,Memory,MemoryFamily,
MemoryHandoff,MemoryStages,MemoryWitness,SectorSum}.lean`, `FT/Decoding/SSFWitnessSum.lean`,
`FT/Tower/CSSGateTower.lean` and `Stabilizer/SmallSetFlipSingleShot.lean`, with the declarations
they held (`GateChain`, `GateStage`, `MemFails`, `AncFails`, `memPeierls`, `hgpWitThreshold`,
`memResRate`, `memory_residual_rounds_circuit`, `residual_rounds_from`,
`residual_rounds_isLocalStochastic`, the chain endpoints `CSSCode.hgp_*Chain_outcome_tv_le*`,
`tvDist_map_le_of_agree`, and others). The constant-overhead theorem is now carried by the
single-shot engine (`FT/HGPSingleShot*.lean`, `FT/SingleShot*.lean`; ledger in
`docs/coverage/hgp_constant_overhead.md`). Of the deleted files, `IsLocalStochasticSet` and its
lemmas moved to `Stabilizer/LocalStochasticSet.lean`, `IsSSFSector` to
`Stabilizer/SmallSetFlipSector.lean`, the two-block maps (`pairSymp`, `sumStab`, `graphStab`) to
`FT/BlockPair.lean`, and the joint law of a tower with the circuit to `FT/Noise/JointLaw.lean`.
Where the sections below cite the deleted files or declarations, they describe the tree as it
stood when this proposal was written.

## 1. Relation to `docs/architecture.md`

`docs/architecture.md` (v1) describes a tree that was planned before most of the library existed
(`ForMathlib/ Binary/ Pauli/ MinWeight/ Code/ Construct/ Circuit/ Cert/ Machine/ Counting/
Catalogue/ ForQICLean/ Semantics/ Threshold/ Resource`). Its section 9 already records that the
"book layer" (`Classical/ Codes/ Stabilizer/ Quantum/ Clifford/ Symplectic/ FT/`), which is now
about 95% of the code, lies outside that tree. This document replaces the *tree* and the *list of
frozen declarations* of v1 and keeps its rules.

| v1 item | Decision | Reason |
|---|---|---|
| I1 "one concept, one definition" | kept; it is the main rule of this document | section 2.1 lists the violations |
| I3 no `sorry` / `native_decide`; I6 faithfulness; trust levels K/V/X/H | kept unchanged | independent of layout |
| I4 physical words only with a meaning theorem | kept; made concrete as "bridges are theorems" (section 4, L2) | |
| I2 "lower half imports Mathlib only" ([M]/[Q] split) | replaced by a per-layer import rule (section 7) | 1222 of 1418 modules depend on QICLean transitively; the split as stated is not recoverable and is not needed for layers L0, L1, L3–L5, which use only `totalVariationDistance` and `IsProbDist` from QICLean |
| the "waist" of eight frozen declarations | kept as an idea; the list is revised to the declarations that exist: `DistProblem`, `Decoder`, `BadFamily`, `enumerator`, `IsLocalStochastic`, `FaultTolerant`, `NoisyCircuit`, `LevelReduces` | `dem`, `Machine`, `Compiles` have at most a handful of users; the eight above have 17–132 files each |
| `IsLocalStochastic` on `PMF (Finset Ω)` | dropped; finite weights `Finset Loc → ℝ` stay | 0 files use `PMF`, 132 use the weight form |
| `namespace FTQC` | dropped in favour of `FTQCLean` (400 files) | section 7 |
| planned directories `MinWeight/ Construct/ Catalogue/ Resource/ ForQICLean/` | not created; their content maps to section 7 | |
| ledger in `data/ledger/` | adopted, with one record format (L9) | the per-source Markdown ledgers differ in format |

`docs/tower_layers.md` is consistent with this document and stays authoritative for the tower:
its rule "everything that does not mention a particular code is proved once; a code instance
consists of definitions and finite checks" is the rule adopted here for every layer.

## 2. Diagnosis

### 2.1 Several representations of one concept

**Circuits.** At least 35 definition sites introduce a circuit, gate or instruction type.

| Representation | Defined in | Files using it | Role |
|---|---|---|---|
| `CliffordCircuit`, adaptive `StabCircuit` | `Clifford/Circuit.lean` | 27, 9 | list of gates; tableau semantics |
| `FlatCircuit` + `FaultModel` | `Circuit/Dem.lean` (1774 lines, 515 dependents) | 23, 9 | non-adaptive stabilizer circuits, detector error models |
| `MomentCircuit`, `Schedule` | `Machine/Schedule.lean` | 1 | hardware scheduling |
| QICLean `Circuit` via `StabGate`, `toQICCircuit`, `toFaultedQICCircuit`, `toNoisyQICCircuit` | `Semantics/CircuitBridge.lean` (2457 lines) | 3 use `toQICCircuit` | state semantics |
| tower `Frag Q` / `Circ Out`, `RCirc`, `BitCircuit`, `CSSTower.Circuit` | `FT/Tower/Circuit.lean`, `Register/Circuit.lean`, `BitCircuit.lean`, `PauliCircuit.lean` | 126 (`Frag`) | location-indexed fragments with an order |
| `LocCircuit R Slot W` | `FT/Location/Basic.lean` | 8 | multilinear evaluation at locations |
| AFT: `SectorCircuit`, `JointCircuit`, `CNOTCircuit`, `MidProgram`, `SurfaceProgram`, `RecordModel` | `FT/AFT*.lean` (42 files, 22,551 lines) | 17 (`RecordModel`) | record models of transversal circuits |
| constant overhead: `Bit Q C T`, `ExtLoc Q C S T`, `JointLoc` | `FT/ConstantOverhead*.lean` (14 files, 8,158 lines) | 8 | location types written as sums of products, no circuit object |
| hand layouts: local `inductive Gate`, `inductive Circuit`, `Schedule` | at least seven `FT/Threshold/Steane*.lean` files | local | level-1 Steane layouts |
| others: `QuditStabCircuit`, `FrameRefinement.Circuit`, `StripCircuit`, `CatCircuit`, `CliffordTGate`, `IQP.Gate`, `FT.Chain` | various | local | |

`docs/tower_layers.md` names two canonical middle layers (`FlatCircuit` + `FaultModel`, and QICLean
`Circuit`). In practice the tower `Frag` is the third and the most used; the AFT and
constant-overhead developments use neither.

**Noise.** Three notions of "local stochastic" coexist.

| Notion | Defined in | Files | Shape |
|---|---|---|---|
| `IsLocalStochastic w p` | `FT/Noise/LocalStochastic.lean` (713 dependents) | 132 | probability weight on `Finset Loc`, rate per location |
| `AdvNoise N I` | `FT/Threshold/NoisyCircuit.lean` (413 dependents) | 67 | weight on an index type `I`, fault path `I → Finset Loc`, realisations, rate per location |
| `SmallSetFlip.IsLocalStochasticSet w X p` | `Stabilizer/LocalStochasticSet.lean` (then `Stabilizer/SmallSetFlipSingleShot.lean`) | 18 | weight on any `Ω`, fault set `X : Ω → Finset β`, one uniform rate, no normalisation |

The core file has `mono`, `mixture` and three union-bound lemmas, but no restriction, embedding,
pushforward or union lemma. Those exist as 71 separate `isLocalStochastic_*` lemmas in 24 other
files (10 in `Stabilizer/SmallSetFlipSingleShot.lean`, 8 in `FT/AFTCNOTLocalStochastic.lean`,
7 each in `FT/ConstantOverheadJointNoise.lean` and `FT/Assumptions/NoiseModels.lean`), including at
least three independent pushforward lemmas (`Counting/ToricTransversalCNOT.lean`,
`Semantics/LossSemantics.lean`, `ConstantOverheadMemoryStages.lean`). Further noise objects that
are not connected to these by a stated theorem, as far as was read: `FaultModel` mechanisms,
`iidPauli`, `iidWeight`, `erasureNoise`, the channels of `Quantum/Channel/*Noise*.lean`.

**Distance between laws.** QICLean `totalVariationDistance` (60 files); `tvDist` in
`FT/ThresholdTheorem.lean:526`, a wrapper with about ten restated lemmas; `AFT.tvDist` in
`FT/AFTCircuit.lean:49`, an independent redefinition with its own mixture lemma; coupling lemmas
restated in `ConstantOverheadChainRun.lean` (`tvDist_map_le_of_agree`) and
`AFTMidAdaptiveBorn.lean` (`tvDist_le_of_mul_le`); `statDist` survives in theorem names. All
probability is finite weights `α → ℝ`; no file uses `PMF`.

**Failure events and bad sets.** `BadFamily Ω := Finset (Finset Ω)` with `Avoiding` and
`enumerator` (`FT/Counting/BadFamily.lean`, 19 and 46 files) is a sound core. Beside it there are
about 66 definitions with names of the form `Fails`, `Bad`, `malignant`: `GateStage.Fails`,
`AncFails`, `StageFails`, `MemFails` (constant overhead), `LevelReduction.malignant`, `exRecBad`,
`mergeZZFails`, `logicalFailure`, and others. The schema that ties a bad family to an output-law
bound, `FaultTolerant` with `FaultTolerant.tv_le`, `comp_union`, `composeStages_tv_le`
(`FT/ThresholdTheorem.lean`), is used by 2 files. The tower uses `NoisyCircuit` / `AdvNoise` /
`LevelReduces` instead; the constant-overhead chain and AFT each use events and coupling lemmas of
their own.

**Errors.** `Symp ι K := ι ⊕ ι → K` (347 files) and `Pauli ι` (289) are canonical. Beside them:
sector bit vectors `Q → F2`; `Bool × Bool` faults (`BitCircuit.Fault`); `PF := (Bool × Bool) ×
Bool`; a local `abbrev Pauli := Bool × Bool` in `FT/ConcatenatedBellDistillation.lean:436`, which
shadows the library type; signed `SPauli`; `JointPauli`. The `F2` helpers `support`, `indicator`,
`restrict` live in `FT/Counting/Peierls.lean`.

**Codes.** `LinearCode` (267 files), `CSSCode` (272), `StabCode` (206), `QCode` (57),
`BasedComplex` (26) are each canonical in their role. The drift is in presentations: check-matrix
pairs used directly in 118 files; the tower's isotropic subspaces `V : Submodule F2 (Symp B F2)`
with `DistGE V d`; `DistProblem` (17 files) as the pair `(H, L)`; `F2Complex` (2 files) and
`F2ChainComplex` (1 file) beside `BasedComplex`. Two different predicates are named `DistGE`
(`DistProblem.DistGE`, and the one on subspaces of `Symp`), and two are named `IsLogical`.

**Decoders.** About 100 definitions have decoder-like names. `Decoder P` on a `DistProblem`
(`FT/Counting/Peierls.lean`) with `IsMinWeight` and `IsClusterHalving` is the most general.
Others: `Classical.IsSyndromeDecoder`, `IsWordDecoder H t δ`, `IsSympDecoder M t δ`, `DecoderSpec`,
`IdealDecoder`, `IsDecoding`, `IsMinWeightDecoder`, `SmallSetFlip.decoder`, `IsLocalGreedyDecoder`,
`IsRoundContracting`, `IsMinWindowDecoder`, `DecodingGadget`, `AFT.Decoding`, `IsMeasDecoder`, the
tower fields `Certificate.dec`. Matching decoders exist (`Binary/Blossom*`,
`Counting/ToricMatchingThreshold.lean`). No union-find decoder was found.

**Gadget sets and FT conditions.** Four models (as `docs/architecture.md` §9 records): frame
gadgets (`FT/FrameGadgets.lean`, `FT/FTProtocol.lean`, `FT/ExRec/`), hand layouts
(`FT/Threshold/Steane*`), the tower (`FT/Tower/`), and Kraus-family gadgets (`FT/Gadget/`). Two
different structures are named `FTProtocol` (`FT/FTProtocol.lean:951` and
`FT/GeneralCode/Protocol.lean:218`); `IsFTGate` is defined three times with different meanings.

### 2.2 Generic once, or once per instance

The tower follows the rule (certificate structures, `CSS.Checks`, three code instances). The
places that do not:

* `FT/Threshold/` has 166 files and 25,038 lines, almost all `Steane*` layouts with local gate and
  circuit types and their own counting (constant 138020805). The tower reproves the same theorem
  with a better constant (`Steane.steane_toleratesRate`, `p < 1/183921`).
* `FT/AFT*.lean` (22,551 lines) and `FT/ConstantOverhead*.lean` (8,158 lines) each rebuild
  noise restriction, stage composition and coupling for their own location types.
* `FT/Counting/` (75 files) mixes the generic engine (`BadFamily`, `Peierls`, percolation) with
  toric, DKLP and surgery instances.
* Finite checks: 114 files use `decide +kernel`; `Codes/Quantum/Small.lean` has 56 `decide`s and
  590 dependents; `FT/Threshold/SteaneFactoryLayout.lean` sets `maxHeartbeats 6000000` and has 135
  dependents; the D5 `PrepDetectors` module needs about 6.4 GB. A check in a module with many
  dependents is recompiled whenever anything below it changes.

### 2.3 Hypothesis lists

Of 23,190 theorems scanned, 372 have at least 8 named hypotheses, 125 at least 12, 45 at least 16,
22 at least 20. The longest: `isFTECH_of_realizesEC_reg` (43, `FT/ExRec/HilbertCorrect.lean`),
`protocol134_isPPP` (38), `FrameReduction.invariant` (31), `CSSCode.singleShot_x_homologically_equiv`
(29), `memory_residual_rounds_circuit` (27), `residual_rounds_from` (25). By directory (at least 12
hypotheses): `FT/` top level 60, `Stabilizer/` 16, `FT/Tower/` 11.

The endpoint `CSSCode.hgp_cssGateChain_outcome_tv_le_of_jointNoise`
(`FT/ConstantOverheadJointNoise.lean:442`) shows the pattern. Its hypotheses fall into five groups
that recur, with the same instantiated types written out, in at least a dozen theorems of the same
family:

| Group | Hypotheses | Bundle (section 4) |
|---|---|---|
| code and expansion | `hL`, `hw₁`, `hw₂`, `hw₁0`, `hd1`, `hdm` | `HGPSetup` (L1/L5) |
| noise and adversary | `w`, `hw`, `κ`, `hκ0`, `hκ1`, `hp0` | `AdvLaw` (L3) |
| rate conditions | `hp`, `hc`, `hb` | a named rate structure (L6) |
| chain and its ideal | `τ`, `Lc`, `n`, `gate`, `hLc`, `idealOut`, `hideal` | `GateChain` exists; add `GateChain.IsIdeal` |
| readout | `final`, `logical`, `hℓ`, `hfin` | `GateChain.Readout` exists; use it |

`IsSSFSector` (`ConstantOverheadMemoryHandoff.lean:470`, 12 fields) shows that bundling already
works there; it has not been applied to the endpoint.

### 2.4 Module sizes, imports, duplicates, names

* 98 files exceed 1000 lines and 39 exceed 1500. `FT/Gadgets.lean` has 4601 lines and 497
  dependents; `FT/ThresholdTheorem.lean` (1752 lines) holds the TV wrappers, `exRecBad`, the
  `FaultTolerant` schema, QICLean-circuit decoding results and a surface-code theorem.
  `FT/Counting/Peierls.lean` (534 dependents) holds `F2` helpers, graph lemmas, `DistProblem`
  and the decoder predicates.
* `FT/` top level has 181 files and 117,529 lines with no subdirectory.
* Maximum import depth is 109; the largest import closure is 282 modules
  (`FT.ConstantOverheadJointNoise`). Generic hubs sit above instance data:
  `FT.Counting.Peierls` is at depth 13, `FT.Tower.Circuit` at depth 16 (it imports `Circuit.Dem`
  at depth 14).
* 2692 declarations are `private`; 127 private names occur more than once (321 occurrences):
  `sum_F2` 8 times, `bhG` 7, `hammingNorm_x_le_weight` 5, `eq_projMatrix_of_isHermitian` 5,
  `enat_eq_of_forall_natCast_le_iff` 5, `rank_submatrix_equiv` 3.
* 654 distinct namespace identifiers. The core objects `IsLocalStochastic`, `NoisyCircuit`,
  `AdvNoise`, `BadFamily`, `DistProblem`, `LevelReduces` are in the root namespace. Coexisting:
  `FTQCLean`, `FTQCLean.Tower`, `FTQC.MultiRound`, `AFT`, `CircuitMemory`, `SmallSetFlip`,
  `BitTower`, `CSSTower`, `Steane713` (152 files) and `Steane`, `Gadget` and `Gadgets`.
* 1 file contains the string `sorry` and 2 contain `native_decide`; whether these are uses or
  comments was not checked.
* `docs/qiclean_reuse.md` quotes library sizes of 62k–68k lines; the present count is 569,541.
  That document predates most of the growth and its size figures should not be relied on.

### 2.5 Summary

The library already contains good generic objects for every layer. The problem is that there are
three unconnected families of them for the fault-tolerance argument:

1. tower: `NoisyCircuit` / `AdvNoise` / `LevelReduction` / `ToleratesRate`;
2. schema: `FaultTolerant` / `BadFamily` / `composeStages_tv_le`;
3. ad hoc: `IsLocalStochasticSet`, `Fails` events, `tvDist_map_le_of_agree` (constant overhead,
   AFT).

The design below promotes existing declarations and adds the theorems that connect the three
families. It introduces few new types.

## 3. Design rules

R1. One canonical type per concept, named in section 4. Every other representation either becomes
a definitional abbreviation of it, or keeps a bridge *theorem* to it, or is retired.

R2. A generic theorem never mentions a particular code, circuit or decoder. An instance supplies
definitions and finite checks only (the rule of `docs/tower_layers.md`).

R3. Weakest mechanism: a lemma before a structure; a `Prop`-valued structure bundling hypotheses
before a data structure; a structure passed explicitly before a typeclass. No typeclass is
introduced by this design. Instances are terms, not `instance` declarations.

R4. A structure is introduced for hypotheses when the same group of at least four hypotheses
occurs in at least three theorems. Its fields keep the existing hypothesis names.

R5. Finite checks live in leaf modules that import only the definitions they check. No generic
module imports a module containing `decide +kernel` on instance data.

R6. Hub modules (more than about 100 dependents) are edited only in the designated hub units of
section 8; all other units add files or edit leaves.

R7. Probability stays finite: laws are functions `α → ℝ` with `IsProbDist`. Mathlib measures and
`PMF` are not introduced.

## 4. The layers

Overview. "Home" is where the canonical declaration lives after migration.

| Layer | Content | Canonical declarations | Home |
|---|---|---|---|
| L0 | errors, frames | `Symp ι F2`, `Pauli ι`, sector vectors `ι → F2` | `Symplectic/`, `Pauli/`, `Binary/` |
| L1 | codes, presentations, morphisms | `LinearCode`, `CSSCode`, `StabCode`, `BasedComplex`, `DistProblem` | `Classical/`, `Stabilizer/`, `Code/Decoding/` |
| L2 | circuits and locations | `GateSet`, `LocCirc`; semantics as structures; QICLean `Circuit` for states | `Circuit/Located/` (new), QICLean |
| L3 | noise | `FaultSetBound`, `IsLocalStochastic`, `AdvLaw` | `FT/Noise/` |
| L4 | bad sets, simulation schema | `BadFamily`, `enumerator`, `Simulation`, `FaultTolerant`, `NoisyCircuit`, `LevelReduces` | `FT/Schema/` (new) |
| L5 | decoders | `Decoder P` with `CorrectsWeight`, `IsClusterHalving`, `IsRoundContracting` | `Code/Decoding/` |
| L6 | gadget sets, certificates, thresholds | `Gadgets`, `RGadgets`, certificate structures, `LevelReduction` | `FT/Tower/` |
| L7 | protocols | `Stage`, `Stage.comp`, `GateChain` | `FT/Protocol/` (new) |
| L8 | resources | `Cost`, `LocCirc.cost` | `FT/Resource/` |
| L9 | documentation | one ledger record per source statement | `data/ledger/`, `docs/` |

Import rule: Lk imports only Lj with j < k, plus Mathlib; QICLean is imported by L2 (state
semantics), by L4 (two declarations: `totalVariationDistance`, `IsProbDist`) and by the
state-level parts of L6 and L7.

### L0. Errors and frames

(i) Canonical types. A Pauli error up to phase on qubits `ι` is `Symp ι F2`. A Pauli operator with
phase is `Pauli ι`. A single-sector error is `ι → F2`, embedded by two linear maps
`Symp.ofX, Symp.ofZ : (ι → F2) →ₗ[F2] Symp ι F2` (to be checked: the names of the existing
injections in `Symplectic/Basic.lean`). Home: existing files; FTQCLean.

(ii), (iii) No interface and no instance obligations: these are plain types.

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| `F2.support`, `F2.indicator`, `F2.restrict` in `FT/Counting/Peierls.lean` | move to `Binary/F2Support.lean` (hub unit H1) |
| `Bool × Bool` faults, `PF` (`FT/Tower/BitCircuit.lean`, `PauliCircuit.lean`) | keep as computable fault alphabets for kernel checks; add one equivalence `BitFault.toSymp : (Q → Bool × Bool) ≃ Symp Q F2` and state tower results through it |
| `abbrev Pauli := Bool × Bool` (`FT/ConcatenatedBellDistillation.lean:436`) | rename to a local name; it shadows `Pauli ι` |
| `SPauli` (signed, tableau) | keep; it is the phase-tracking type of the tableau layer, with its projection to `Symp` |
| `private sum_F2` (8 copies), `F2_cases` (3) | one public lemma each in `Binary/` |

### L1. Codes, presentations, morphisms

(i) Canonical types (all exist; FTQCLean).

| Concept | Type | File |
|---|---|---|
| classical linear code | `LinearCode K ι := Submodule K (ι → K)` | `Classical/Linear.lean` |
| CSS code | `CSSCode ι` (`C_X`, `C_Z`, `orth`) | `Stabilizer/CSS.lean` |
| stabilizer code | `StabCode ι` (subgroup of `Pauli ι` without `-1`) | `Stabilizer/Basic.lean` |
| homological code | `BasedComplex` with `BasedComplex.css` | `Stabilizer/Homological.lean` |
| code space | `QCode n := Submodule ℂ (n → ℂ)` | `Quantum/Code/Basic.lean` |
| decoding problem | `DistProblem Con Obs ι` (`H`, `L`) | moves to `Code/Decoding/DistProblem.lean` |

(ii) Interfaces. No class hierarchy over code types. The connections are functions and three
bundles:

```lean
/-- The two error sectors of a CSS code. -/
inductive Sector | x | z

/-- A check presentation of a CSS code: the data that circuits and decoders consume. -/
structure CSSCode.Presentation (C : CSSCode ι) (CX CZ : Type*) where
  HX : Matrix CX ι F2
  HZ : Matrix CZ ι F2
  comm : HX * HZᵀ = 0
  eq : C = CSSCode.ofCheck HX HZ comm      -- exact form of `ofCheck` to be matched

/-- The decoding problem of one sector: checks of the opposite type, logicals of the same. -/
def CSSCode.Presentation.sector (P : C.Presentation CX CZ) (L : Sector → Matrix Obs ι F2) :
    (s : Sector) → DistProblem (s.rec CZ CX) Obs ι

/-- The frame presentation of a stabilizer code, as used by the tower. -/
def StabCode.toSymp (S : StabCode ι) : Submodule F2 (Symp ι F2)

/-- Parameters of a hypergraph product used by the constant-overhead family. -/
structure HGPSetup (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) where
  Δ₁ Δ₂ m₁ m₂ w₁ w₂ d : ℕ
  δ₁ δ₂ : ℝ
  expanding : IsLTZExpanding H₁ H₂ Δ₁ Δ₂ m₁ m₂ δ₁ δ₂
  rowWeight : H₁.RowWeightLe w₁
  colWeight : H₂.ColWeightLe w₂
  w₁_pos : 0 < w₁
  d_pos : 1 ≤ d
  d_le : d ≤ min m₁ m₂ + 1
```

Morphisms: reindexing along an equivalence (`CSSCode.map (e : ι ≃ κ)`, exists in some form as
`reindex_css_three`), and the existing constructions `concat`, `interleave`, `hgp`. No category
of codes is defined. `Codes/Relations/` (12 files) was not read; it should be checked for overlap
before anything is added.

(iii) An instance provides: the matrices `HX`, `HZ`, a logical basis `L`, and the finite or
structural proofs of `comm`, of the distance (`DistGE`), and of the degree bounds.

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| tower `V : Submodule F2 (Symp B F2)`, `DistGE V d` | theorem `StabCode.toSymp_distGE_iff`; rename the subspace predicate to `Symp.DistGE` so that it no longer collides with `DistProblem.DistGE` |
| bare check-matrix pairs (118 files) | no mass rewrite; new statements take a `Presentation` |
| `F2Complex` (2 files), `F2ChainComplex` (1 file) | restate on `BasedComplex`, delete |
| `GoodLDPCFamily`, `ClassicalExpanderFamily` (`FT/ConstantOverhead.lean`) | move to `Code/Family.lean`; they are hypotheses on families and stay structures |

Existing theorems that become instances: `CSSCode.hgp` distance and degree lemmas fill
`HGPSetup`; `BinaryHamming.css` with `distance_css` fills a `Presentation` for every `r`;
`toStabCode_interleave_unit` is the morphism statement between the CSS and stabilizer
concatenations.

### L2. Circuits and locations

(i) Canonical type: a location-indexed circuit over a pluggable gate set. This is the tower `Frag`
with the operation type made a parameter. Home: new `Circuit/Located/`, FTQCLean; a candidate for
QICLean once stable (section 6).

```lean
/-- A gate set on wires `Q`: operations, the wires they touch, the classical data they emit. -/
structure GateSet (Q : Type*) where
  Op : Type*
  wires : Op → Finset Q
  Out : Op → Type            -- `PUnit` for unitaries, `F2` for a measurement
  [fintypeOut : ∀ o, Fintype (Out o)]

/-- A static circuit: a finite set of locations, an operation at each, and an execution order. -/
structure LocCirc {Q : Type*} (G : GateSet Q) where
  Loc : Type
  [fintype : Fintype Loc] [decEq : DecidableEq Loc]
  op : Loc → G.Op
  order : List Loc
  nodup : order.Nodup
  mem_order : ∀ l, l ∈ order

/-- The record type of a circuit: one outcome per location. -/
def LocCirc.Record (C : LocCirc G) : Type := ∀ l : C.Loc, G.Out (C.op l)

def LocCirc.append (C D : LocCirc G) : LocCirc G        -- Loc := C.Loc ⊕ D.Loc
def LocCirc.sigma {K : Type} [Fintype K] (C : K → LocCirc G) (ord : List K) : LocCirc G
def LocCirc.map (f : G.Op → G'.Op) (C : LocCirc G) : LocCirc G'   -- same Loc
```

Adaptive circuits are not `LocCirc`. They are QICLean `Circuit` (`step L next`), or, at protocol
level, stages chained through classical outcomes (L7). This boundary is deliberate: every
counting argument in the library is over a fixed location type.

(ii) Interfaces: three semantics, each a structure over a gate set, not a class.

```lean
/-- Frame semantics: deterministic propagation of a fault assignment. -/
structure FrameSem (G : GateSet Q) where
  Fault : G.Op → Type                         -- fault alphabet at a location, with a trivial fault
  [faultFintype : ∀ o, Fintype (Fault o)]
  none : ∀ o, Fault o
  step : (o : G.Op) → Fault o → Symp Q F2 → Symp Q F2 × (G.Out o → G.Out o)
      -- new frame, and the change of the outcome at this location

/-- Residual frame and record change of a fault assignment, by folding `step` along `order`. -/
def LocCirc.frameRun (S : FrameSem G) (C : LocCirc G) (f : ∀ l, S.Fault (C.op l)) :
    Symp Q F2 × (C.Record → C.Record)

/-- Record law: the outcome law for each fault set; this is the existing `NoisyCircuit`. -/
def LocCirc.noisy (R : RecordSem G) (C : LocCirc G) (post : C.Record → Out) :
    NoisyCircuit C.Loc Out

/-- State semantics: an interpretation of the gate set by Kraus families, giving a QICLean circuit. -/
structure StateSem (G : GateSet Q) (X : Q → Type) where
  kraus : (o : G.Op) → …                      -- a QICLean `KrausGate` on the cell `G.wires o`
def LocCirc.toQIC (T : StateSem G X) (C : LocCirc G) : QICLean.Circuit …
```

The three bridge theorems, each proved once per gate set and not per circuit:

```lean
/-- Frame ⇒ record: under Pauli faults the outcome law is the ideal law moved by the record change. -/
theorem LocCirc.noisy_out_eq_of_frame (h : S.Sound R) (C : LocCirc G) (f) :
    (C.noisy R post).out (real f) = Law.map (post ∘ (C.frameRun S f).2) C.idealRecordLaw

/-- Record ⇔ state: the record law of `noisy` is the outcome law of the QICLean circuit. -/
theorem LocCirc.noisy_out_eq_outcomeProb (h : R.RealizedBy T) (C : LocCirc G) …

/-- Order independence: two admissible orders of commuting disjoint gates give the same law. -/
theorem LocCirc.noisy_congr_order …
```

`S.Sound R` is the per-gate statement that each operation with a Pauli fault acts on outcomes as
`step` says. I did not verify how the tower states this today; `RCirc.levelReduces_of_frame`,
`FT/Tower/FrameReduction.lean` and `RecordModel` (`det_ref`, `det_frame`) contain it in three
forms.

(iii) An instance provides: a gate set (a finite inductive `Op`), its three semantics, and the
per-gate soundness proofs (finite case analysis over `Op`). A circuit instance provides `Loc`,
`op`, `order`.

Gate sets to define (each is an existing type given a name):

| Gate set | From | Used by |
|---|---|---|
| `towerGates Q` | `Kind`, `Op Q` of `FT/Tower/Circuit.lean` | tower, registers |
| `cssGates Q C` (data idle, check measurement of one type, CNOT layer) | `Bit`, `ExtLoc` of `FT/ConstantOverheadCircuit.lean` | LDPC memory, constant overhead |
| `stabGates ι` | `CircuitInstr` of `Circuit/Dem.lean` | detector error models |

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| `Frag Q` | becomes `abbrev Frag Q := LocCirc (towerGates Q)` (hub unit H2); 126 files unchanged in text |
| `RCirc`, `BitCircuit`, `CSSTower.Circuit` | kept as computable front ends for kernel checks, each with one theorem to `LocCirc` (those to `Frag` exist per `docs/tower_layers.md`) |
| `FlatCircuit` + `FaultModel` | kept as the canonical *list* form for tableau simulation and DEMs; `FlatCircuit.toLocCirc` with `Loc := Fin c.length`; `FaultModel` becomes a `FrameSem` instance |
| `ExtLoc Q C S T`, `Bit Q C T`, `JointLoc` | become `(LocCirc (cssGates Q C)).Loc` of an explicit circuit `syndromeRounds`; `JointLoc` becomes the `Loc` of `append` |
| `RecordModel` (AFT) | theorem: a `LocCirc` with a sound `FrameSem` gives a `RecordModel`; AFT circuit types become front ends |
| `LocCircuit R Slot W` (8 files) | rename to `MultilinearCirc` to free the name; it is the multilinear-evaluation view and the natural U4 candidate for QICLean |
| `CliffordCircuit`, `StabCircuit`, `MomentCircuit` | unchanged; they stay on QICLean semantics through `Semantics/CircuitBridge.lean` |
| local `Gate` / `Circuit` in `FT/Threshold/Steane*`, `FrameRefinement`, `ExRec` | not migrated (section 5) |

Existing theorems that become instances: `pauliModel` is `LocCirc.noisy` for `towerGates`;
`regModel` and `RCirc.levelReduces_of_frame` are the frame ⇒ record bridge for registers;
`toNoisyQICCircuit` with its outcome lemma in `Semantics/CircuitBridge.lean` is the record ⇔
state bridge for `stabGates`.

### L3. Noise

(i) Canonical notion: one tail-bound predicate on a random fault set, with `IsLocalStochastic`
and `AdvNoise` as its two packaged forms. Home: `FT/Noise/`, FTQCLean.

```lean
/-- `X` is a random subset of `β` on the finite sample space `Ω` with weight `w`;
every set `A` is contained in `X` with weight at most `∏ a ∈ A, p a`. -/
def FaultSetBound (w : Ω → ℝ) (X : Ω → Finset β) (p : β → ℝ) : Prop :=
  ∀ A : Finset β, ∑ ω with A ⊆ X ω, w ω ≤ ∏ a ∈ A, p a

theorem isLocalStochastic_iff : IsLocalStochastic w p ↔ IsProbDist w ∧ FaultSetBound w id p
theorem IsLocalStochasticSet_iff : SmallSetFlip.IsLocalStochasticSet w X p ↔ FaultSetBound w X fun _ => p
-- `AdvNoise` is: `IsProbDist ν.w`, `FaultSetBound ν.w ν.path ν.rate`, and realisations.
```

(ii) Interface: the lemma file `FT/Noise/FaultSetBound.lean`. These seven lemmas replace most of
the 71 scattered ones. All are for nonnegative `w`.

```lean
theorem FaultSetBound.mono_rate (h : ∀ a, p a ≤ q a) (hp : ∀ a, 0 ≤ p a) : FaultSetBound w X q
theorem FaultSetBound.mono_set (h : ∀ ω, Y ω ⊆ X ω) : FaultSetBound w Y p
theorem FaultSetBound.comap (e : γ ↪ β) : FaultSetBound w (fun ω => (X ω).preimage e _) (p ∘ e)
theorem FaultSetBound.image (f : β → γ) :
    FaultSetBound w (fun ω => (X ω).image f) fun c => ∑ b with f b = c, p b
-- spreading through a relation of degree `V` (proved: `IsLocalStochasticSet.biUnion`)
theorem IsLocalStochasticSet.biUnion (hw1 : ∑ ω, w ω = 1) (hX : IsLocalStochasticSet w X p)
    (N : β → Finset γ) (hV1 : 1 ≤ V) (hN : ∀ b, #(N b) ≤ V) (hback : ∀ c, #{b | c ∈ N b} ≤ V)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ V) :
    IsLocalStochasticSet w (fun ω => (X ω).biUnion N) (2 ^ V * s)
theorem FaultSetBound.pushforward (g : Ω → Ω') (hY : ∀ ω, Y (g ω) = X ω) :
    FaultSetBound (Law.map g w) Y p
theorem FaultSetBound.mixture (h : ∀ i, FaultSetBound (w i) X p) (c : I → ℝ) (hc : IsProbDist c) :
    FaultSetBound (fun ω => ∑ i, c i * w i ω) X p
theorem FaultSetBound.prod (h₁ : FaultSetBound w₁ X₁ p₁) (h₂ : FaultSetBound w₂ X₂ p₂) :
    FaultSetBound (fun ω => w₁ ω.1 * w₂ ω.2) (fun ω => (X₁ ω.1).disjSum (X₂ ω.2)) (Sum.elim p₁ p₂)
```

The `biUnion` lemma with the summed rate `c ↦ ∑ b with c ∈ N b, p b` is false: for `X = {b}`
with weight `1/2` and `X = ∅` otherwise, rate `p b = 1/2` and `N b = {c₁, c₂}`, the set
`{c₁, c₂}` lies in the spread set with weight `1/2 > 1/4 = p b · p b`. The tail bound of the
spread set is a sum over the sets of points of `X` that cover `A`, which costs a factor `2 ^ V`
and a rate `p ≤ s ^ V`; the proved form above is the one in `FT/Noise/FaultSetBound.lean`. That
file proves its lemmas for the constant-rate predicate `SmallSetFlip.IsLocalStochasticSet`, not
for a new `FaultSetBound` with a rate function.

`image` covers unions: the union of two components of a fault set on `β ⊕ β` is the image under
`Sum.elim id id`, with rate `p₁ + p₂`; no independence is needed. `comap` covers restriction to a
subcircuit and to one stage. `biUnion` covers `stageSpread` / `extK` / `extRate` and the
"faults spread through a transversal gate" lemmas. `prod` is the only lemma that uses
independence; it is needed for i.i.d. models and for nothing else.

The adversary is bundled once:

```lean
/-- A fault law on `Loc` chosen by an adversary: a local stochastic weight and a kernel that
picks the fault operators given the fault set. -/
structure AdvLaw (Loc : Type*) (F : Finset Loc → Type*) (p : Loc → ℝ) where
  w : Finset Loc → ℝ
  isLS : IsLocalStochastic w p
  κ : (Φ : Finset Loc) → F Φ → ℝ
  κ_nonneg : ∀ Φ f, 0 ≤ κ Φ f
  κ_sum : ∀ Φ, ∑ f, κ Φ f = 1
```

This is the group `w, hw, κ, hκ0, hκ1` of the endpoint in section 2.3. Its relation to `AdvNoise`
(`AdvNoise.ofLocalStochastic` exists) should be an equivalence up to the output law; I did not
check whether the kernel form and the index form are already proved equivalent.

(iii) An instance provides a weight and a proof of `FaultSetBound`. Instances that exist:
`faultWeight p` (i.i.d., `isLocalStochastic_faultWeight`), `WindowedNoise.weight`, erasure with
Pauli (`erasurePauliRate`), `eventFaultPath`.

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| `IsLocalStochastic` | unchanged (132 files); gains `isLocalStochastic_iff` |
| `IsLocalStochasticSet` (18 files) | becomes an abbreviation of `FaultSetBound` with constant rate; its lemmas become corollaries |
| `AdvNoise` (67 files) | unchanged; gains `AdvNoise.faultSetBound` and constructor `AdvNoise.ofFaultSetBound` |
| 71 `isLocalStochastic_*` lemmas in 24 files | each is re-derived from the seven lemmas when its file is next touched; the three pushforward lemmas are deleted first |
| `FaultModel` (DEM mechanisms) | theorem: independent mechanisms with rates `q` give `FaultSetBound` on locations by `image` |
| `iidWeight` (`OverheadBookkeeping.lean`), `iidPauli` | restated through `faultWeight` |
| channels in `Quantum/Channel/*Noise*.lean` | out of scope here; they are state-level and connect at L2 state semantics |

Existing theorems that become corollaries: `isLocalStochastic_pushforward`
(`Counting/ToricTransversalCNOT.lean`) and `isLocalStochastic_pushforwardWeight`
(`Semantics/LossSemantics.lean`) are `pushforward`; `residual_rounds_isLocalStochastic` (24
hypotheses) is `biUnion` applied to a deterministic residual-containment statement (see L7);
`IsLocalStochastic.sum_le_prod_of_disjoint_witness` is the definition of `FaultSetBound` used with
a witness map.

### L4. Bad sets and the simulation schema

(i) Canonical types: `BadFamily`, `Avoiding`, `enumerator` (exist); QICLean
`totalVariationDistance` as the only distance, with `tvDist` as notation for it; and one schema.
Home: new `FT/Schema/`, split out of `FT/ThresholdTheorem.lean`.

```lean
/-- A simulation with a failure event: outside `fail` the run has the ideal law. -/
structure Simulation (w : Ω → ℝ) (run : Ω → Out → ℝ) (ideal : Out → ℝ) where
  fail : Finset Ω
  agree : ∀ ω ∉ fail, run ω = ideal

/-- Coupling: the mixed law is within the failure weight of the ideal law. -/
theorem Simulation.tv_le (S : Simulation w run ideal) (hw : IsProbDist w)
    (hrun : ∀ ω, IsProbDist (run ω)) (hid : IsProbDist ideal) :
    tvDist (fun o => ∑ ω, w ω * run ω o) ideal ≤ ∑ ω ∈ S.fail, w ω

/-- Counting: if failure forces the fault set to contain a member of `F`. -/
theorem Simulation.tv_le_enumerator (S : Simulation w run ideal) (X : Ω → Finset Loc)
    (F : BadFamily Loc) (hF : ∀ ω ∈ S.fail, ¬ F.Avoiding (X ω))
    (hX : FaultSetBound w X p) … : tvDist _ ideal ≤ F.enumerator p
```

`Simulation.tv_le` is `tvDist_mixture_le_pred`; the counting step is `prob_not_avoiding_le`.
Abort is handled as now, by `Out := Option Out'` and `liftIdeal`.

The second form of the schema is noise-to-noise and is what makes recursion possible. It exists
and is kept:

```lean
def LevelReduces (I) (N₁ : NoisyCircuit Loc₁ Out) (N₀ : NoisyCircuit Loc₀ Out) (q q' : ℝ) : Prop
structure LevelReduction (N₁ N₀) -- bad, malignant, sim, exists_disjoint_witness
```

The connecting theorems, which are missing today:

```lean
/-- A noisy circuit whose bad family is `F` is a simulation. -/
def NoisyCircuit.simulation (N : NoisyCircuit Loc Out) (F : BadFamily Loc)
    (h : ∀ Φ, F.Avoiding Φ → ∀ r : N.Real Φ, N.out r = N.ideal) (ν : AdvNoise N I) :
    Simulation ν.w (fun i => N.out (ν.real i)) N.ideal

/-- `FaultTolerant` is `Simulation` on `Ω = Finset Loc`. -/
theorem FaultTolerant.toSimulation …

/-- A level reduction to a circuit, followed by a simulation of that circuit, is a simulation. -/
theorem LevelReduces.simulation_comp …
```

(ii) Interface for generic theorems: `Simulation` (to TV), `LevelReduces` (to noise),
`BadFamily` with `enumerator`, and the algebra of bad families (`sum`, `prod`, `comp`, `compDisj`,
`LE`), which already has its enumerator lemmas.

(iii) An instance provides: the failure event (or bad family), the proof of `agree` (a
deterministic statement about fault sets, usually from L5 and L6), and an enumerator bound (a
counting lemma, or a finite computation for small gadgets).

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| `tvDist` (`ThresholdTheorem.lean:526`) | `notation`/`abbrev` for `totalVariationDistance`; restated lemmas deleted in favour of QICLean's or moved to `FT/Schema/Law.lean` |
| `AFT.tvDist` (`AFTCircuit.lean:49`) | deleted; `AFT.tvDist_mixture_le` replaced by the common lemma |
| `tvDist_map_le_of_agree`, `tvDist_le_of_mul_le` | move to `FT/Schema/Law.lean`; the first becomes a corollary of `Simulation.tv_le` |
| `GateStage.Fails`, `StageFails`, `MemFails`, `AncFails` | each becomes the `fail` field of a `Simulation` or the `bad` field of a `Stage` (L7) |
| `exRecBad`, `LevelReduction.malignant` | unchanged; they are instances |
| `statDist` in names | renamed with the files they are in |

Existing theorems that become instances: `FaultTolerant.tv_le`;
`AdvNoise.totalVariationDistance_out_ideal_le_sum_rate` (the bad family of all nonempty sets);
`qicCircuit_decoded_tv_le_of_ldpc` (bad family `halfBad` of clusters).

### L5. Decoders

(i) Canonical type: `Decoder P` for `P : DistProblem Con Obs ι` (exists). Home: new
`Code/Decoding/`, split out of `FT/Counting/Peierls.lean`; FTQCLean. A decoder for noisy syndromes
is a `Decoder` of the space-time problem `DistProblem.spacetime` (exists in
`FT/ConstantOverheadCircuit.lean`), so no second interface is needed for it.

(ii) Interface: three properties, each a `Prop` on a decoder, ordered by strength of what they
give.

```lean
/-- Adversarial radius: every error of weight at most `t` is corrected up to a non-logical error. -/
def Decoder.CorrectsWeight (D : Decoder P) (t : ℕ) : Prop :=
  ∀ e : ι → F2, hammingNorm e ≤ t → ¬ P.IsLogical (e + D.decode (P.H.mulVec e)) ∧
    P.H.mulVec (e + D.decode (P.H.mulVec e)) = 0

/-- Cluster property (exists): a failure contains a connected cluster at least half faulty. -/
def Decoder.IsClusterHalving …

/-- Residual property for single-shot decoding: with syndrome error `s`, the residual is
contained in a bounded-degree spread of the faults and has weight at most `α · |s|`. -/
structure Decoder.IsContracting (D : Decoder P) (r : ℕ) (N : ι ⊕ Con → Finset ι) : Prop where
  residual_subset : ∀ e s, hammingNorm e ≤ r → … support (residual e s) ⊆ (faults e s).biUnion N
```

Generic theorems stated against the interface:

| Hypothesis | Conclusion | Exists as |
|---|---|---|
| `IsClusterHalving`, degree bound, `FaultSetBound` | failure weight at most a cluster enumerator | `IsClusterHalving.prob_logicalFail_le_of_ldpc` (18 hypotheses; to be restated with bundles) |
| `IsMinWeight` | `IsClusterHalving` | `IsMinWeight.isClusterHalving` |
| `CorrectsWeight t` | `FaultTolerant` with bad family "all sets of size `t + 1`" | to add; the tower fields `dec_V`, `dec_dual` are this for `t = 1, 2` |
| `IsContracting`, `FaultSetBound` | residual is `FaultSetBound` with spread rate | `residual_rounds_isLocalStochastic` |

`IsContracting` as written is my reading of what `SmallSetFlipSingleShot.lean`,
`FT/Decoding/MultiRound.lean` (`IsRoundContracting`) and `IsSSFSector` establish. I read their
headers and statements only; the exact shape must be taken from those files.

(iii) An instance provides `decode` and a proof of one of the three properties.

| Decoder | Property | Source |
|---|---|---|
| minimum weight | `IsMinWeight` | `Peierls.lean` |
| small-set-flip on `hgp H₁ H₂` | `CorrectsWeight` (`add_ssfDecoder_hgp_both`), `IsContracting` (`exists_residual_hgp`) | `Stabilizer/SmallSetFlip*.lean` |
| matching on the toric code | `IsMinWeight` | `Counting/ToricMatchingThreshold.lean`, `Binary/Blossom*` |
| lookup for a distance-3 or 5 code | `CorrectsWeight 1` / `2` by finite check | tower `Certificate.dec` |
| union-find | none present | would need a `CorrectsWeight` or cluster proof; not designed here |

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| `IsWordDecoder H t δ`, `IsSympDecoder M t δ`, `IsDecoding`, `DecoderSpec`, `IdealDecoder` | one theorem each to `CorrectsWeight` on the corresponding `DistProblem`; definitions stay until their files are touched |
| `Classical.IsSyndromeDecoder`, `LinearCode.minWeightDecoder` | stay in `Classical/`; `DistProblem.ofLinearCode` connects them |
| `ErasureDecoder` | stays; erasure is a different problem type |
| `IsMinWindowDecoder`, `IsMinCostWindowDecoder` | instances of `Decoder` on a windowed space-time problem; bridge theorem |
| `DecodingGadget`, `AFT.Decoding` | not read in detail; expected to be `Decoder` plus circuit data |

### L6. Gadget sets, certificates, level reduction, thresholds

(i) Canonical types: the tower's `Gadgets` and `RGadgets μ` (gadget sets), the certificate
structures of `docs/tower_layers.md`, `LevelReduction`, `ToleratesRate`. Home: `FT/Tower/`. With
L2 in place, `Gadgets` is a family of `LocCirc (towerGates _)` indexed by logical operations; its
definition does not change.

(ii) Interface. The six tower hypotheses stay (`IsWellFormed`, `IsFT t`, `DistGE V (2t+1)`,
`IsFrameLogical`, `IsTracked`, `IsLogical`). A gadget set is used by the threshold theorems only
through:

```lean
/-- What a threshold theorem needs from one level of encoding. -/
structure Gadgets.LevelBound (G : Gadgets) (c : ℝ) (r : ℝ) : Prop where
  reduces : ∀ C q, q ≤ r → LevelReduces I (G.compile C).noisy C.noisy q (c * q ^ 2)
```

Rate conditions are bundled per protocol in a structure with named fields (for the
constant-overhead family: `memory : p ≤ hgpWitThreshold …`, `tower : levelRatio 1 p ≤ 1/2`,
`handoff : 40 * p ≤ memResRate …`).

The three threshold theorems as instances of L4:

| Theorem | Schema | What the instance supplies |
|---|---|---|
| concatenation (`Gadgets.toleratesRate_iterate`, `totalVariationDistance_out_ideal_le_levelRate`) | `LevelReduces.chain` then `NoisyCircuit.simulation` at level 0 | `Certificate` (finite checks), `exRecBound` |
| postselected (D5, `2490851156556 q^3`) | `Simulation` on the conditional law; abort is `none` in `Option Out` | `CertificatePE`, acceptance probability bound |
| LDPC memory and constant overhead | `Simulation.tv_le_enumerator` per stage, composed by L7 | `HGPSetup`, an `IsContracting` decoder, cluster enumerator |
| surface code memory (`surfaceCode_qicCircuit_decoded_tv_le`) | same as LDPC with `IsMinWeight` | degree bound, distance |

(iii) A code instance provides what `docs/tower_layers.md` lists: fragments, decoders, and the
`CSS.Checks*` finite checks. No change.

(iv) Bridges and retirements.

| Existing | Action |
|---|---|
| frame model `ECGadget.IsFTEC`, `GateGadget.IsFTGate`, `FTProtocol S L t` (`FT/FTProtocol.lean`) | rename the structure to `FrameFTProtocol`; add `FrameFTProtocol.toLevelReduction` if not present (`FTProtocol.levelReduces` in `FT/GenericThreshold.lean` appears to be it) |
| `FTProtocol C t L` (`FT/GeneralCode/Protocol.lean`) | rename to `GeneralCodeProtocol`; bridge to the frame model where the code is a stabilizer code |
| Kraus model `FT/Gadget/` (`IsFTGate/Prep/Meas/EC`, `FTGadgets`, `encCircuit`) | kept as the state-level model; one theorem: a tower `Certificate` with a sound `StateSem` gives `FTGadgets`. This is the "state-level anchoring" item (section 9) |
| hand layouts `FT/Threshold/Steane*` | frozen (section 5) |
| `FT/Gadgets.lean` (4601 lines, 497 dependents) | split by gadget kind in hub unit H3; no content change |

### L7. Protocols

(i) Canonical type: a stage with a residual, and one composition theorem. Home: new
`FT/Protocol/`. This generalises `composeStages_tv_le` (no residual) and `GateChain` (residual,
but specific to the HGP family).

```lean
/-- One stage of a protocol on locations `Loc`: it maps an input residual and a fault set to an
outcome and an output residual. `Good` is the invariant the next stage needs. -/
structure Stage (Loc R R' Out : Type*) where
  run : Finset Loc → R → Out × R'             -- frame level: deterministic given faults
  ideal : Out
  Good : R → Prop
  Good' : R' → Prop
  bad : BadFamily Loc
  correct : ∀ E r, bad.Avoiding E → Good r → (run E r).1 = ideal ∧ Good' (run E r).2

def Stage.comp (S : Stage Loc₁ R R' Out₁) (T : Stage Loc₂ R' R'' Out₂)
    (h : ∀ r, S.Good' r → T.Good r) : Stage (Loc₁ ⊕ Loc₂) R R'' (Out₁ × Out₂)
    -- bad := unionStageBad S.bad T.bad

theorem Stage.comp_enumerator : (S.comp T h).bad.enumerator (Sum.elim p₁ p₂)
    ≤ S.bad.enumerator p₁ + T.bad.enumerator p₂

/-- A protocol is a list of stages; its failure bound is the sum of the stage enumerators. -/
theorem Stage.simulation (S : Stage Loc R R' Out) (r : R) (hr : S.Good r)
    (hw : IsLocalStochastic w p) : Simulation w (fun E => Law.pure (S.run E r).1) (Law.pure S.ideal)
```

Two variants are needed and should be added only when the first use requires them:

* **Stochastic residual.** In the single-shot analysis the residual is not bounded
  deterministically; it is contained in a spread of the faults
  (`Decoder.IsContracting.residual_subset`). The invariant is then "`support r ⊆ (E ∩ past).biUnion
  N`", which is still a deterministic statement about `E`, and the probabilistic statement follows
  from `FaultSetBound.biUnion`. I believe `ConstantOverheadMemoryStages.lean` (`stageMarginal`,
  `stageSpread`) does this, but I did not read the proofs. If the residual there is bounded only
  in law and not as a function of the fault set, `Stage` must carry a law-valued residual and the
  composition theorem needs a kernel form; this is the main design risk of L7.
* **Outcome-dependent continuation.** Gate teleportation and magic-state injection choose the next
  stage from an outcome. The form is `T : Out₁ → Stage Loc₂ R' R'' Out₂` with a common location
  type, composed by `bindOptionLaw` as in `composeStages_tv_le`. Fully adaptive location types go
  through QICLean `Circuit`, not through `Stage`.

(ii) Interface for protocol theorems: `Stage`, `Stage.comp`, `Stage.simulation`.

(iii) A stage instance provides `run`, `Good`, `bad`, the proof of `correct` (from L5 and L6) and
an enumerator bound.

| Stage | Existing material | `bad` |
|---|---|---|
| memory (`T` rounds of syndrome extraction and decoding) | `MemFails`, `memPeierls`, `memory_residual_rounds_circuit` | cluster family |
| logical gate by teleportation | `GateStage`, `GateStage.Fails`, `FT/GateTeleportation.lean` | union of ancilla, memory and measurement families |
| ancilla factory | `AncillaQuality`, `FT/AncillaFactory.lean` (`IsFactory`, product measure `runWeight`) | tower failure family; the product measure is replaced by `FaultSetBound` on `JointLoc` |
| unencoding | `UnencodeGadget`, `Gadgets.Unenc.IsUnencodingSound`, `UnencodeBad.lean` | failure and region families (exist) |
| readout | `GateChain.Readout` | cluster family of the final round |
| state preparation | `FT/FTPreparation.lean` (frame model), `CSSBellPrep.lean` | not yet a stage; open |

(iv) Bridges and retirements. `GateChain Ω Q C T` becomes a list of stages over `cssGates`; its
theorems, the chain endpoint `CSSCode.hgp_sympGateChain_outcome_tv_le_of_jointNoise` (22
hypotheses) and the endpoint of section 2.3, are restated as `Stage.simulation` of a composition, with the bundles
`HGPSetup`, `AdvLaw`, rate conditions and `Readout`. `FaultTolerant.comp_union` and
`composeStages_tv_le` are the case `R = R' = PUnit`. `constant_overhead_with_factories` loses its
independence hypothesis once the factory is a stage on a joint location type.

### L8. Resources

(i) Canonical type: one record, computed from a `LocCirc`.

```lean
structure Cost where
  locations : ℕ        -- `Fintype.card C.Loc`
  qubits : ℕ           -- wires touched
  depth : ℕ            -- needs a layering, below
def LocCirc.cost (C : LocCirc G) (layer : C.Loc → ℕ) : Cost
```

`Frag` has no time-step structure (`docs/coverage/constant_overhead.md`, unit U8 CO-WIDTH, open),
so `depth` and width need an additional datum `layer : Loc → ℕ` compatible with `order` and with
disjointness of `wires` within a layer. This is added as an optional argument, not a field of
`LocCirc`, so that existing fragments are unaffected.

`GadgetLayout`, `MBGadgetLayout`, `ProtocolFamily` and `FT/Overhead/ConcatenatedOverhead.lean` are
arithmetic on numbers and stay; they take inputs from `Cost` instead of hand-entered constants.
QICLean `Circuit.total` remains the cost of adaptive circuits. This layer was read least.

### L9. Documentation, ledger, blueprint

One status record per source statement, stored as data and rendered to the Markdown tables that
exist now.

```toml
# data/ledger/<source>.toml
[[statement]]
source  = "Gottesman 2014"            # key into docs/references.md
label   = "Thm 4"                     # label or line range in the local source
kind    = "theorem"                   # definition | lemma | theorem | figure | remark
status  = "restricted"                # done | restricted | open | excluded
lean    = ["IsClusterHalving.prob_logicalFail_le_of_ldpc"]
scope   = "one sector; frame level; perfect initial block"   # required iff status = restricted
gap     = "docs/paper-gaps/<note>.tex"                       # required iff restricted or source error
trust   = "K"                         # K | V | X | H, as in docs/architecture.md
depends = ["FGL18:Thm6"]
```

Rules: `status = done` requires that no hypothesis of the Lean statement is absent from the source
(the faithfulness rule); `restricted` requires `scope` and `gap`. A script checks that every name
in `lean` exists (by text search over `FTQCLean/`; no build needed) and regenerates
`docs/coverage/*.md`. The "units of work" tables in the coverage files stay hand-written.
`docs/paper-gaps/` (about 95 notes) is unchanged. A blueprint does not exist yet
(`texra-blueprint.toml` says so); when it is started, each `statement` record becomes one
blueprint node, so the ledger is its seed and no second status list is created. The nine ledgers
(`docs/coverage/*.md`, `docs/gottesman_coverage.md`, `docs/trivedi_coverage.md`) are converted
one at a time.

## 5. What not to generalize

| Item | Why |
|---|---|
| `FT/Threshold/Steane*` hand layouts (about 160 files) | superseded by the tower result; frozen, no new dependents, no migration to `LocCirc`. Removal is a separate decision, because `FT/Threshold/SteaneFactoryLayout.lean` still has 135 dependents |
| `FT/AharonovBenOr/` (129 files, 30,329 lines) | not read; a separate formalization with its own model; leave as is until someone audits it |
| qudit and field variants (`QuditPauli`, `FieldPauli`, `QuditStabCode`, `QuditStabCircuit`, …) | L2–L7 are stated for qubits (`F2`). Generalizing the FT layers over the local dimension would multiply every statement for no present user |
| a typeclass hierarchy over code types | `LinearCode`, `CSSCode`, `StabCode`, `BasedComplex` are connected by functions; a class `IsCode` would add elaboration cost and no theorem |
| Mathlib measures, `PMF`, kernels | all sample spaces are finite; finite sums suffice and are what 132 + 67 files use |
| a common type for adaptive and static circuits | static circuits need a fixed `Loc` for counting; adaptive ones are QICLean `Circuit`. Bridged, not merged |
| instance kernel checks | stay per instance; they are the instance. Only their placement changes (R5) |
| certificate structures of the tower | eleven structures look redundant but encode different fault-tolerance strengths; `docs/tower_layers.md` documents them and they are not merged |
| decoders as algorithms with running time | L5 is about correctness properties. Running-time statements are out of scope |
| `Machine/`, `Cert/Checker.lean`, `Crypto/` | not read; outside the fault-tolerance argument |
| a category of codes or of circuits | no theorem in the library needs functoriality beyond `map` along an equivalence |

## 6. The QICLean boundary

Policy (from `docs/qiclean_reuse.md`): generic quantum information has one home, QICLean; FTQCLean
does not duplicate it. QICLean changes need a release tag and a pin bump, so each item below is
first built in FTQCLean and moved only when stable.

| Item | Now | Proposal |
|---|---|---|
| `totalVariationDistance`, `IsProbDist` | `QICLean/Channel/POVM/Helstrom.lean` | stay; add the law lemmas of `FT/Schema/Law.lean` (`map`, mixture, coupling) upstream as a small file next to them (U3 of the old plan) |
| finite laws: `Law.map`, `Law.pure`, mixtures | restated in several FTQCLean files | `FT/Schema/Law.lean` first, then upstream |
| outcome law of a circuit | `QICLean/Circuit/Core/Outcome.lean` (`outcomeProb`) | used by the record ⇔ state bridge; no change |
| static located circuits, gate replacement at a location | absent upstream (`qiclean_reuse.md` §4); `LocCircuit` locally | `LocCirc` stays in FTQCLean until the three gate sets use it; then propose `LocCirc.toQIC` and the multilinear `eval` upstream (U4) |
| light cone through feedback (U5), `Fin 2` versus `ZMod 2` basis | open upstream | not needed by this design |
| `FaultSetBound`, `BadFamily`, `Simulation` | FTQCLean | stay; they are about fault sets, not channels |

## 7. Directories and namespaces

Target layout. Only directories marked "new" are created; nothing else is renamed except in unit
M12.

| Directory | Layer | Content | Import rule |
|---|---|---|---|
| `Binary/`, `Symplectic/`, `Pauli/` | L0 | as now, plus `Binary/F2Support.lean` | Mathlib |
| `Classical/`, `Stabilizer/`, `Codes/` | L1 | as now | L0 |
| `Code/Decoding/` (new) | L1, L5 | `DistProblem`, `Decoder`, properties, cluster counting | L0, L1 |
| `Circuit/Located/` (new) | L2 | `GateSet`, `LocCirc`, `FrameSem`, bridges | L0; QICLean for `StateSem` only |
| `Clifford/`, `Circuit/`, `Semantics/` | L2 | as now | |
| `FT/Noise/` | L3 | `LocalStochastic.lean`, new `FaultSetBound.lean`, models | Mathlib, `IsProbDist` |
| `FT/Schema/` (new) | L4 | `Law`, `BadFamily`, `Simulation`, `FaultTolerant`, `NoisyCircuit`, `LevelReduction` | L3 |
| `FT/Tower/` | L6 | as now | L2–L5 |
| `FT/Protocol/` (new) | L7 | `Stage`, composition, memory, teleportation, factory, readout | L2–L6 |
| `FT/LDPC/` (new, M12) | instances | the 14 `ConstantOverhead*` files and SSF circuit results | |
| `FT/Transversal/` (new, M12) | instances | the 42 `AFT*` files | |
| `FT/Models/` (new, M12) | instances | toric, DKLP, surgery files now in `FT/Counting/` | |
| `FT/Resource/` | L8 | `Cost`, overhead arithmetic | |

Namespaces: the library namespace is `FTQCLean`. New declarations go in `FTQCLean` or a
sub-namespace named after the directory. The root-namespace core objects (`IsLocalStochastic`,
`BadFamily`, `DistProblem`, `NoisyCircuit`, `AdvNoise`, `LevelReduces`) are moved into `FTQCLean`
in unit M12 only, in one pass, because the move touches several hundred files. `FTQC.MultiRound`,
`Steane713` versus `Steane`, `Gadget` versus `Gadgets` are normalised in the same pass. Extensions
of Mathlib and QICLean namespaces (`Matrix`, `Finset`, `CSSCode`, `Kraus`) stay where they are.

## 8. Migration units

Rules for every unit: the library builds after it; no statement of an existing theorem changes
unless the unit says so; a unit that edits a hub (R6) is marked **hub** and should be merged when
a full rebuild is acceptable. Lake recompiles every dependent of a changed module, so a hub edit
recompiles the heavy check modules (D5 `PrepDetectors`, `SteaneFactoryLayout`, `Codes/Quantum/Small`
dependents) whatever the edit is. Non-hub units add files or edit modules with few dependents and
do not trigger those rebuilds. Sizes: S under 300 changed lines, M 300–1000, L more.

The order puts first the units that remove the most duplication per line changed and that
unblock the open items.

| Unit | Goal | Files touched | Deleted | Risk | Size |
|---|---|---|---|---|---|
| M0 | Ledger record format and checker script; convert `docs/coverage/constant_overhead.md` as the first ledger | `data/ledger/`, `scripts/`, one coverage file | — | none (no Lean) | S |
| M1 | `FT/Schema/Law.lean`: finite-law lemmas in one place; `AFT.tvDist` removed | new file; `FT/AFTCircuit.lean` (38 dependents), `ConstantOverheadChainRun.lean`, `AFTMidAdaptiveBorn.lean` | `AFT.tvDist` and its lemmas; two restated coupling lemmas | low; `AFT.tvDist` is definitionally the QICLean expression, but `unfold`/`simp` call sites may need edits | S |
| M2 | `FT/Noise/FaultSetBound.lean`: the predicate, the two `iff` lemmas, the seven lemmas | new file importing `LocalStochastic.lean` | nothing yet | low; `image` and `biUnion` are new proofs (sum over sections) | M |
| M3 | Use M2: `IsLocalStochasticSet` becomes an abbreviation; the three pushforward lemmas and the restriction lemmas of `ConstantOverhead*` and `AFTCNOTLocalStochastic.lean` become corollaries | `Stabilizer/SmallSetFlipSingleShot.lean` (29 dependents), about 10 leaf files | about 30 of the 71 lemmas | medium; proofs that unfold `IsLocalStochasticSet` | M |
| M4 | `FT/Schema/Simulation.lean`: `Simulation`, `tv_le`, `tv_le_enumerator`, `FaultTolerant.toSimulation`, `NoisyCircuit.simulation`, `LevelReduces.simulation_comp` | new file | — | low | S |
| M5 | Bundles for the constant-overhead family: `HGPSetup`, `AdvLaw`, named rate structure, use of `GateChain.Readout`; restate the endpoint and the theorems with at least 16 hypotheses in `ConstantOverhead*` | 14 `FT/ConstantOverhead*.lean` files (leaf cluster; largest dependents count 29) | no theorem; the repeated binder groups | medium; statement changes inside the cluster only. Old statements kept as one-line corollaries until M8 | M |
| M6 | `Code/Decoding/Property.lean`: `CorrectsWeight`, `IsContracting`, the four generic theorems of L5, bridge theorems from `IsWordDecoder`, `IsSympDecoder`, `IsDecoding`, SSF, min weight | new files; no edit of `Peierls.lean` | — | medium; `IsContracting` must be fitted to the SSF statements | M |
| M7 | `Circuit/Located/`: `GateSet`, `LocCirc`, `append`, `sigma`, `FrameSem`, `frameRun`; gate set `cssGates` and circuit `syndromeRounds` with a location equivalence to `ExtLoc` | new files; `FT/ConstantOverheadCircuit.lean` gains the equivalence | — | medium; design of `FrameSem.step` | M |
| M8 | `FT/Protocol/Stage.lean`: `Stage`, `comp`, `simulation`; memory, gate, readout stages for the HGP family; `GateChain` theorems restated as compositions | new files; `ConstantOverheadGate*.lean`, `ConstantOverheadMemory*.lean` | `StageFails`, `Fails`, `MemFails` as separate definitions; the corollaries kept in M5 | high; depends on the residual question of L7 | L |
| H1 **hub** | Split `FT/Counting/Peierls.lean` into `Binary/F2Support.lean`, `Code/Decoding/{DistProblem,Decoder,Cluster}.lean`; split `FT/ThresholdTheorem.lean` into `FT/Schema/{OptionLaw,FaultTolerant,Compose}.lean` and a remainder; `tvDist` becomes notation; old modules stay as import-only files | 2 hubs (534 and 53 dependents) | restated TV lemmas | low in content, full rebuild | M |
| M9 | L1 presentations: `CSSCode.Presentation`, `sector`, `StabCode.toSymp` with the `DistGE` equivalence; `F2Complex` and `F2ChainComplex` restated on `BasedComplex` | new file; 3 leaf files | two complex types | low | S |
| M10 | Private duplicates: one public lemma for each of the 127 repeated private names, in `ForMathlib/` or `Binary/`; delete copies leaf-first | about 100 files, none a hub if the hub copies are left for H3 | about 200 private declarations | low; mechanical | M |
| M11 | Rename the two `FTProtocol` structures; add `FrameFTProtocol.toLevelReduction` if missing; `LocCircuit` renamed `MultilinearCirc` | `FT/FTProtocol.lean`, `FT/GeneralCode/Protocol.lean`, `FT/Location/*` and their users | — | low | S |
| H2 **hub** | `Frag Q := LocCirc (towerGates Q)`; `pauliModel` stated as `LocCirc.noisy`; frame ⇒ record bridge stated once for `towerGates` | `FT/Tower/Circuit.lean` (237 dependents), `Register/Circuit.lean` | the duplicate frame-reduction statement for registers, if it then follows | medium; structure eta and field-name changes in 126 files; rebuild of all tower checks | L |
| M12 **hub** | Directory moves (`FT/LDPC/`, `FT/Transversal/`, `FT/Models/`), root-namespace objects into `FTQCLean`, namespace normalisation | several hundred files | — | low in content; one full rebuild; best combined with a toolchain bump | L (mechanical) |
| H3 **hub** | Split `FT/Gadgets.lean` (4601 lines) and the other hubs over 2000 lines by topic; move finite checks out of `Codes/Quantum/Small.lean` and `Codes/Classical/Small.lean` into leaf modules (R5) | about 8 hubs | — | medium; import cycles must be avoided | L |
| M13 | Record ⇔ state bridge for `LocCirc` (`StateSem`, `toQIC`, `noisy_out_eq_outcomeProb`) for `stabGates` and `towerGates` | `Circuit/Located/State.lean`, reuse of `Semantics/CircuitBridge.lean` | — | high; needs static-shape circuits in QICLean or a local bridge | L |
| M14 | Remaining ledgers converted; coverage tables generated | `data/ledger/`, `docs/coverage/` | hand-maintained status columns | none | M |

Notes on the order. M1–M4 are additive and independent of each other except M3 after M2; they can
be done in parallel. M5 can start at once and gives the largest visible reduction in statement
size. M6 and M7 are independent. M8 needs M2, M4, M5, M6, M7. H1 can be done at any point after M4
and M6 have fixed the target file names; H2 after M7 and after `cssGates` has shown that the
`GateSet` design holds. M12 and H3 are last.

## 9. Prerequisites of the open mathematical items

| Open item | What is missing | Units needed first |
|---|---|---|
| threshold for constant overhead independent of the block length (the `ε, k₀` form; for the chain of memory and teleported-gate stages the threshold no longer depends on the decoding radius `d`, by the witnessed regions of FGL Lemma 19 rather than a contracting decoder; now carried by the single-shot engine, `SingleShotCSSFamily.staggered_overhead_tele_frame`) | an `IsContracting` decoder property with constants depending only on degrees and expansion; the residual bound as `FaultSetBound` with a rate independent of `n`; percolation bound `prob_maxConnAlpha_ge_le` used through L5 | M2, M3, M6; then M8 for the chain |
| two error sectors from one interleaved extraction circuit | one circuit `syndromeRounds` over `cssGates` with both check types; the two sector problems from `Presentation.sector`; both sector fault sets obtained from one location fault set by `FaultSetBound.image`; failure is the union of the two sector failures, so no independence is needed | M2, M7, M9; then M8 |
| state-level anchoring (`cssGate` prepares `(I ⊗ Ū)|Φ̄⟩`; frame results imply state results) | `StateSem` for the gate sets and the frame ⇒ record and record ⇔ state bridges; a tower `Certificate` with sound state semantics gives the Kraus-model `FTGadgets` | M7, H2, M13; QICLean static-shape circuits (U4) or a local substitute |
| initial-state preparation (the perfect initial block is a hypothesis today) | a preparation `Stage` with `R = PUnit` whose `Good'` is the memory invariant; uses unencoding (`UnencodeBad.lean`, coverage unit U15) and `FT/FTPreparation.lean` | M2, M6, M8; coverage units U15, U16 |
| universal gate set through magic states | outcome-dependent continuation of stages (the Clifford correction after the teleportation measurement); a factory `Stage` on a joint location type, which removes the product-measure hypothesis of `constant_overhead_with_factories`; adaptive gadgets in the tower (coverage unit U17) for the distillation circuits | M2, M8 with the continuation variant; coverage units U17, U18; for state-level statements also M13 |
| separate locations for the teleportation circuit and the final readout; record-adaptive adversary | `LocCirc.append` of the memory, teleportation and readout circuits; `AdvLaw` with a kernel that may depend on the record | M7, M8; the record-adaptive kernel needs a statement of `Simulation` over `Ω = Finset Loc × Record`, which the definition of section 4 L4 already allows |

## 10. Uncertainties

* Not read beyond file names and headers: `FT/AharonovBenOr/`, most of `FT/Threshold/Steane*`,
  `FT/Assumptions/`, `Crypto/`, `Machine/`, `Cert/Checker.lean`, most `FT/AFT*.lean` bodies,
  `FT/Gadget/` internals, `FT/Tower/Tableau/` internals, `Codes/Relations/`, `docs/references.md`,
  `docs/eczoo*.md`, the bodies of `docs/gottesman_coverage.md` and `docs/trivedi_coverage.md`.
  QICLean `ManyBody/Sites` was not opened; its description was taken from QICLean's own overview.
* The residual question of L7: whether the single-shot residual is bounded as a deterministic
  function of the fault set in the existing proofs. The `Stage` design assumes it is. If not,
  M8 needs a law-valued residual.
* `FrameSem.step` is a sketch. The tower's actual fault alphabet per `Kind`, and how measurement
  outcome flips are represented, must be taken from `FT/Tower/Circuit.lean` and
  `FT/Tower/FrameReduction.lean`.
* `Decoder.IsContracting` is a sketch of what the small-set-flip single-shot files prove; the
  hypotheses on the syndrome error and the form of the weight bound were not copied from the
  source.
* Whether a bridge from the frame-model `FTProtocol` to the tower `Gadgets.IsFT` exists. I saw
  `FTProtocol.levelReduces` in `FT/GenericThreshold.lean` but not a theorem relating the two gadget
  notions.
* Whether `AdvNoise` and the kernel form `(w, κ)` are already proved equivalent.
* The names `Symp.ofX` / `Symp.ofZ`, `CSSCode.ofCheck`'s argument list, and `CSSCode.map` are
  guesses at existing names.
* Counts: hypothesis counts come from a binder-pattern scan and miscount instance-implicit and
  anonymous-constructor arguments; dependent counts come from `import` lines and are exact only
  if every module is reachable from the root; the `sorry` and `native_decide` hits were not
  inspected; the pinned QICLean was compared with the local checkout for one file only.
* The claim that `AFT.tvDist` is definitionally the QICLean expression is from reading both
  definitions, not from elaboration.
* The cost of the hub units in build time was not measured; no build was run.
* L8 is the least grounded layer; the overhead files were read only at the level of their
  top-level definitions.
