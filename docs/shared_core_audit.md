# One definition per concept: audit of the bottom layer (January 2027)

This audit lists every definition in FTQCLean that encodes one of the library's core objects, picks
the canonical one for each concept, and says how every other variant should move onto it. It
replaces nothing: `docs/audits/shared_core_audit.md` (23 December 2026) covers the middle layer
(gadget tables, realizations, `Kit` against `Book`) and is still the reference there; §7 below
corrects its paths. This audit concentrates on the bottom layer: codes, Pauli operators, vectors
over `F2`, syndromes and decoders, and on the places where two developments meet.

`†` after a name marks one that is not in this tree: on the other branch only, deleted by
this work, or never built.

**Sources.** `origin/main` at a0dbc0d3 (8,125 Lean files), read with grep and by reading the
definitions, and the branch `claude/affectionate-franklin-3fzvmv` at f4c63f45 (read with
`git show`; entries from it are marked **[branch]**). Use counts are the number of files that
mention the name (`grep -rlw NAME FTQCLean | wc -l`); a short name such as `syn` or `Frame` is
over-counted and marked *(overloaded)*. "No bridge" means no lemma relating the variant to the
canonical definition was found.

**Work done in this pass** is in §6. Everything else is plan.

## 0. Summary

1. **The core types are already single.** `GenPauli`/`Pauli`, `Symp`, `F2`, `StabCode`, `CSSCode`,
   `QCode`, `IsLocalStochastic`, `AdvNoise`, `NoisyCircuit` and `LevelReduction` have one definition
   each, and the developments (Gottesman's book, AGP, ABO, the thresholds) all use them. No second
   Pauli type, no second stabilizer-code type and no second local-stochastic predicate exists.
2. **The duplication is in local encodings of the same data**: the Steane and Hamming codes in
   two position conventions and three carriers (`F2` vectors, `Bool` words, packed `ℕ`), Pauli
   operators as bit pairs without phase (about 20 local types), syndromes written out per file
   (about 20), Hamming weights and parities (about 15), and "CSS data" structures that hold two check
   matrices without a map to `CSSCode` (about 10).
3. **The largest single gap was a missing identification**: `Symp ι K` had no equivalence with
   `(ι → K) × (ι → K)` or with `ι → K × K`, so every pair-based variant converted by hand, and five
   files defined the second one themselves. Both are now `Symp.equivProd` and `Symp.equivPi` (§6).
4. **The Steane code exists in two conventions.** Canonical `Steane713`/`Hamming743` read column `i`
   as the binary expansion of `7 − i` (Gottesman, eq. (4.6)). The CSS tower, the AGP tower, the flag
   circuits and the fresh-ancilla memory read column `i` as `i + 1` (AGP eq. (60)). The two differ by
   reversing the 7 positions (and the 3 rows). The reversal is now stated once, as
   `Steane713.labelCSS := Steane713.css.reindex Fin.revPerm` with its parameters, and every
   binary-label copy found is bridged to it (§6).
5. **The middle layer** (circuit types, realizations, levels) is where most duplication by size
   remains: 4 `ACircuit`s, 2 `MCircuit`s, 2 `OutCirc`s, 7 unrelated `Schedule`s, 45 local
   location types, about 40 recursive `tower` functions. Most levels already reduce to the shared
   `LevelReduction` (through `SimLevel`); the circuits do not share a location type.

## 1. Codes

### 1.1 The Hamming `[7, 4, 3]` code and the Steane `[[7, 1, 3]]` code

Convention A = column `i` is `7 − i` in binary, first row most significant (Gottesman (4.6)).
Convention B = column `i` is `i + 1` in binary, row `k` the bit `2^k` (AGP eq. (60)).

| definition | file | carrier | conv. | uses | bridge to canonical |
|---|---|---|---|---|---|
| **`Hamming743.checkMatrix`, `.code`, `.decoder`** (canonical) | `Codes/Classical/Hamming743.lean:55` | `Matrix (Fin 3) (Fin 7) (ZMod 2)` | A | 80 | — |
| **`Steane713.css`, `.code`, `logicalX/Z`** (canonical) | `Codes/Quantum/Small/CanonicalCodes.lean:335` | `CSSCode (Fin 7)` = `ofWeaklySelfDual Hamming743.code.dual` | A | 239 | — |
| `binaryHammingMatrix`, `binaryHammingCode` (all `r`) | `Classical/HammingCode.lean:345` | indexed by nonzero vectors | — | 9 | `BinaryHamming.reindex_css_three` (`Codes/Quantum/Hamming/Binary.lean:530`) via `steaneEquiv` |
| `tri7` (colour code) | `Stabilizer/TopologicalCodes/ColorCode.lean:764` | faces | A | 27 | `tri7_checkMatrix_eq`, same file |
| `steaneH`, `steaneR`, `steaneL` | `Cert/Checker.lean:1521` | packed `PMat` `[15, 51, 85]` | A | 1 | `steaneBridge` (:1533) |
| `Stab.hamLeader` | `FT/ExRec/Hilbert/Steane/Readout.lean:56` | minimum-weight decoder of `checkMatrix` | A | 1 | defined from it |
| `Steane.report` | `FT/Threshold/Steane/Syndrome.lean:26` | `checkMatrix *ᵥ m` | A | — | by definition |
| `Tower/Codes/Steane`: `cls`, `clsOf`, `decN`, `steaneData` | `FT/Tower/Codes/Steane/Code.lean:53` | packed `ℕ` | A | 4 | `Steane.steaneChecks` uses `Steane713.css` |
| `CSSTower.syn`, `col`, `corr`, `dec`, `Exact`, `Near` | `FT/Tower/CSS/Circuits/Steane.lean:95` | `Fin 7 → Bool` | **B** | 14 (namespace `CSSTower`: 399) | **new**: `CSSTower.toF2_syn`, `syn_eq_zero_iff(_rev)`, `exact_false_iff(_rev)`, `toF2_corr`, `ofBool_dec` |
| [branch] `synM`†, `synM_eq`†, `hamLeader_synM`† | `FT/Threshold/AGP/Hilbert/ECFault.lean:232` | `checkMatrix *ᵥ` of bits | A, reversal by hand (`Fin.rev` in `ECFrame.lean:207,247`) | branch | by hand; the new lemmas give it |
| `Steane713.labelBit` | `FT/Gadget/ECGadgets.lean:122` | `F2` | **B** | 4 | **new**: `Steane713.labelBit_eq`, `labelBit_eq_checkMatrix` |
| `CoherentCorrection.hammingChecks` (used by `MeasurementFreeSteane`) | `FT/Noise/FreshAncillas/FreshAncilla.lean:398` | `Matrix (Fin 3) (Fin 7) (ZMod 2)` | **B** | 4 | **new**: `CoherentCorrection.hammingChecks_eq` (`rfl`) |
| `AGP.syn`, `par`, `corr`, `dec` | `FT/Threshold/AGP/Malignant/CNOTExRec.lean:79` | packed `ℕ` | **B** | 4 | **new**: `AGP.ofNatBit_syn` (bitwise, words < 128) |
| `AGP/Grid` decoder (`cb`, `logic`, `% 8` arithmetic) | `FT/Threshold/AGP/Grid/Decoder.lean` | packed `ℕ` | B | Grid only | none (a certificate format; leave) |
| `LocationSteane.gen6`, `steaneV` | `FT/Flag/Codes/LocationSteane.lean:89` | `Symp (Fin 7) F2` via `labelBit` | B | 1 | through `labelBit_eq` |
| `SteaneProtocol.steaneCodeV`, `circ` | `FT/Flag/Codes/SteaneProtocol.lean:67` | `Symp` | own order | 3 | `steaneProtocol : FTProtocol Steane713.code …` (:142) |
| `CircuitMemory.TimeVarying.steane` | `FT/CircuitMemory/TimeVarying/SteaneFlags.lean:67` | schedule via `labelBit` | B | — | through `labelBit_eq` |
| private `hammingCol`, `hammingSyn`, `isSteaneEven/Odd` | `Quantum/Code/AME/QuditGraph.lean:1033` | `ZMod 2`, `Bool` | B | 1 | private: cannot be bridged; inline `Hamming743.labelMatrix` |
| `FactoryY.gen` (general `k × n`) | `FT/NearestNeighbor/LineMagic/FactoryY.lean:55` | `Bool`, `(i+1).testBit j` | B | — | none; is the `n = 7` case of `labelMatrix` |
| `Surface.steaneList`, `steaneIn` (encoder) | `FT/Surface/Universal/GateSet.lean:253` | `F2` | own order | — | none |
| `ECGadgets.steanePlusCSS`, `steaneZeroCSS` | `FT/Gadget/ECGadgets.lean:981` | generic in `C : CSSCode` | — | — | (not a Steane code: Steane-method ancillas for any CSS code) |

The 15-qubit analogues (`QRM15.vecOf`, `MeasurementFree.Universal.Magic.rmH`,
`Codes/Quantum/Distillation/Correct.syn`) are in convention B or use `binaryHammingMatrix`; they were
not bridged in this pass.

**Canonical.** `Hamming743` and `Steane713` (convention A). They carry the certified facts
(parameters, decoder, self-duality, double evenness, transversal gates) and are the most used.
Convention B is the one of the AGP paper and of most circuits; it is now a named, proved variant:
`Hamming743.labelMatrix`, `Hamming743.labelCode`, `Steane713.labelCSS` (§6).

**Plan.**
- Convention-B copies stay where they are (they match the papers and the circuits' qubit order)
  and use the bridges of §6 instead of reversing by hand. On the branch, `hamLeader_synM`† and the
  `Fin.rev` in `ECFrame.lean` can be replaced by `CSSTower.toF2_corr` and
  `Hamming743.labelMatrix_mulVec` once that branch is merged (the files are that branch's, so
  this pass did not touch them). Size: one or two lemmas in `ECFault.lean`, about 30 lines.
- `QuditGraph`'s private copy: replace by `Hamming743.labelMatrix` (one file, about 20 lines).
- `FactoryY.gen`: state `gen (k := 3) (n := 7) = labelMatrix` as a bridge (one lemma).
- Do **not** switch `Steane713` to convention B: 239 files, and the certified matrix is the book's.

### 1.2 Stabilizer codes

| definition | file | uses | bridge |
|---|---|---|---|
| **`StabCode ι`** (canonical) | `Stabilizer/Basic.lean:54` | 1,247 | — |
| constructors `ofSubgroup`, `Pauli.ofChecks`, `ofGenerators`, `ofSigns`, `ofHat`, `ofGraph`, `stateStab`, `QCode.stabCode` | `Basic.lean:143`, `Generators.lean:212,233`, `Bounds/CodeCounting.lean:112`, `Bounds/PropagationRules.lean:34`, `Measurement/GraphState.lean:150`, `FT/Gadget/AncillaStateStabilizer.lean:94`, `Hilbert/CodeSpace.lean:116` | — | constructors of the canonical type |
| `stabOfIsotropic` | `Stabilizer/Convolutional.lean:433` | — | duplicates `StabCode.ofHat`; both have `hat = V` lemmas, no equality lemma |
| isotropic `V : Submodule F2 (Symp ι F2)` as a code | `FT/ExRec/Generic.lean` (`DecoderSpec`), `FT/Tower/Certificates/*` | — | `StabCode.hat` / `ofHat` |
| `StabFrame` | `Clifford/Frame.lean:253` | 14 | `IsValid.stabCode` (:356) |
| `StabCode.Frame`, `LogicalFrame` | `Stabilizer/Frame.lean:55`, `Logical.lean:56` | 54 | on `StabCode` |
| `QuditStabCode`, `FullQuditStabCode` | `Stabilizer/Qudit/Prime.lean:294`, `Qudit/AllPrimes.lean:57` | 35, 2 | `toQuditStabCode`, `ofQuditStabCode`, `toStabCode` (`p = 2`), `ofStabCode` (`AllPrimes.lean:219–290`) |
| `FieldStabCode`, `EvenFieldStabCode` | `Qudit/PrimePower.lean:184`, `Qudit/EvenField.lean:186` | 42, 30 | **new** (§6.1): `FieldStabCode.equivQuditZMod` over `ZMod p`, `EvenFieldStabCode.equivStabCode` over `ZMod 2`; none for proper extension fields (only `ofCSS`, `ofIsotropic`) |
| `SubsystemCode`, `EAQECC`, `QConvCode`, `ColorComplex2D/3D` | `CodeFamilies/Subsystem.lean:101`, `CodeFamilies/EAQECC.lean`, `Convolutional.lean:535`, `TopologicalCodes/ColorCode.lean` | 12, 14, 7 | all bridged (`ofStabCode`, `ofCSS`, `truncated`, `tailBiting`, `toCSSCode`) |
| `PackedStabilizer` | `Codes/Zoo/PackedStabilizer.lean` | — | `toSymp`, `form_toSymp`, `weight_toSymp` |

**Plan.** Canonical `StabCode`. Add `stabOfIsotropic = ofHat` (or delete `stabOfIsotropic`, 1
file). Bridge `FieldStabCode` at prime order to `QuditStabCode`, and `EvenFieldStabCode` over
`GF(2)` to `StabCode` (medium: the phase conventions differ; about 150 lines each).

### 1.3 CSS codes and check-matrix problems

| definition | file | uses | bridge |
|---|---|---|---|
| **`CSSCode ι`** (canonical), `ofCheck`, `ofDualLe`, `ofWeaklySelfDual`, `toStabCode`, `reindex` | `Stabilizer/CSS.lean:70`, `Codes/Quantum/CSSReindex.lean:79` | 742 | — |
| `DistProblem Con Obs ι` (one sector: `H`, `L`) | `FT/Counting/Peierls.lean:265` | 172 | `CSSCode.xDistProblem`/`zDistProblem` (:1103/1111), `distGE_x/zDistProblem_iff`; `Cert.toDistProblem` |
| `CodeGrowth.Code` (`HX HZ xL zL`, `orth`) | `FT/Gadget/CodeSurgery/CodeGrowthStep.lean:265` | 5 | `Code.ofCheck`; **new**: `Code.toCSSCode` (§6.1) |
| `CNOTCircuit` (`HX HZ xLog zLog`, no orthogonality) | `FT/AlgorithmicFT/CNOT/Layer.lean:243` | 10 | **no bridge** |
| `SingleShotEngine.Spec` (`HX HZ`) | `FT/Tower/SingleShotEngine/Circuit.lean:282` | — | **no bridge** |
| `JointCircuit`, `FoldCode` (fold-symmetric `H`, `σ`) | `FT/AlgorithmicFT/Fold/Joint.lean:91`, `JointLayers.lean:385` | 11, 12 | **no bridge** |
| `CodeDeformation.Stage` (`gens : Bool → List (Fin n → F2)`) | `FT/Gadget/CodeSurgery/CodeDeformation.lean:279` | — | **no bridge** |
| `CSSCert`, `CSSBridge` (packed) | `Cert/Checker.lean:588,1429` | — | `PackedCSS.code`, `PackedCSS.bridge` |
| `RGCode`, `RG.Code`, `TorusData` (`H : (ι→F2)→ₗ(κ→F2)`, `S`) | `FT/Decoding/RG/Decoder.lean:54`, `LogBarrier.lean:66`, `Threshold.lean:181` | 4, —, 6 | **no bridge** to `CSSCode` / `DistProblem` |
| `MidSchedule`, `TransversalSpread`, `Initialization.Checks`, `Extraction.Scan` (check + logical matrices) | `FT/AlgorithmicFT/Adaptive/MidCircuit.lean:159`, `CNOT/TransversalSpread.lean:~80`, `FT/Surface/Initialization/Signal.lean:22`, `FT/Surface/Syndrome/Color.lean:23` | — | **no bridge** to `DistProblem` |
| `SlotCode`, `DoublyEvenCode`, `TopCode.IsCSS` (pairs of `LinearCode`s) | `FT/Tower/Magic/SlotCode.lean:92`, `FT/AharonovBenOr/CSSMachine/Code.lean:71`, `FT/Knill/Computation.lean:134` | 16, 9, — | **no bridge** |

**Plan.** Canonical `CSSCode` (and `DistProblem` for one sector). For every structure with
`HX HZ` and an orthogonality proof add `toCSSCode := CSSCode.ofCheck HX HZ orth` and keep the
structure (it carries circuit data as well). Size: one definition and a `toStabCode` lemma per
structure, 10–40 lines each, 8 structures. `CNOTCircuit` has no orthogonality field: its bridge
needs the field as a hypothesis. `SlotCode`/`DoublyEvenCode`: `toCSSCode` from the two codes.

### 1.4 Syndromes

| definition | file | uses | bridge |
|---|---|---|---|
| **`Pauli.syndrome M P`** (canonical, Gottesman Def. 3.10), `syndromeHom`, `syndromeSpace` | `Stabilizer/Syndrome.lean:46` | about 60 | — |
| `HierarchyTeleportation.pauliSyn`† | was `FT/Gadget/Teleportation/HierarchyTeleportation.lean:724` | 3 | **deleted in this pass; users migrated** (§6) |
| `ClusterChannels.syn` (on `Symp`) | `FT/Counting/FaultClusters/ClusterChannels.lean:177` | — | **new**: `ClusterChannels.syn_toSymp` |
| `PauliFrame.syn` (argument order swapped) | `FT/Gadget/FrameGadgets.lean:594` | 24 | **new**: `PauliFrame.syn_eq_stabSyn`, `PauliFrame.syn_toSymp` |
| `StabCode.stabSyn` | `FT/Counting/Percolation/StabKovalevPryadko.lean:473` | 2 | **new**: `PauliFrame.syn_eq_stabSyn` |
| qudit `syndrome`, `LDPC` linear-map `syndrome`, convolutional `syndrome` | `Qudit/Prime.lean:155`, `LDPC/LocalSyndrome.lean:78`, `Convolutional/Decoding.lean:172` | — | own bridges except the LDPC one |
| `PackedStabilizer.syndrome` | `Codes/Zoo/PackedStabilizer.lean:256` | — | none |
| matrix syndromes `H *ᵥ e`: `syndMap`, `Distillation.syn`, `MidCircuit.syn` = `TransversalSpread.syn` (identical), `FreshAncilla.parity`, `seamSyn`, `Seam.syndrome` | `Stabilizer/Expander/SmallSetFlip/Sector.lean:55`, `Codes/Quantum/Distillation/Correct.lean:83`, `FT/AlgorithmicFT/Adaptive/MidCircuit.lean:232`, `FT/AlgorithmicFT/CNOT/TransversalSpread.lean:137`, `FT/Noise/FreshAncillas/FreshAncilla.lean:256`, `FT/Surface/LatticeSurgery/XXFaults.lean:374`, `Codes/Quantum/Surface/Seam/Schedule.lean:157` | — | all are `mulVec`; the two `syn` copies should merge |
| hand-written bit syndromes: Bacon–Shor `syn`, `rSyn`/`eSyn`, repetition `syn`/`repSyn`/`syndrome`, `Syn`, sweep-rule `syndrome`, `CSSTower.syn`, `AGP.syn` | `FT/Gadget/BaconShorExRec.lean:227`, `FT/Tower/Codes/BaconShor/*`, `FT/Postselection/Repetition/Memory.lean:35`, … | — | the two Steane ones now bridged (§1.1) |
| [branch] `ecSynP`†, `IsSyndromeOp`† | `FT/Threshold/AGP/Hilbert/ECLocal.lean:332`, `ECDecoded.lean:214` | branch | none found |

**Plan.** `Pauli.syndrome` for Pauli operators, `mulVec` of a check matrix for CSS sectors
(`Pauli.syndrome` of `ofX`/`ofZ` checks is `CSSCode.syndrome_checkGenerators`). Rename
`PauliFrame.syn` to an abbreviation of `StabCode.stabSyn` **later** (24 files; §8). Merge the two
identical `AlgorithmicFT` `syn`s (2 files).

### 1.5 Decoders

| definition | file | uses | bridge |
|---|---|---|---|
| **`Decoder P`**, `ErasureDecoder`, `DistProblem.minWeightDecoder` (classical, per sector) | `FT/Counting/Peierls.lean:442,522,448` | — | — |
| **`LinearCode.minWeightDecoder`**, `IsSyndromeDecoder` | `Classical/Decoding.lean:108,50` | 52, 8 | — |
| `IsWordDecoder` | `FT/Gadget/FTMeasurement.lean:91` | 11 | `isWordDecoder_minWeightDecoder` |
| **`IsSympDecoder`**, `minWeightSympDecoder` (stabilizer, symplectic) | `FT/Gadget/FrameGadgets.lean:649,656` | 21, 43 | — |
| `minWeightSynDecoder`, `IsConsistentSyn`, `IsMinWeightSyn` | `StabKovalevPryadko.lean:498,478,483` | 1 | same body as `minWeightSympDecoder`; **no bridge** |
| other minimum-weight decoders | `StabSpacetimeThreshold.lean:410,1470,1565`, `Peierls/StabPeierlsAndDKP.lean:405` | — | **no bridge** |
| **`QCode.IdealDecoder`** (quantum, Def. 10.5) | `FT/Gadget/StabilizerCode/Gadgets.lean:545` | 47 | `StabCode.Frame.toIdealDecoder` |
| `HilbertMB.BlockCode.D` | `FT/ExRec/Hilbert/BlockCode.lean` | 123 | `IsStarDecoderOf` |
| `SyndromeTable`, `Flag.lookup` | `Stabilizer/Hilbert/Recovery/SyndromeTable.lean:27`, `FT/Flag/Correction/Lookup.lean:51` | 8 | on `StabCode` |
| function aliases `StageDecoder`, `Recovery`, Leakage `Decoder`, `PauliRecovery`, `StDecoder`, `AharonovBenOr.Decoder` | `FT/Memory/*`, `FT/Counting/*`, `FT/LocalDecoder/*`, `FT/AharonovBenOr/Codes/StatePreparation.lean:34` | — | aliases of `(syndrome → correction)`; no bridge needed beyond `rfl` |

**Plan.** Keep three canonical notions (they are different objects): `Decoder` on a
`DistProblem` (classical), `IsSympDecoder` on a stabilizer (Pauli frame), `QCode.IdealDecoder`
(quantum map). Bridge `minWeightSynDecoder = minWeightSympDecoder` (after the `syn`/`stabSyn`
symmetry lemma of §6 this is one lemma, about 20 lines, in a new file since
`StabKovalevPryadko.lean` is in the other branch's list).

## 2. Pauli operators and the symplectic form

### 2.1 Canonical

`GenPauli ι φ` (`Pauli/Basic.lean:57`, 702 files) with the abbreviations `Pauli`
(`Pauli/Qubit.lean:48`, 2,457), `QuditPauli`, `FieldPauli`, `EvenFieldPauli`
(`Pauli/Qudit.lean:52,57,63`), `ModularPauli` (`Pauli/ModularQudit.lean:97`, `equivPauli` :256).
Bridges: `toSymp`/`ofSymp`, `equivProd`, `toSympHom`, `commute_iff`, `Pauli.toMatrix`. Weight:
`GenPauli.weight`, `Symp.weight`. `Symp ι K := ι ⊕ ι → K` (`Symplectic/Basic.lean:53`, 1,352) with
`Symp.form`.

### 2.2 Local bit-pair Pauli types (no phase)

| type | file | uses | bridge |
|---|---|---|---|
| `TowerCoherent.Fr X` | `FT/Tower/Coherent/Clifford/LiftPieces.lean:52` | ~24 (overl.) | via `pmat` (`FT/Tower/CSS/Circuits/PhasePoint.lean:189`, 99 files) |
| [branch] `CSSTower.SP Q := (Q→F2)×(Q→F2)`, `spMat`, `ofBitsSP`† | `FT/Threshold/CSSCircuit/SelectRoutedCalc.lean:70` | branch | `toMatrix_eq_smul_spMat`†, `padSP`† |
| `LatticeSurgery.Frame n` | `FT/Counting/LatticeSurgery/SurgeryFrameSoundness.lean:72` | — | `frameOp` |
| `Live.Bell.Mask I` | `FT/Surface/Live/Bell/Circuit.lean:67` | — | `raw` |
| `DataErr ι` | `Stabilizer/CodeFamilies/BaconShorExtraction.lean:75` | 2 | `toD`/`ofD` (only for `Fin 3 × Fin 3`) |
| `Pauli2`, `CheckWeight.Letter` | `FT/ConstantOverhead/Protocol/CSS.lean:664`, `Stabilizer/LDPC/LocalSyndrome.lean:23` | 31, — | `roundErr`; `letter`, `atSite` |
| `Flt Q`, `MeasurementFreeSteane.PauliErr` (+ `supp7`, `suppP`), `sympForm`'s pairs, `SweepRule.Frame`, `PauliChannelMemory`, `Fr D A`, `GFault`, `AGP St`, `MBQC`, `Surface.Syndrome.Frame`, `TwoEPP.Pauli`, `Err3`, `QuaternaryTail.Letter`, `PauliHistory.Bits`, `DKLP Frame` | `FT/MeasurementFree/UnitaryModel.lean:111`, `FT/MeasurementFree/SteaneEC.lean:334`, `FT/AlgorithmicFT/Fold/LogicalAction.lean:63`, `FT/LocalDecoder/*`, `FT/Hamiltonian/UniformDecoder/Span.lean:52`, `FT/Tower/AGP/Circuit.lean:56`, `Stabilizer/Measurement/MBQCCircuit.lean:638`, `FT/Surface/Syndrome/Frame.lean:30`, … | 1–10 each | **no bridge** |
| with phase: `PV Q`, `HV Q`, `SPauli` | `FT/Tower/Clifford/PhaseCircuit.lean:71`, `HadamardCircuit.lean:72`, `FT/Tower/Certificates/Tableau/Signed.lean:110` | 28, 10, 12 | `toP4`, `toP`; `SPauli` wraps `Pauli` |
| packed: `Cert/PackedCircuit` `pauliOf`/`Rep`, `PackedStabilizer.Row`, `Reflect.MP`, `SyndromeColumns.Pair` | `Cert/PackedCircuit.lean:108`, `Codes/Zoo/PackedStabilizer.lean:70`, `FT/Tower/Certificates/Reflect/Tableau.lean:59`, `Cert/SyndromeColumns.lean:23` | — | bridged except `SyndromeColumns` |
| matrix duplicates of `Pauli.toMatrix`: `xzMat` (bridged), `xzOp`, `pauliOp`, two identical `sigma`s, `PauliLift.sigma` | `Clifford/Matrix/Gates.lean:723`, `FT/Hamiltonian/Twirling/RobustSuppression.lean:355`, `Crypto/VerifiableSharingDecoding.lean:267`, `Quantum/Code/Enumerators/WeightEnumerator.lean:128`, `FT/Gadget/PersistentEnvironment.lean:294`, `FT/ExRec/Hilbert/Memory/PauliLift.lean:339` | — | only `xzMat` |

**Plan.** Canonical `Pauli ι` when the phase matters, `Symp ι F2` when it does not. A pair type
`(ι → F2) × (ι → F2)` becomes, where its users are few, `Symp ι F2` (migrate), and otherwise gets
`toSymp := Symp.equivProd.symm` with `Symp.form_equivProd_symm` (bridge). With `Symp.equivProd`
now available each such bridge is 5–20 lines. Priority by use: `CSSTower.SP` (branch, after
merge), `Fr`, `Pauli2`, `DataErr` (generalize `toD` to any `ι`), `PauliErr` and `supp7` (migrate:
2 files), `sympForm` (migrate: 1 file). The identical `sigma`s merge (2 files).

### 2.3 The symplectic form and site words

| definition | file | bridge |
|---|---|---|
| `Pauli.sympWord` | `Quantum/Code/Enumerators/WeightEnumerator.lean:187` (6 files) | **new**: `Pauli.sympWord_eq` (`= Symp.equivPi`) |
| `StabCode.sympEquivPi` | `Stabilizer/Bounds/HashingBound.lean:492` (8) | **new**: `StabCode.sympEquivPi_eq` |
| qudit `sympWord` | `Quantum/Code/Enumerators/QuditEnumerator.lean:169` | `Symp.equivPi` for `K = ZMod d` (lemma to add) |
| private `sympToWord`†, `shadowSympToWord`† | `Stabilizer/Bounds/MacWilliams.lean:188`, `ShadowEnumerator.lean:401` | private: replace by `Symp.equivPi` |
| per-site kernels `commKernel`, `sympPairing`, `shadowSympPairing` | `WeightEnumerator.lean:202`, `MacWilliams.lean:370`, `ShadowEnumerator.lean:469` | all are the summand of `Symp.form_equivPi_symm` |
| `sympForm` on pairs, `sgnI` (Bool) | `FT/AlgorithmicFT/Fold/LogicalAction.lean:63`, `FT/Tower/Clifford/Output/Tower.lean:60` | **no bridge** (`Symp.form_equivProd_symm` gives it) |
| packed forms `formNat`, `sympNat`, `formBit` | `Cert/PackedCircuit.lean:255`, `Codes/Zoo/PackedStabilizer.lean:101`, `Circuit/MaskFlip.lean:155` | bridged |
| packed forms `formB`, `sympT` | `Stabilizer/CodeFamilies/SelfDual24Order23Check.lean:255`, `FT/Tower/Certificates/SigSweep.lean:216` | none |
| `sympX`†, `sympZ`† | `Clifford/QuditGeneration.lean:199,202` | copies of `Symp.eX`, `Symp.eZ` (migrate, 1 file) |

**Plan.** Canonical `Symp.form`, `Symp.equivProd`, `Symp.equivPi` (§6). Turn `Pauli.sympWord` and
`StabCode.sympEquivPi` into abbreviations of `(Symp.equivPi ι F2).toEquiv` (14 files; a body change
only, since both are already `rfl`-equal). Replace the two private copies (2 files).

## 3. Vectors over `F2`

| concept | canonical | duplicates (file) | bridge |
|---|---|---|---|
| the field | `F2 := ZMod 2` (`Binary/F2.lean:50`, 4,078) | — | — |
| `Bool → F2` | `F2.ofBool`, `F2.toBool` | `bit` (`FT/Limits/Overhead/TimeOverhead.lean:119`), private `on` (`Codes/Quantum/Toric/Circuit/DetectorStencil.lean:76`), `bitOf` to `Fin 2` (`Stabilizer/Measurement/MBQCCircuit.lean:94`); [branch] `decide_ofBool_eq_one`† re-proves `F2.toBool_ofBool` | none |
| mask → vector | `F2.ofNatBit`, `vecOfMask`/`maskOfVec` (`Cert/BitPrimitives.lean:25,29`) | `maskVec` (`Classical/Certificate.lean:273`, 13), `vec7`, `vec17`, `decV`, `bf`; [branch] `ofBits` | `vecOfMask_maskOfVec` only |
| list → mask | `Cert/BitCheck.bitsOf` | `packList`, `PackedStabilizer.ofBits`, [branch] `packB`† | none |
| Hamming weight | Mathlib `hammingNorm` (820); `F2.support`, `F2.card_support` | `wt` (`ForMathlib/Combinatorics/BooleanCube/Bonami.lean:61`), `bitWeight` (`Quantum/DecoherenceFree.lean:337`, 6), `wt` (`FT/Postselection/Repetition/Memory.lean:79`), `weight` (`FT/LocalDecoder/SweepRule/Isotropic/NoThreshold.lean:257`), `hwt` (`FT/Tower/Codes/PhaseCode/Gates.lean:961`), `weight` (`FT/Magic/Distillation/TriorthogonalLitinski.lean:49`), `ones` (`Classical/Shannon/PolarBECRate.lean:46`), `hammingWeight` (`FT/Noise/DephasingStorage/GeneralExtra.lean:1657`) | none; `popcountNat_eq_hammingNorm` bridges the packed one |
| parity | `F2.parity` (`Binary/F2.lean:516`) | `par` (`Classical/Vasilev.lean:51`), `parity` (`FT/ExRec/Hilbert/Steane/TInjection.lean:816`), `parity` (`FT/Threshold/Steane/PauliHistory/Readout.lean:23`), Bool `par` (`FactoryY.lean:80`, `DiagonalCircuit/Rounds.lean:49`, `CSSTower.par`) | **new**: `CSSTower.ofBool_par` |
| popcount | `Cert.popcountNat` | `popR` ×3 (`Cert/BitCheck.lean:41`, `Codes/Quantum/Transversal/QuadraticResidue79.lean:306`, `FT/Flag/Schedules/ScheduleCheck.lean:64`) | `popR_eq` each |

BitVec is not used. `Fin n → Bool` is used by certificate and circuit files for `decide`; it is
a carrier, not a concept, and should bridge by `F2.ofBool ∘ ·` (as `CSSTower.toF2` does).

**Plan.** Canonical `F2`, `hammingNorm`, `F2.parity`, `F2.ofBool`, `vecOfMask`. Each local weight
gets `= hammingNorm` (one lemma each, or migration when the file is its only user: `bit`, `ones`,
`hwt`, `hammingWeight`, `wt` are single-file). Merge `maskVec` with `vecOfMask` (13 files; keep
`maskVec` as an abbreviation).

## 4. Circuits, locations, noise, levels

The structures and their current paths are listed in §7 (corrections to the older audit). In short:

- **Circuits.** `FlatCircuit`/`CircuitInstr` (`Circuit/Dem.lean:94,86`, 214) for stabilizer
  circuits; `TimedCircuit` (`Circuit/Timed.lean:132`, 48; `flat` at :151); `CMCircuit` (128) with
  `ChCircuit ⊂ CMCircuit` (`ChCircuit.toCM`, `Memory/ChannelView.lean:62`) and `StripCircuit`;
  the frame chain `CSSTower.Circuit` (113) ⊂ `HTower.Circuit` ⊂ `STower.Circuit` (183), with
  `Circuit.toBit` to `BitCircuit` (`FT/Tower/CSS/Circuits/Steane.lean:749`; *not* an `extends`).
  Same-name different structures: `ACircuit` ×4 (`Generic/Kit/Base.lean:283`,
  `Tower/Clifford/AdaptiveThreshold.lean:86`, `Tower/AGP/Reduction.lean:33`,
  `Universal/Adaptive/Model.lean:81`), `MCircuit` ×2, `OutCirc` ×2 (`Tower/Unencode.lean:204`,
  `Tower/Unencode/Size.lean:156`), `Schedule` ×7, `Sched` ×4.
- **Locations.** No shared location type: 45 local `Loc`/`Location`, `Site` ×4
  (`ExRec/Hilbert/MultiBlock.lean:270`, `Hilbert/LevelReduction.lean:652`, `ExRec/MultiBlock.lean:102`,
  `ExRec/BadRectangles.lean:77`); QICLean's `Layer.Location` is used by 4 files.
  [branch] `RLoc Q` (`FT/Threshold/CSSCircuit/SelectRoutedCalc.lean:181`) is one more.
- **Local stochastic noise.** `IsLocalStochastic` (`FT/Noise/Models/LocalStochastic.lean:118`, 605)
  is the only definition of its kind; variants are pushforwards or weighted forms, most bridged:
  `IsLocalStochasticSet` (both ways), `IsLocalStochasticSymp`, `IsLocalStochasticOpenStab`,
  `MaskBudget`, `MaskLaw`, `KernelLaw`, `PauliLaw` (one way); `IsLocationStochastic`
  (`Decoding/UnionFind/LocationNoise.lean:44`: canonical → it only). **No bridge**:
  `CriticalTilt.Bound`, amplitude `IsLocalBounded` (`Hamiltonian/FaultPaths/SignedNoise.lean:45`)
  and `Amplitudes` (`PeriodAmplitudes.lean:77`, 22) against `IsLocallyBounded`
  (`Noise/Models/Amplitude.lean:44`), ABO `SignedClock.Bounded`, `Weighted`. Built on it:
  `AdvNoise` (267), `CorrelatedNoise`, `IsLocallyCorrelated`, `FaultRecordLaw`.
- **Levels.** `LevelReduction`/`LevelReduces` (130/108) are shared. `SimLevel`
  (`FT/ExRec/SimLevel.lean:127`) is the generic level: `ChLevel`, `CMLevel`, `CMLevelV`, `CohLevel`
  are abbreviations of it, `FragLevel` maps to it. Frame-model levels `Level`, `ILevel`, `ULevel`,
  `JLevel` ×2 each have their own map to `LevelReduction`. `Lvl` and `LvlT`
  (`FT/MeasurementFree/Universal/TwoCode/Tower.lean:47`, `Magic/FragTower.lean:41`) are not levels
  but the circuits of one level; their levels are `CohLevel` (an abbreviation of `SimLevel`) and
  `CohLevelF` (an abbreviation of `FragLevel`, which has `toSimLevel`), so they already reach the
  shared interface. Without a map to `LevelReduction`: `PairTower`,
  `FanInLevels`, `WaitTower`, `LevelLayout`. About 40 recursive `tower : ℕ → …` functions, one per
  circuit type. There is no code-level "concatenated Steane code at level k"; concatenated codes
  are `concatPower` (`Quantum/Code/Concatenation.lean:308`), `concatV`, `concatDist`.
  [branch] adds no new level structure; it goes through `CMCircuit` and `LevelReduction` via
  `RealizedDrop.comapDrop`†.

**Plan.** Keep the canonical interface (`LevelReduction`, `IsLocalStochastic`, `AdvNoise`,
`SimLevel`). Bridges to add, each small: `IsLocalBounded → IsLocallyBounded` with the constant
(about 30 lines); `IsLocationStochastic → IsLocalStochastic` (the reverse direction, about 40
lines) — both done (§6.1); `Lvl`/`LvlT` need nothing (see above). Same-name structures (`ACircuit` ×4, `OutCirc` ×2) need
renames, which this pass does not do (§8). A shared location type is not proposed: the location
types carry different data, and `LevelReduction` is already generic in the location type.

## 5. Canonical choices

| concept | canonical | variants: abbreviation / equivalence / delete |
|---|---|---|
| Steane code | `Steane713.css`, `.code` (conv. A); binary-label `Steane713.labelCSS` | equivalence by `Fin.revPerm` (done); local copies bridged (done) |
| Hamming `[7,4,3]` | `Hamming743` (conv. A); `Hamming743.labelMatrix` / `labelCode` (conv. B) | as above; `binaryHammingCode` for general `r` (bridged by `reindex_css_three`) |
| Pauli operators | `Pauli ι` / `GenPauli`; `Symp ι F2` without phase | pair types: equivalence through `Symp.equivProd` (most), migrate (`PauliErr`, `sympForm`, `Flt`) |
| symplectic form | `Symp.form` | `sympWord`, `sympEquivPi`: abbreviation of `Symp.equivPi` (bridged now); private copies: delete |
| `F2` vectors | `ι → F2`; `hammingNorm`, `F2.parity`, `F2.ofBool`, `vecOfMask` | `Bool` words: equivalence by `F2.ofBool ∘ ·`; local weights and parities: delete after migration |
| stabilizer code | `StabCode` | `stabOfIsotropic`: delete; `FieldStabCode`, `EvenFieldStabCode`: equivalence |
| CSS code | `CSSCode`; one sector `DistProblem` | `HX`/`HZ` structures: `toCSSCode` (equivalence onto the code part) |
| syndrome | `Pauli.syndrome`; `mulVec` for sectors | `pauliSyn`†: deleted (done); `PauliFrame.syn`, `stabSyn`, `ClusterChannels.syn`: bridged (done), abbreviations later |
| decoder | `Decoder P`, `IsSympDecoder`, `QCode.IdealDecoder` | `minWeightSynDecoder`: equivalence; function aliases: leave |
| circuits | `FlatCircuit`, `TimedCircuit`, `CMCircuit`, frame chain | leave; rename same-name structures (§8) |
| local stochastic noise | `IsLocalStochastic`, `AdvNoise` | add the missing one-way bridges (§4) |
| levels | `LevelReduction`, `SimLevel` | `CohLevel`, `ChLevel`, `CMLevel(V)`: abbreviations (already); `FragLevel`: `toSimLevel` (already); `PairTower`, `FanInLevels`, `WaitTower`, `LevelLayout`: map to `SimLevel` |

## 6. Done in this pass

All new and changed modules, and the 11 modules that import the changed files directly, build
with `lake build` (warnings are errors) on top of `main` a0dbc0d3. They use no `sorry`, axiom, `native_decide` or `bv_decide`; the large
case checks are `decide +kernel`.

| module | contents |
|---|---|
| `Codes/Quantum/Small/SteaneLabels.lean` (new) | `Hamming743.labelMatrix`, `labelMatrix_apply` (bit `k` of `i + 1`), `labelMatrix_eq_submatrix` (**= `checkMatrix.submatrix Fin.rev Fin.rev`**), `labelMatrix_mulVec`, `labelCode`, `mem_labelCode`, `labelCode_eq_comap`, `mem_labelCode_dual`, `labelCode_dual`; `Steane713.labelCSS := css.reindex Fin.revPerm`, `labelCSS_C_X`, `labelCSS_C_Z`, `labelCSS_eq_ofCheck`, `labelCSS_toStabCode`, `numLogical_labelCSS` (= 1), `distance_labelCSS` (= 3), `isSelfDual_labelCSS`, `isDoublyEven_labelCSS` |
| `FT/Tower/CSS/Circuits/SteaneLabels.lean` (new) | `CSSTower.toF2`, `ofBool_col`, `toF2_syn`, `toF2_syn_rev`, `syn_eq_zero_iff`, `syn_eq_zero_iff_rev`, `ofBool_par`, `exact_false_iff`, `exact_false_iff_rev`, `toF2_corr` (= `Hamming743.decoder` along the reversal), `ofBool_dec` |
| `FT/Gadget/SteaneLabelBridges.lean` (new) | `Steane713.labelBit_eq`, `labelBit_eq_checkMatrix`, `CoherentCorrection.hammingChecks_eq`, `AGP.ofNatBit_syn` |
| `Symplectic/Pairs.lean` (new) | `Symp.equivProd : Symp ι K ≃ₗ[K] (ι → K) × (ι → K)`, `Symp.equivPi : Symp ι K ≃ₗ[K] (ι → K × K)`, simp lemmas, `form_equivProd_symm`, `form_equivPi_symm` |
| `Stabilizer/SyndromeBridges.lean` (new) | `ClusterChannels.syn_toSymp`, `PauliFrame.syn_eq_stabSyn`, `PauliFrame.syn_toSymp`, `Pauli.sympWord_eq`, `StabCode.sympEquivPi_eq` |
| migration | `HierarchyTeleportation.pauliSyn`† deleted; its three users (`HierarchyTeleportation`, `CliffordMeasurement/CatMeasurement`, `CliffordMeasurement/NonTransversalGadgets`) now use `Pauli.syndrome` (definitionally the same; the statements of `toMatrix_mulVec_mem_eigSpace` and its corollaries now name `Pauli.syndrome`). `HierarchyTeleportation` imports `Stabilizer.Syndrome`. |

### 6.1 Second pass (2 January 2027)

| module | contents |
|---|---|
| `FT/Noise/Models/LocalBridges.lean` (new) | `SignedNoise.isLocalBounded_one_iff` (`IsLocalBounded W 1 p ↔ IsLocallyBounded W (fun _ => p)`), `SignedNoise.isLocalBounded_iff_smul` (prefactor `C > 0`), `IsLocallyBounded.isLocalBounded`; `IsLocationStochastic.isLocalStochastic_locSet` (the reverse of `IsLocalStochastic.isLocationStochastic`) |
| `FT/Gadget/CSSCodeBridges.lean` (new) | `CodeGrowth.Code.toCSSCode` with `xL_mem_C_Z_dual`, `zL_mem_C_X_dual`, `ofCheck_toCSSCode`; `AFT.CNOTCircuit.toCSSCode` and `AFT.FoldCode.toCSSCode` (`X` checks `H ∘ σ`), each with the orthogonality as a hypothesis since the structures do not carry it |
| `Stabilizer/Qudit/FieldBridges.lean` (new) | `GenPauli.congrPhase` (Pauli groups of equal phase maps); `FieldStabCode.equivQuditZMod : FieldStabCode p (ZMod p) ι ≃ QuditStabCode p ι`; `EvenFieldStabCode.equivStabCode : EvenFieldStabCode (ZMod 2) ι ≃ StabCode ι`, through `trivial_scalar_iff_neg_one_notMem` |
| migration | `Vasilev.par` deleted, its file uses `F2.parity` (`par_add`, `par_zero` removed; `par_add_par` restated); `GeneralExtra.hammingWeight` deleted, its file uses `hammingNorm`. Direct importers (`PerfectWeights`, `CliffordFrame`, `SpinCode`) build. |
| bridge lemmas next to the definitions | `DecoherenceFree.bitWeight_eq_hammingNorm`, `wt_eq_hammingNorm` (`FT/Postselection/Repetition/Memory.lean`), `weight_eq_hammingNorm` (`SweepRule/Isotropic/NoThreshold.lean`), `hwt_eq_hammingNorm` (`PhaseCode/Gates.lean`, through `F2.ofBool`), `LitinskiTriorthogonal.weight_eq_hammingNorm` |

### 6.2 Third pass: local encodings (2 January 2027)

| module | contents |
|---|---|
| `FT/Gadget/PauliPairBridges.lean` (new) | Most local phase-free Pauli types (`Fr`, `Flt`, `PauliErr`, `DataErr`, `Label`, [branch] `SP`) are abbreviations of `(Q → F2) × (Q → F2)`, the codomain of `Symp.equivProd`; their operations are bridged: `CSSTower.pmat_eq_toMatrix_equivProd`, `pmat_fst_snd` (the matrices of `Fr`, `Flt`, `spMat`), `MeasurementFreeThreshold.toSymp_eq_equivProd_symm`, `card_suppP` (`Symp.weight`; the support is the existing `MeasurementFreeThreshold.suppP_eq_support`), `BaconShorExRec.toD_eq`, `ofD_eq` (`Symp.equivProd` and its inverse) |
| `Stabilizer/SyndromeBridges.lean` (extended) | `CheckWeight.syndrome_toSymp`, `PackedStab.syndrome_eq` (`Pauli.syndrome`), `LatticeSurgery.Seam.syndrome_eq_mulVec` |
| `FT/CircuitMemory/TimeVarying/MemoryCSS.lean` (new) | `CSSExtraction.Sched.checkX`, `checkZ`, `toCSSCode`; `TVExtraction.IsMemory.toCSSCode`, `IsMemory.zL_mem_C_X_dual` |

Already `mulVec` by definition, nothing to add: `FreshAncilla.parity`, `SmallSetFlip.syndMap`,
`Distillation.syn`, `seamSyn`. Not bridged in this pass: `sgnI` (a `Bool` dot product; needs a
`Bool → F2` sum lemma), the single-site letters (`Pauli2`, `Err3`, `QuaternaryTail.Letter`, DKLP
`Frame`), the structures with extra fields (`Fr D A`, `GFault`, `AGP St`, `MBQC`), the
hand-written repetition and Bacon–Shor syndromes (no canonical check matrix of those codes in the
library), and the two identical `AlgorithmicFT` `syn`s and `sympForm`, `TwoEPP.Pauli`,
`TopCode.IsCSS` (files in the other branch's list). No other structure with two check matrices and
their commutation was found (search for fields of the form `HX * HZᵀ = 0` or `hX a ⬝ᵥ hZ b = 0`).

### 6.3 Fourth pass, by subagents (2 January 2027)

| module | contents |
|---|---|
| `FT/Noise/Models/MoreLocalBridges.lean` (new) | `IsLocalStochastic.criticalBound`, `isLocalStochastic_iff_criticalBound`, `Critical.Bound.isLocalStochastic_fiberWeight`; `IsLocalStochastic.maskBudget`, `isLocalStochastic_iff_maskBudget_one`; `BathFamilies.stack`, `bounded_iff_norm_stack_le` (L2 operator norm), `PeriodAmplitudes.bounded_iff_isLocallyBounded`, `Amplitudes.isLocallyBounded` |
| `Binary/BoolBridges.lean` (new) | `F2.ofBool_add`, `ofBool_mul`, `ofBool_sum`, `ofBool_dotProduct`, `hammingNorm_ofBool`; `STower.ofBool_sgnI` (`sgnI` as `Symp.form`); `PolarBEC.ones_eq_hammingNorm`; `NoisyReads.bit_eq_ofBool`, `ofBool_parity`; `Bonami.wt_eq_hammingNorm` |
| `Stabilizer/DecoderBridges.lean` (new) | `StabCode.minWeightSynDecoder_eq` (= `PauliFrame.minWeightSympDecoder`), `isConsistentSyn_iff_syn`, `PauliFrame.isSympDecoder_iff`, `isMinWeightSyn_iff_forall_isSympDecoder`; `hat_stabOfIsotropic_eq_hat_ofHat`, `exists_stabOfIsotropic_eq_conj_ofHat` (equal up to conjugation by a Pauli; the signs of `stabOfIsotropic` come from `Classical.choose`) |
| `Symplectic/SiteWordBridges.lean` (new) | `QuditPauli.sympWord_eq_equivPi`, `Symp.form_equivPi_symm_single(_of_charTwo)`, `Symp.form_eq_sum_equivPi_of_charTwo`, `Pauli.f2Sign_form_eq_prod` (the per-site kernels `commKernel`, `sympPairing`, `shadowSympPairing` are private; these lemmas state their formula) |
| migration | private `sympToWord`† (`Stabilizer/Bounds/MacWilliams.lean`) and `shadowSympToWord`† (`ShadowEnumerator.lean`) deleted for `Symp.equivPi`; `sympX`†, `sympZ`† (`Clifford/QuditGeneration.lean`) deleted for `Symp.eX`, `Symp.eZ`. Direct importers rebuilt. |
| `Codes/Quantum/HammingLabelBridges.lean` (new) | `Hamming15.labelEquiv : Fin 15 ≃ {v : Fin 4 → F2 // v ≠ 0}`; `of_vecOf`, `of_ofBool_rmH`, `of_ofBool_gen` (each = `binaryHammingMatrix (Fin 4)` along `labelEquiv`), `vecOf_eq_labelEquiv`, `labelEquiv_eq_qb`, `distill_syn`; `Hamming743.of_ofBool_gen` (`FactoryY.gen` at `3 × 7` = `labelMatrix`) |
| `FT/AharonovBenOr/CSSMachine/CodeCSS.lean` (new) | `DoublyEvenCode.check_le_punctured`, `isWeaklySelfDual_check`, `toCSSCode` (`C_X = C_Z = check`) |

**Integration cost.** Editing an existing file rebuilds all its transitive dependents: the
one-line change in `HierarchyTeleportation` rebuilt 2,992 modules, and the `MacWilliams` /
`ShadowEnumerator` migration pulls in `RainsSmall` (about 1,000 s). From now on an existing file
with more than about 50 transitive dependents, or with a heavy certificate module among them
(`RainsSmall`, `ECCheck`, `SigCheck`, `CoherentPhys`, `D5/*`, `QuadraticResidue*`, `BH49`,
`TwoFlagsDistance`), is not edited: its bridge goes in a new module and the migration waits for
the import-graph work.

### 6.4 Fifth pass, after PR #322 (2 January 2027)

Base: `main` at 21640480b (PR #322) merged in; `tools/gen_root.sh` imports every bridge module from
its layer umbrella. `FieldStabCode.equivQudit` of §6.1 is now `FieldStabCode.equivQuditZMod` (it
clashed with `GaloisReduction`'s `equivQudit`).

| change | contents |
|---|---|
| `FT/AlgorithmicFT/SyndromeBridges.lean` (new) | `AFT.SectorCircuit.syn_row`, `AFT.MidSchedule.syn_row` (row `b` of `x * checkᵀ` is `check *ᵥ x b`), `AFT.MidSchedule.syn_eq_sectorCircuit_syn` |
| renames (namespaces kept, docstrings say "Formerly") | `AGP.ACircuit` → `AGP.ClassicalControlCircuit`; `MFTower.MCircuit` → `MFTower.MeasFreeCircuit`; `LakeInf.Schedule` → `LakeInf.PhaseSchedule`; `Reliability.Schedule` → `Reliability.LayeredSchedule`; `KnillConcat.Nested.Sched` → `KnillConcat.Nested.EncoderSchedule`; `LateMagic.Sched` → `LateMagic.FeedForwardSchedule` (23 files, all with < 50 transitive dependents) |

Found not to be duplicates: the two `CPReal` (coherent noise with a bath state against an
environment density matrix with Kraus families), `MInj.JGood` (extends `LateMagic.JGood`; the
projection `toLate` is the bridge) and `BS5Inj.JGood` (a predicate on another level type).

Left by the cost rule (transitive dependents in brackets): `PauliFrame.syn` as an abbreviation of
`StabCode.stabSyn` (2,807, heavy), `Pauli.sympWord` and `StabCode.sympEquivPi` as abbreviations of
`Symp.equivPi` (505, 659), `maskVec` → `vecOfMask` (3,808, heavy), the `CSSTower` Steane
definitions through `labelMatrix` (1,883), the three remaining `ACircuit`s (`Generic/Kit/Base` 267,
`Universal/Adaptive/Model` 115, `Tower/Clifford/AdaptiveThreshold` 1,587) and the large
`Schedule`/`Sched`/`OutCirc` copies. Their bridges of §6–§6.3 stand. One docstring in
`FT/Hamiltonian/MagicTower/Listing.lean` (185 dependents) still says `LateMagic.Sched.listing`†; it
is to be fixed with the next change to that file.

No statement of a main theorem changed. No file of the other branch's list was edited.

**Left for the merge.** `FTQCLean.lean` is in the other branch's file list, so the new modules
are **not imported there on this branch**; add (§6.1 and §6.2 added the last five)

```
import FTQCLean.Codes.Quantum.Small.SteaneLabels
import FTQCLean.FT.Gadget.SteaneLabelBridges
import FTQCLean.FT.Tower.CSS.Circuits.SteaneLabels
import FTQCLean.Stabilizer.SyndromeBridges
import FTQCLean.Symplectic.Pairs
import FTQCLean.FT.Noise.Models.LocalBridges
import FTQCLean.FT.Gadget.CSSCodeBridges
import FTQCLean.Stabilizer.Qudit.FieldBridges
import FTQCLean.FT.Gadget.PauliPairBridges
import FTQCLean.FT.CircuitMemory.TimeVarying.MemoryCSS
import FTQCLean.FT.Noise.Models.MoreLocalBridges
import FTQCLean.Binary.BoolBridges
import FTQCLean.Stabilizer.DecoderBridges
import FTQCLean.Symplectic.SiteWordBridges
import FTQCLean.Codes.Quantum.HammingLabelBridges
import FTQCLean.FT.AharonovBenOr.CSSMachine.CodeCSS
```

and run `tools/check_modules.py` when that branch has landed. If the user's draft PR #322 lands
first, `FTQCLean.lean` becomes 15 per-layer umbrellas, and these lines go instead into the
umbrellas of their layers (`Codes`, `FT`, `Stabilizer`, `Symplectic` or its layer), through
`tools/gen_root.sh`.

**Overlap with PR #322** (the user's draft "architecture-cleanup", read 2 January 2027). None of
the files changed here is among its 168 files. Its choices are taken as given: `KFam` is
`KrausFamily X X`. It plans further duplicate-path removals in `ext0`, `HilbertCPTower`†,
`FT/Tower` (decoupling from `AGP/Circuit`) and `FT/Erasure`. The proposals of this audit that
touch those areas (the `CSSTower` row of §8, the frame-chain and tower items of §4) are
proposals only, for the user to decide. The new file `FT/Tower/CSS/Circuits/SteaneLabels.lean`
only imports `FT/Tower/CSS/Circuits/Steane.lean`; it can move with that file.

## 7. Corrections to `docs/audits/shared_core_audit.md`

- Now on main (the old audit calls them branch-only): `FT/Generic/Kit/*`, `FT/AharonovBenOr/*`,
  `FT/Surface/Register/*`, `Circuit/Timed.lean`.
- Moved: `FT/MFUniversal` → `FT/MeasurementFree/Universal`; `FT/MFGeneral` →
  `FT/MeasurementFree/General`; `FT/LineCP5` → `FT/NearestNeighbor/Line`; `OpRates` →
  `FT/Surface/FowlerCircuit/Repeated/Rates.lean:42`; `HamModel` →
  `FT/Hamiltonian/Model/NoiseModel.lean:290`.
- Not in the tree: `ParallelSched`†, `LayeredCircuit`†, `HamModelReg`†, `FFHamModel(Reg)`, `SpanHam`†,
  `TLev`†, `LSpec`†, `DecSim`, `ConcatProtocol`.
- Current lines: `CSSTower.Circuit` `FT/Tower/CSS/Circuits/PauliCircuit.lean:481`; `HTower.Circuit`
  `FT/Tower/Clifford/HadamardCircuit.lean:300`; `BitTower.BitCircuit`
  `FT/Tower/BitCircuit/Circuit.lean:276`; `FCircuit`, `ILevel` `FT/Tower/Magic/Tower.lean:83,114`;
  `JLevel` `FT/Tower/Magic/InjectLevel.lean:275` (`JGood` has 3 copies: `InjectLevel.lean:373`,
  `InjectTower.lean:82`, `BaconShor5InjectTower.lean:407`); `IsLocalStochastic`
  `LocalStochastic.lean:118`; `AdvNoise` `NoisyCircuit.lean:94`; `LevelReduction`/`LevelReduces`
  `LevelReduction.lean:94/85`; `Kit` `FT/Generic/Kit/Base.lean:338`; `MFKit`
  `FT/MeasurementFree/General/Kit/Tower.lean:157`; `QSpec` `FT/ExRec/Hilbert/Memory/Compile.lean:455`;
  `HilbertLevel` `FT/ExRec/Hilbert/CPTower.lean:187`; ABO `Net`/`Hardware`/`Book`
  `FT/AharonovBenOr/Network/Circuit/Substitution.lean:639/648/823`.
- Wrong claims: the frame chain is not an `extends` chain from `BitCircuit` (`CSSTower.Circuit`
  maps to it by `Circuit.toBit`); ABO **does** deliver the shared `LevelReduction`
  (`FT/AharonovBenOr/Computation/Book/SharedLevels.lean:138`,
  `Gadget/Syndrome/SpreadLevelReduction.lean:931`); `CPReal` exists twice
  (`FT/MeasurementFree/ClassicalCPTower.lean:95`, `FT/Hamiltonian/Coherent/AdversarialCP.lean:186`);
  `HamModel` exists twice (`Hamiltonian/Model/NoiseModel.lean:290`,
  `Generic/NoiseThresholds/HamiltonianModel.lean:317`).

## 8. Renames and larger moves deferred

Not done in this pass because many modules use the names or because the files are in the other
branch's list. Each needs one coordinated change.

| change | modules affected | note |
|---|---|---|
| `PauliFrame.syn` → abbreviation of `StabCode.stabSyn` (argument order!) | 24 | after the other branch lands; `syn_eq_stabSyn` is the transition lemma |
| `Pauli.sympWord`, `StabCode.sympEquivPi` → abbreviations of `Symp.equivPi` | 14 | body-only; statements unchanged |
| `ACircuit` ×4, `OutCirc` ×2, `Schedule` ×7, `Sched` ×4, `MCircuit` ×2, `JGood` ×3, `CPReal` ×2, `HamModel` ×2: disambiguate | 127 (`ACircuit`), 79 (`OutCirc`), … | names collide across namespaces; rename the less used ones |
| `CSSTower.syn`/`corr`/`par` → definitions through `Hamming743.labelMatrix` and `F2` | 399 (namespace) | keep `Bool` words; the bridges of §6 suffice for now. `FT/Tower` is in the planned scope of PR #322: the user decides |
| `maskVec` → abbreviation of `vecOfMask` | 13 | |
| `KFam` → `KrausFamily X X` (old audit §1.4) | 360 on the branch | done in the user's draft PR #322 (`abbrev KFam X := KrausFamily X X`, `KrausFamily.IsProj`); taken as given here |
| [branch] `CSSTower.SP` → `Symp` via `Symp.equivProd` | branch | after merge |

## 9. Not done

- Not bridged: `FieldStabCode` over proper extension fields; `SingleShotEngine.Spec` (no `HX`/`HZ`
  pair), `CodeDeformation.Stage` (no commutation data), `DoublyEvenCode` (needs the proof that its
  punctured dual is weakly self-dual), `SlotCode` and the RG codes (single classical codes or one
  sector); the amplitude bound `Amplitudes` and ABO's signed gauges; the 15-qubit Hamming copies.
- Local weights and parities left: `TInjection.parity` (other branch's file), `PauliHistory.parity`
  (stated as `1 ⬝ᵥ x`, its proofs use that form), `PolarBEC.ones`, `TimeOverhead.bit` and
  `Bonami.wt` (their files do not import `Binary.F2`; adding the import was left to the import-graph
  work).
- The usage counts are file counts from grep, not import-graph counts.
- The redundancy script `../QICLean/scripts/redundant.lean` was not run (about 14 GB of memory).
- The inventory of §1.4–§4 was compiled with search agents and spot-checked, not read
  definition by definition; entries without a line number should be checked before acting on them.
