# Coverage of Dennis, Kitaev, Landahl and Preskill, "Topological quantum memory"

**Status.** Working ledger for the formalization of E. Dennis, A. Kitaev, A. Landahl and
J. Preskill, *Topological quantum memory*, J. Math. Phys. 43 (2002) 4452,
arXiv:quant-ph/0110143. Source version audited: the arXiv TeX source of v1 (24 October 2001),
mirrored locally in `References/arXiv/quant-ph-0110143/toric.tex` (git-ignored). Companion
source: Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Chapter 17, `References/Gottesman/QECCbook-2026.pdf`, which states (§17.3.5) that "a complete
threshold proof will be added later" and so defers to DKLP for the argument.

Updated 2026-12-09 (units 11, 12, 14: `SurfaceGadgetPaths`, `ToricCircuitHookThreshold`,
`DKLPGadgetsAncilla`; later the same day units 8, 10, 12: `WindowedRecovery`,
`SpacetimeGaugeModel`, `DKLPCodeMoves`; later still unit 14: `SeamReadoutGraph`,
`RoughMergeGadget`; then units 11 and 12: `ToricCircuitPathThreshold`, `DKLPToffoliAncilla`;
last, unit 8 by the cluster route: `LabelComponents`, `FractionalPeierls`, `WindowedClusters`,
`ToricWindowedClusters`; then unit 8 schedule: `ToricSlabSchedule`; unit 11 weights:
`ToricCircuitWeightedThreshold`; unit 14 seams: `SeamSplitGadget`, `SmoothSeamGadget`; unit 11
typed degrees: `ToricTypedDegree`; then units 11 and 14: the stencil marking shared by
`ToricDetectorDegree` and `ToricTypedDegree`, `SurgeryFrameSoundness`, `SurgeryCNOTGadget`; finally
unit 14: `MergedPatchMemory`, `MergeZZRelation`, `SurgeryFrameGadgets`; then units 12 and 14:
`PlanarGrowthMoves`, `PlanarGrowthGadget`, `SurgeryFrameStandard`).
Audit revision: `caf6e73` (HEAD at the time of writing, 2026-12-08). Other work was being
merged during the audit (it started at `187416e`), so later revisions may have moved
declarations; names below were read at the revision stated.

Status values: **done** (Lean declaration and file named, statement read), **restricted**
(a narrower or differently phrased Lean statement exists; the restriction is named),
**open**, **excluded** (reason given).

Status count (recounted from the section tables on 2026-12-09, after `PlanarGrowthMoves`,
`PlanarGrowthGadget` and `SurgeryFrameStandard`): 58 items, of which 36 **done** (some with a
local fix), 12 **restricted**, 1 **open**, 9 **excluded**. The §8.3 row stays **restricted**: the
moves and the growth step are proved, with the restrictions named in that row. Audit of the other
restricted and open rows on the same date: none could be upgraded; each row states what is missing
(§3.2 general `e`; §4.6 the converse; §5.1 a running-time bound; §5.3 the connective-constant
count, and for the planar code the decoder stated on the checks rather than on the graph; §6.1
open chains ending on the final slice; §6.2 the general windowed decoder beyond the toric slab
schedule; §6.3 block size, the split injections, the rotation, magic-state slots, the merge-and-split
decoder as a seam readout model; §7 the hook-position count and DKLP's printed region; §8.1 the
measurement protocol; §17.3.5 the windowed memory inside the whole-computation theorem).

## Section-by-section status

### §2 Requirements for fault tolerance

| Item | Status | Library / reason |
|---|---|---|
| Constant error rate, weak correlations, parallelism, fresh ancillas, fast classical processing | **excluded** | Hardware desiderata, not mathematical statements. The noise assumptions are formalized as local stochastic noise, `IsLocalStochastic` (Gottesman Def. 14.1), used throughout `FT/Counting/`. |

### §3 Toric and planar codes

| Item | Status | Library / reason |
|---|---|---|
| §3.1 Toric code: `2L²` qubits, `k = 2`, `d = L` | **done** | `ToricLattice` (parameters `k = 2`, `d = L`); `Stabilizer/Homological.lean`: `toric2D`. |
| §3.1 `L² − 1` independent checks of each type | **done** | `ToricHamiltonian` (rank of the checks `L² − 1`). |
| §3.1 Logical operators are nontrivial cycles / dual cycles; stabilizers are boundaries; recovery succeeds iff hypothesis homologous to error | **done** | `ToricDecoding.lean`, `Codes/Quantum/ToricTimeBoundary.lean`: `recovery_iff`. |
| §3.1 Ground space of the Hamiltonian equals the code space | **done** | `ToricHamiltonian`, `ToricDefects.hamiltonian_mulVec`. |
| §3.2 Planar code: `L² + (L−1)²` links, `k = 1`, `d = L` | **done** | `Planar.distance_planarCode` (`[[2LxLy + Lx − Ly, 1, min Lx (Ly+1)]]`, take `Lx = L`, `Ly = L − 1`); `rank_hgpHX_planarCode`. |
| §3.2 Asymmetric planar codes (different X and Z distances) | **done** | `PlanarBoundaries`: `numLogical_patch`, `xDistance_book_patch`, `zDistance_book_patch`. |
| §3.2 Genus `g` surface encodes `2g` qubits | **done** | `ClosedSurfaceCodes`: `numLogical_eq_two_mul_genus`, `distance_eq_min_systole`. |
| §3.2 `h` smooth holes in a smooth outer boundary give `h` qubits | **done** | `BoundedSurfaceCodes`: `Cellulation.numLogical_add` (`k = 2g + (r − 1) + (s − 1)`); `SurfaceHoles`. |
| §3.2 One boundary with `e` alternating rough and smooth segments gives `e − 1` qubits | **restricted** | Only `e = 2` (rectangles, through `PlanarBoundaries`); general `e` is open (small, see unit list remark). |
| §3.2 Higher-dimensional generalizations | **done** | `Stabilizer/Homological.lean`: `toric3D`, `toric4D`, `numLogical_toric4D_css = 6`, `card_qubits_toric4D = 6L⁴`. |
| §3.3 Minimum weight corrects every error of weight `< d/2` | **done** | `ToricDecoding.lean` (weight `< L/2`). |
| §3.3 Ghost defects at the boundary of the planar code | **done** | Boundary handling in `FT/FowlerThreshold.lean` (`surfaceMatchingGraph`) and `AFT.surfaceCode`. |
| §3.4 Physical memory: Aharonov–Bohm phase, gap, degeneracy `q^{2g}`, tunnelling amplitude | **excluded** | Physics of a Hamiltonian realization; no mathematical theorem is stated. The exact ground-space statement is covered above. |

### §4 Error model and statistical physics

| Item | Status | Library / reason |
|---|---|---|
| §4.1 Independent X and Z flips with rates `p`; measurement errors with rate `q` | **done** | `Codes/Quantum/ToricSpacetime.lean` (`Toric.Spacetime.History`, rates `p` and `q`); `FT/Counting/ToricPauliFailure.lean` (correlated `Y`, `Weights.BoundsRate`). |
| §4.2 Spacetime lattice, syndrome chain `S`, error chain `E` with `∂S = ∂E` | **done** | `Codes/Quantum/ToricTimeBoundary.lean`: `detector_eq_chainBoundary`, `sum_chainBoundary`, `boundary_residual`. |
| §4.2 eq. prob_homol: optimal (maximum likelihood homology class) decoding | **done** | `Stabilizer/MLDecoding.lean` (coset decoding is optimal). |
| §4.2 eq. ec_cond: threshold criterion (failure probability tends to zero) | **done** | Cluster form: `FT/Counting/ToricSpacetimePeierls.lean`: `prob_logicalFailure_le_clusterTail`; `FT/Counting/ToricPauliFailure.lean`: `prob_jointFailure_tendsto_zero`. Polygon form with DKLP's crude count: `FT/Counting/ToricSpacetimePathThreshold.lean` (unit 3). |
| §4.3–4.4 2D: posterior of a chain equals a random-bond Ising model on the Nishimori line, `e^{−2J} = p/(1−p)` | **done** | `ToricHamiltonian.cosetProb_eq_rbimPartition`. |
| §4.4 3D: posterior equals the random-plaquette `ℤ₂` gauge model | **done** | `FT/Counting/SpacetimeGaugeModel.lean`: generic `SpacetimeGauge.sum_chainProb_eq_gaugePartition` (for any plaquette incidence and independent rates `0 < r_ℓ < 1`, `Σ_σ Prob(e + ∂σ) = ∏_ℓ √(r_ℓ(1−r_ℓ)) · Z_gauge(e)` on the Nishimori line `e^{−2β_ℓ} = r_ℓ/(1−r_ℓ)`), `neg_one_pow_plaqBoundary` (the term of a link is `J_ℓ ∏_{P∋ℓ} U_P`), `cosetProb_eq_gaugePartition` (class probability = that sum divided by the number of boundaryless plaquette configurations). Instance: `Toric.TimeBoundary.plaq` (faces in one round; an edge between two rounds with its two readout flips), `sum_plaq_edgeMark` (every plaquette is closed in the decoding graph), `sum_chainProb_eq_gaugePartition_toric`. |
| §4.5 Order parameters (disorder parameter, domain-wall free energy, Wilson loop) | **excluded** | Definitions of phases in the thermodynamic limit; no finite statement. |
| §4.6 Numerical values `p_c = 0.1094 ± 0.0002`, Kawashima–Aoki `0.105` | **excluded** | Numerical estimates. |
| §4.6 Hashing bound: `R = 1 − 2H₂(p)` vanishes at `p = 0.1100`, so `p_c ≤ 0.11` | **restricted** | `Stabilizer/HashingBound.lean`: random stabilizer codes achieve `1 − H(q)`. This is the achievability direction for general stabilizer codes, not an upper bound on the toric threshold; the upper bound is **excluded** (it rests on the converse of a capacity statement that DKLP only quote). |
| §4.7 Nishimori's vertical phase boundary; free energy versus energy | **excluded** | Conjectural physics. |

### §5 Threshold of the minimum-weight decoder

| Item | Status | Library / reason |
|---|---|---|
| §5.1 Most probable chain minimizes `H log((1−p)/p) + V log((1−q)/q)` | **done** | `ToricDefects.faultProb_eq`, `faultProb_le_iff` (weights are log-odds); `Toric.Spacetime.decode` with integer costs `h`, `v`. |
| §5.1 Computable in polynomial time by Edmonds' algorithm | **restricted** | Correctness is done: `ToricMatchingReduction.decode_via_maxWeight`, `isMinimumPairing_of_isMaxWeight`; `Binary/BlossomTermination.lean`, `Blossom.algorithm_correct` (termination, a reachable terminal state, maximum weight with a feasible dual, complementary slackness, odd laminar blossoms); `BlossomDuality.exists_optimal_dual`. No polynomial bound on the running time. |
| §5.2 Key inequality: on a cycle `C ⊆ E + E_min`, at least half the weight lies in `E` | **done** | `FT/Counting/ToricSpacetimeWitness.lean`: `decode_half_weight` (`2·setCost(S ∩ fit) ≤ setCost S ≤ 2·setCost(S ∩ faults)` for every closed `S` inside the discrepancy). |
| §5.2 A failing discrepancy contains a closed set of spatial weight `≥ L` | **done** | `spatial_length_of_winding`, `exists_witness_of_failure`. |
| §5.2 `Prob(H,V) ≤ 2^{H+V}(p̃^H q̃^V)^{1/2}`, `p̃ = p(1−p)` | **done** | `prob_half_weight_le`, `half_weight_moment_bound`, `half_weight_product_bound`, `momentFactor_of_odds` (gives `2√(p(1−p))`), `half_weight_odds_bound`. |
| §5.2 Restriction of the witness to a single self-avoiding polygon | **done** (local fix) | `FT/Counting/ToricSpacetimePolygon.lean`: `exists_polygon_of_decode`, `exists_polygon_of_logicalFailure` (a simple cycle `C ⊆ E + E_min`, closed, nonzero winding, `L ≤` spatial links, half-faulty); generic `Binary/LabelledCycleWalks.lean`: `LabelledCycles.exists_isSimpleCycle_of_additive`. Simple cycles may be two parallel links at `L = 2`. Half-weight only for cycles: `docs/paper-gaps/dklp_polygon_witness.tex`. |
| §5.3 `n(ℓ) ≤ 2d(2d−1)^{ℓ−1}` for walks from a site | **done** | `Binary/LabelledCycleWalks.lean`: `LabelledCycles.card_walks_none` (`deg(u)·D^n` non-backtracking label walks of length `n+1`, multigraphs allowed), `exists_walk_of_isSimpleCycle`, `sum_degreeIn` (handshake); `FT/Counting/ToricSpacetimePolygon.lean`: `degreeIn_le_six`, `degreeIn_spatialLinks_le_four`, `card_walks_le` (`6·5^n` from a detector), `card_polygons_le` (`6TL²·5^n` simple cycles of `n+1` links). The `SimpleGraph` lemmas of `FT/FowlerThreshold.lean` are not used: at `L = 2` the lattice has parallel links. |
| §5.3 Threshold `p, q < 0.0114` (3D), `p < 0.0373` (2D) from connective constants | **restricted** (local fix) | With the crude count (`p, q < 0.0101`, `p < 0.0286`): `FT/Counting/ToricSpacetimePathThreshold.lean`: `prob_logicalFailure_le_pathTail` (`P_fail ≤ (6/5)TL²(10√m)^L/(1−10√m)`), `prob_logicalFailure_le_pathTail_succ` (prefactor `(6/5)(T+1)L²`), `prob_logicalFailure_le_pathTail_independent`, `prob_logicalFailure_le_planeTail` (`(4/3)L²(6√p̃)^L/(1−6√p̃)`, stated at `T = 1`: scope restriction). Anisotropic `p ≠ q`: `FT/Counting/ToricSpacetimeAnisotropic.lean` (`exists_anisotropic_threshold`, region `3a + b + 5ab < 1`). Connective-constant version, conditional on the polygon count `K μ^n` (scope restriction): `FT/Counting/ToricSpacetimeConnective.lean`: `prob_logicalFailure_le_of_count` (`P_fail ≤ K(2μ√m)^L/(1−2μ√m)`), generic `sum_le_of_count`. Note `docs/paper-gaps/dklp_path_counting.tex`. |
| §5.3 Planar code: count relative polygons | **restricted** | `FT/Counting/PlanarSpacetimePathThreshold.lean`: `PlanarSpacetime.prob_logicalFailure_le` (`P_fail ≤ (2/5)T(L² + (L−1)² + L(L−1))(10√m)^L/(1−10√m)` for any minimum-cost decoder relative to the rough boundaries); generic relative polygons and cut parity in `FT/Counting/RelativeCyclePeierls.lean`. Identified with `planarCode m m` in `FT/Counting/PlanarSpacetimeCode.lean`: `sum_marks_eq_syndrome` (the detector marks of a link set, summed over the time slices, give the `Z`-check syndrome of its projection), `card_le_of_notMem_C_X` (a closed set whose projection is not an `X`-stabilizer has at least `m + 1` links), `prob_logicalFailure_le_planarCode` (failure stated as a projected residual outside `C_X`). The decoder hypotheses are still stated as relative closure in the decoding graph. Note `docs/paper-gaps/dklp_time_boundary.tex`. |
| §5.3 de Gennes `O(N → 0)` remark | **excluded** | Heuristic analogy. |

### §6 Finite time and computation

| Item | Status | Library / reason |
|---|---|---|
| §6.1 Final time slice as a relative boundary; projection onto the final slice | **restricted** | `Codes/Quantum/ToricTimeBoundary.lean` (noisy reference and last rounds, `recovers_of_cost_sum_lt`, `late_error_indistinguishable`) gives the deterministic part. Probability bounds: `FT/Counting/ToricTimeBoundaryThreshold.lean`: `prob_relPolygon_le` (a relative polygon of `≥ ℓ` links in the residual of any minimum-cost decoder, `≤ (2/5)(3T+4)L²(10√m)^ℓ/(1−10√m)`), `prob_closedWinding_le` (a winding closed polygon, same with `ℓ = L`). Scope restriction: no logical-failure bound for open chains ending on the final slice, which the detectors do not determine (`late_error_indistinguishable`). Note `docs/paper-gaps/dklp_time_boundary.tex`. |
| §6.2 Overlapping recovery with windows of length `T`, `E′_old` / `E′_keep` | **restricted** (scope restriction) | Unit 8. Consistency and the per-window polygon bound: `FT/Counting/WindowedRecovery.lean` (`isRelClosed_committed`, `residual_inter_com`, `marks_windowResidual`, `sum_windowPolygon_le(_uniform)`). **Logical failure bound, by the cluster route** (`docs/paper-gaps/dklp_window_recovery.tex`, sections "A cluster route" and "The cluster route in Lean"): `FT/Counting/WindowedClusters.lean`. The carried parts `E_k` (`carried`) are the parts outside `κ_k` of the label-graph components of `R'_k = R_k ∆ E_k` (`adjusted`) that meet `κ_k`; `adjusted_invariant`: off the event `ClusterBad` (a connected set `X` of `≥ ℓ` labels with `|X| ≤ 6 |X ∩ F|`) every `R'_k` is closed at the interior of window `k` and its components have `< ℓ` labels; `residual_eq_symmAcc`, `isRelClosed_compIn_pieces`: the global residual `F ∆ K_n` is the symmetric difference of short connected relatively closed pieces; `logical_eq_zero_of_not_bad`; `prob_logical_windowed_le`: `P(φ(F ∆ K_n) ≠ 0) ≤ |ι|/(eΔ) · (2eΔq)^ℓ/(1−2eΔq)` for rate `p ≤ q⁶`, label-graph degree `≤ Δ`; `prob_logical_windowed_le_linear`: `≤ nM/(2eD) · (4eDq)^ℓ/(1−4eDq)` (vertex degree `≤ D+1`, commit sets `≤ M` labels), linear in the number `n` of windows. Toric instance (`FT/Counting/ToricWindowedClusters.lean`): label graph of degree `≤ 10`, `prob_clusterBad_le` and `prob_winding_windowed_le`: `≤ (3T+4)L²/(10e) · (20eq)^ℓ/(1−20eq)` for `1 ≤ ℓ ≤ L`, threshold `p < (20e)^{-6}`. Concrete slab schedule (`FT/Counting/ToricSlabSchedule.lean`): `Toric.TimeBoundary.slabSchedule n s B` (window `k` = layers `[ks, ks+s+B)`, last window unbounded above; commit slab `[ks, ks+s)`), `clusterSchedule_slab` (`ClusterSchedule` derived for `1 ≤ ℓ`, `2ℓ ≤ s`, `ℓ ≤ B`, `1 ≤ n`), existence of minimum window decoders (`LabelledCycles.minDec`, `isMinWindowDecoder_minDec` under solvability of each window target; `isMinWindowDecoder_slab` proves solvability for `2 ≤ s`, `(n−1)s ≤ T+1` by projecting the residual onto layer `js`, `exists_push`), and the unconditional bounds `prob_winding_slab_le`, `prob_winding_slab_le_windows` (`≤ n · 3sL²/(10e) · (20eq)^ℓ/(1−20eq)` when `T+2 ≤ ns`) and `prob_winding_slab_le_canonical` (`n = (T+1)/s+1`, no schedule hypotheses), threshold `p ≤ q⁶`, `20eq < 1`. Restrictions: minimum-cardinality window decoders and one rate (DKLP: log-odds weights, rates `p`, `q`); the toric winding statement treats the time boundaries as interior (perfect reference and final readout). The printed comparison with infinite-memory decoding (toric.tex lines 1043–1061) is not formalized. |
| §6.3 Transversal CNOT: combined chains with rates `2p(1−p)`, `2q(1−q)`; condition `p + p_CNOT < p_c(q)` | **done** (local fix) | `FT/Counting/ToricTransversalCNOT.lean`: `TransversalCNOT.isLocalStochastic_combine` (the pattern `(F₁ ∩ B) ∆ F₂` is local stochastic with rate `r₁ + r₂` before the gate, `r₂` after), `isLocalStochastic_left`, `Toric.Spacetime.prob_logicalFailure_le_combine` (any dominating rates `p′, q′`; a faulty gate raises the joint rates on its slice), `prob_logicalFailure_le_combine_double` (rates `2p`, `2q`). Local stochastic noise gives `2p` in place of `2p(1−p)`. Note `docs/paper-gaps/dklp_time_boundary.tex`. |
| §6.3 Block size `O(log² T)` for a computation of length `T` | **restricted** | `FT/SurfaceFactory.lean`: `surface_threshold` gives `d ≤ a log(N/ε) + b`, conditional on gadget witnesses (see the comparison below). `FT/Counting/SurfaceComputationPaths.lean`: `surface_threshold_paths` discharges the witness of every toric or planar memory gadget at `2eΔ√p < 1`. `FT/Counting/SurfaceGadgetPaths.lean`: `surface_threshold_gadgets` (`Δ ≥ 10`, `c ≥ 12`) discharges every gadget that is a union of at most `n` basic gadgets (`IsGadgetComposite`): toric/planar memory, toric transversal CNOT (`IsToricCNOT.witnessed`, rate `2p`), any gadget given as a decoding graph with boundaries (`DecodingGadget.witnessed`: merges, splits, rotations once their graph, degree `≤ 6` and distance are supplied), and the library's `Z̄Z̄` merge (`IsMergeZZ`). The `X̄X̄` merge is discharged from the library's own objects: `FT/Counting/SeamReadoutGraph.lean` puts any seam readout model (`LatticeSurgery.SeamReadout.Model`, `decode`) with a graph presentation (`SeamReadout.Graph`) into decoding-graph form (layers `0..T+1`, the last round noisy, the seam checks of layer `0` a time-like boundary; `isRelClosed_of_rep_eq`, `exists_rep_eq_of_isRelClosed`: two histories explain the same record iff their link sets differ by a relatively closed set; `Graph.distance` from `pair_bound`; `Graph.witnessed`: failure of `decode` witnessed with `walkBound |links| 5 (min d (T+1)) p`); `FT/Counting/RoughMergeGadget.lean`: `RoughSeam.graph` (the vertex checks of `roughHX m` are graph-like, `roughHX_apply`, `word_rowEquiv`), `card_lab_le` (`≤ 6(m+1)³` links), `IsMergeXX`, `IsMergeXX.witnessed` (`uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12`), `surface_threshold_surgery` (each gadget a composite, an `X̄X̄` merge, or witnessed). Splits and the smooth merge (2026-12-09, scope restriction): `FT/Counting/SeamSplitGadget.lean`: a split is the time-reversed merge (`History.rev`, `splitTape`, `splitBit` = seam parity at the cut, `splitTape_eq_tape_rev`, `splitTape_eq_iff`), distance `min d (T+1)` (`split_pair_bound`, `decodeSplit_correct`), `Graph.witnessedSplit` (same weight as the merge); `Model.comap`, `Graph.comap`, `Protects.comap`. `FT/Counting/SmoothSeamGadget.lean`: the generic transposition `hgpHZ_mulVec`; the smooth merge as the rough model relabelled (`SmoothSeam.model`, `word_checkEquiv`, `mask_eq`, `protects` at `m + 1`, `card_lab_le ≤ 6(m+1)³`); `IsSeamMerge`, `IsSeamSplit`, `IsSplitXX`, `IsMergeZZPath`, `IsSplitZZ`, `IsSurgeryGadget`, `IsSurgeryCNOT` (four seam gadgets; weight `4 uniformBound c Δ p d`), all witnessed at `Δ ≥ 2`, `c ≥ 12`, `2eΔ√p < 1`; `surface_threshold_surgery_split` (`Δ ≥ 10`, `n ≥ 4`, `c ≥ 12`; gadgets composite, seam gadget, surgery CNOT or witnessed); `surface_threshold_clifford` (computations with `nT = 0`: no `IsFactorySlot` hypothesis). Soundness derived for a class (2026-12-09, scope restriction): `FT/Counting/SurgeryFrameSoundness.lean`: `SurfaceComputation.SurgeryFrame.Circuit` (the Pauli-frame class: `K` gadgets in time order on `n` patches, each performing a `LogicalOp` (idle, `prepZ`, `prepX`, `readZ`, `readX`, `cnot c t`), with discrepancy bits `bits k ω` (decoded minus true logical bits), an injection `inject k` into the logical frame and a record flip `flip k`, both vanishing at zero; failure event `bits k ω ≠ 0`; wrong run: a flipped readout record or a nonzero final frame), `Circuit.sound` and `Circuit.toComputation` (the field `Computation.sound` **proved** for this class), `surface_threshold_surgery_circuit` (the conclusion of `surface_threshold_clifford` for every such circuit, `Δ ≥ 10`, `n ≥ 4`, `c ≥ 12`, `2eΔ√p < 1`, **no soundness and no factory hypothesis**); the CNOT injection derived from the exact identity: `cnotCorr_add` and `surfaceCode_latticeSurgeryCNOT_decoded` (with announced outcomes `m + δ` the output is the exact CNOT output of `surfaceCode_latticeSurgeryCNOT` followed by `Z̄_C^{δ₂} ⊗ 1 ⊗ X̄_T^{δ₁+δ₃}`), `cnotInject`, `cnot_witnessed` (six discrepancy bits, weight `6 uniformBound c Δ p d`). The injections of memory, preparation, readout and split bits are the definition of the class (soundness holds for any injection vanishing at zero); magic-state slots are not in the class, so `IsFactorySlot` remains for computations that consume them. Ancilla preparation and readout and merged-patch memory (`FT/Counting/SurgeryCNOTGadget.lean`): `IsFullSurgeryCNOT` (four seam gadgets, ancilla preparation and readout as `IsPlanarMemory`, the two merged-patch memories as gadgets witnessed with `uniformBound c Δ p d`), `IsFullSurgeryCNOT.witnessed` (`8 uniformBound c Δ p d`), `surface_threshold_surgery_full` (`n ≥ 8`). Merged-patch memory (2026-12-09, `FT/Counting/MergedPatchMemory.lean`, scope restriction): `RectSpacetime` (the spacetime graph of the rectangular planar code of DKLP §3.2 with `L` columns between the rough sides, `W` rows, `T` noisy rounds and a perfect one; degree `≤ 6`, `ends_square`: the square case is `PlanarSpacetime.ends`), `RectSpacetime.card_le_of_crossing` (distance: a relatively closed set crossing the first column an odd number of times has `≥ L` links), `card_loc_le` (`≤ 3TLW` links); `ScaledDecodingGadget B` (the data of `DecodingGadget` with link budget `B d³`), `ScaledDecodingGadget.witnessed` (`uniformBound c Δ p d` for `Δ ≥ 3`, `c ≥ 3B`), `DecodingGadget.toScaled`, `DecodingGadget.witnessed_of_scaled` (the old statement, `B = 3`, `c ≥ 9`, as a corollary); `IsMergedPatchMemory` (minimum-weight decoding of `≤ d` rounds of a rectangle with `d ≤ L`, `LW ≤ 2d²`: the `d × 2d` merged patch in either orientation), `IsMergedPatchMemory.witnessed` (`d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`, at most `6d³` links), `IsMergedPatchMemory.scaledDecodingGadget` (`B = 6`); `IsMergedSurgeryCNOT` (the full CNOT with structural merged-patch memories), `IsMergedSurgeryCNOT.isFullSurgeryCNOT`, `.witnessed` (`8 uniformBound c Δ p d`), and `surface_threshold_surgery_merged` (`Δ ≥ 10`, `n ≥ 8`, `c ≥ 12`, `2eΔ√p < 1`): **no merged-patch memory hypothesis**. The merged patch's graph is defined from the rectangle's geometry, not derived from the seam readout models, and its boundary rounds are perfect. Pauli-frame form derived (2026-12-09, `FT/Counting/SurgeryFrameGadgets.lean`) for memory (`idle_decoded`: a residual `X̄^{δ₀}Z̄^{δ₁}S`, `S` a stabilizer, acts on every code state as `frameOp` of `idleInject q δ`), preparation (`prepZ_decoded`: `X̄^{δ₀}|0̄⟩`; `prepX_decoded`: `±Z̄^{δ₁}|+̄⟩`) and readout (`readZ_decoded`, `readX_decoded`: outcome `c + LogicalOp.record`, `measProj_mulVec_of_eigen`; `readFlip`), on any `LogicalBlock`; the split frame bits remain part of the class definition (no decoded-outcome identity for a split in the library). The rotation is stated only at `L = 3`; the preparation's final round is taken perfect. The two smooth-merge models are related (2026-12-09, `FT/Counting/MergeZZRelation.lean`): `SmoothSeam.slotEmb` (links into detector slots, terminal slots not hit), `toDetector`, `ofDetector`, `tape_toDetector` (records correspond along `checkEquiv`), `cost_toDetector`, `pack_toDetector`; the ambiguity events `SeamAmbiguous`, `DetAmbiguous` (an explanation of the record of no larger cost with the other parity) are identified (`detAmbiguous_toDetector_iff`); `IsMergeZZPath.exists_detAmbiguous`: a failure of `IsMergeZZPath` implies the detector model's ambiguity event for the transported fault pattern; `seamAmbiguous_of_mergeZZFails`: a failure of `IsMergeZZ` with selector `raw` and no terminal flip implies the seam model's ambiguity event. Neither failure event implies the other: `SeamReadout.exists_tie` (two rounds, a seam report flipped in round `0` or `1`: two histories of cost one, same record, opposite parities; a minimum-cost decoder fails on exactly one, chosen independently by `Classical.choose` in `SeamReadout.decode` and by `argminOn` in `Seam.Time.estimate`). The selector `detector` (`localDecode`) is not compared. Growth steps and standard circuits (2026-12-09): `FT/Counting/PlanarGrowthGadget.lean`: `surface_threshold_surgery_growth` (as `surface_threshold_surgery_merged`, with a growth step `IsPlanarGrowth` as a further gadget kind); `FT/Counting/SurgeryFrameStandard.lean`: `surface_threshold_standard` (the same conclusion for every `StdCircuit`, whose injections and record flips are fixed by the gadget kind rather than supplied, with memory, preparation and readout injections derived; the split bits of the CNOT kind are still defined). Merged patch from the seam model (2026-12-09, `FT/Counting/SeamRectangle.lean`, scope restriction): `RectSpacetime.bdT first last` (the rectangle with time-like boundaries at given vertices of the first and last layer; `bdT_bot`: none is the old boundary), `card_le_of_crossing_bdT` (time-like boundary at columns `≥ k`, `k ≤ L`: an odd-crossing relatively closed set has `≥ k` links; `card_le_of_crossing_of_bot` recovers `card_le_of_crossing`), `exists_short_crossing_last` (with the whole last layer a boundary, a two-link relatively closed set with odd crossing: no distance for a noisy last round); generic `LabelledCycles.marks_map_apply`, `isRelClosed_map_iff` (closure along a link bijection with a vertex map), `exists_minDec`; `RoughSeam.labEquiv`, `vtxMap`, `ends_labEquiv`, `bd_iff_vtxMap`, `isRelClosed_iff_rect` (**the spacetime graph `SeamReadout.Graph.ends` of the rough merge is `RectSpacetime (2m+2) (m+1) (T+1)` with boundary `seamBd`**: rough sides, seam row of layer `0`, whole last layer), `exists_decode_rect` (**the library's `SeamReadout.decode` is a minimum-weight decoder of that rectangle**); `IsSeamPatchMemory` (merged-patch memory with time-like boundaries at columns `≥ d`), `IsMergedPatchMemory.isSeamPatchMemory`, `IsSeamPatchMemory.witnessed` (`uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12`); `RoughSeam.cutRow`, `seamBd_iff_cut` (merge and merge-followed-by-split boundaries agree off the last layer), `RoughSeam.isSeamPatchMemory` (the merged patch of the rough merge followed by its split, seam row time-like at the first round and at the cut, is an `IsSeamPatchMemory` of distance `m + 1` for any minimum-weight decoder, `exists_minDec_cut`); `IsSeamSurgeryCNOT` (contains `IsMergedSurgeryCNOT`), `.isFullSurgeryCNOT`, `.witnessed` (`8 uniformBound c Δ p d`), `SurgeryFrame.surface_threshold_standard_seam`. Remaining: the decoder of the merge followed by the split is a minimum-weight decoder of the derived graph, not a seam readout model of the library (the library has no combined merge-split model), and the inherited checks after the cut are read perfectly. Note `docs/paper-gaps/dklp_surgery_seams.tex`. |

### §7 Syndrome measurement circuits

| Item | Status | Library / reason |
|---|---|---|
| §7 Single-ancilla circuit, CNOT order N-W-S-E | **done** | `ToricExtraction` (four CNOT layers). |
| §7 Hooks: a two-qubit error from one fault is parallel to one cut only | **done** | `ToricCircuitDistance` (a hook crosses at most one parallel cut). |
| §7 Effective rates `q_single = p_p + 4p_CNOT + 6p_s + p_m`, `p_hook = 2p_CNOT + p_s`, etc. and the bound with `(100 p_single)^{H/2}(1 + p_hook/(50 p_single²))^{H₂}…` | **restricted** (scope restriction) | Unit 11. `FT/Counting/ToricCircuitHookThreshold.lean`: `SurfaceComputation.sum_le_of_mechanisms` (generic: mechanisms flipping `≤ 2` links, `≤ k` per link, local stochastic rate `p`; bound `walkBound |S| D ℓ (k√p)`, a polygon of `n` links needs `≥ n/4` faulty mechanisms), `Toric.Spacetime.prob_logicalFailure_le_mechanisms` (`P_fail ≤ (6/5)TL²(10√(k√p))^L/(1−10√(k√p))`, threshold `p < 10⁻⁴/k²`). Single and hook rates are not separated and the hook geometry is not used: `docs/paper-gaps/dklp_hook_mechanisms.tex`. Also `FT/Counting/ToricCircuitThreshold.lean` (degree `115200`). Weighted decoder (`FT/Counting/ToricCircuitWeightedThreshold.lean`): generic weighted Peierls bound with sources `LabelledCycles.sum_le_of_cycle_witness_sources` (factor `(1−r)/b^c + r b^c`), weighted minimal-circuit witness `exists_cycle_of_sectorFailure_weighted`, `sectorFailureMass_le_weighted` (per-detector certificate `ρ < 1`, bound `(T+1)L²ρ^L/(1−ρ)`), `sectorFailureMass_le_typed` (location kinds with costs `c_k`, rates `p_k`, `ρ = Σ_k d_k((1−p_k)/b^{c_k} + p_k b^{c_k})`; the typed degrees `d_k` are a hypothesis), `sectorFailureMass_le_weighted_uniform` (one kind, proved degree `60`). Typed degrees (`FT/Counting/ToricTypedDegree.lean`; the stencil marking `exists_injective_mark` and the counting lemma `card_incident_le_marks` of `Codes/Quantum/ToricDetectorDegree.lean` give both the untyped `degree_le` (60) and the typed counts, one injection proof): `SlotKind` (preparation, CNOT, measurement, storage), `typed_degree_le` (at most `6`, `44`, `2`, `8` links of each kind at a detector, `kindCount`; hooks and diagonal pairs are CNOT links), `sectorFailureMass_le_hardware` (`sectorFailureMass_le_typed` with these numbers, no degree hypothesis), `sectorFailureMass_le_hardware_linear` (minimum-location decoder: region `6p_p + 44p_CNOT + 2p_m + 8p_s < 1/240`), `sectorFailureMass_le_hardware_sqrt` (log-odds costs realized exactly, `b^{2c_k} p_k = 1`: region `6√p_p + 44√p_CNOT + 2√p_m + 8√p_s < 1/2`). Concrete circuit: `FT/Counting/ToricCircuitPathThreshold.lean` on the circuit's own detector multigraph (links = charged location + two-endpoint detector word of one fault, so hooks and diagonal pairs are links; degree `60`, at most `30(T+1)L²` links): `Toric.Extraction.DetectorGraph.exists_walkSet_of_sectorFailure` (detector map: a failure of a sector-wise minimum-location fit leaves a simple cycle of `≥ L` links at distinct locations, half faulty), `sectorFailureMass_le_path` (`P_fail ≤ (60/59)(T+1)L²(118√p)^L/(1−118√p)`, threshold `p < 118⁻² ≈ 7.2 × 10⁻⁵`, against `(360e)⁻² ≈ 1.0 × 10⁻⁶` for the cluster bound `sectorFailureMass_le`), `sectorFailureMass_tendsto_zero_path`; generic `SurfaceComputation.Witnessed.ofWalkSetsInjOn`. One rate for all locations, one sector at a time. |
| §7 `(p_s)_c > 1.7 × 10⁻⁴`, `3p_CNOT + 2p_s < 3.5 × 10⁻⁴` | **open** | Unit 11 remainder. Done: the concrete mechanism list (`ToricCircuitPathThreshold`, uniform rate `7.2 × 10⁻⁵`), the cost-weighted decoder (`sectorFailureMass_le_typed`) and the typed incidence counts `6/44/2/8` (`ToricTypedDegree`), giving the typed region `6p_p + 44p_CNOT + 2p_m + 8p_s < 1/240` (one rate `p < 1/14400 ≈ 6.9 × 10⁻⁵`; storage only `p_s < 1/1920 ≈ 5.2 × 10⁻⁴`; CNOT only `p_CNOT < 1/10560 ≈ 9.5 × 10⁻⁵`). These are for the circuit of `ToricExtraction` with hardware-location kinds, not DKLP's model (storage at every step of the schedule, mechanisms `p_single`, `p_hook`); the storage-only number is not comparable with `(p_s)_c > 1.7 × 10⁻⁴`. Missing: the binomial count of hook positions and the derivation of the printed region; see `docs/paper-gaps/dklp_hook_mechanisms.tex`. Arithmetic checked: maximum at `p_single = (3/40)² = 9/1600`, `q_single = 1/400`. |

### §8 Measurement, preparation, code growth

| Item | Status | Library / reason |
|---|---|---|
| §8.1 Destructive measurement, minimum weight on the outcomes | **done** | `ToricDestructiveReadout`, `FT/Counting/ToricReadoutThreshold.lean` (cluster constants). |
| §8.1 Nondestructive measurement through an ancilla block and transversal CNOT | **restricted** | `AFT.TransversalCSSLayer` gives the transversal layer; the decoding of the coupled blocks is unit 9 (`prob_logicalFailure_le_combine`); the measurement protocol itself is not stated. |
| §8.2 Preparation of `|0̄⟩` by repeated site measurement | **done** (perfect measurement) | `ToricDefects.prepare_zero_any_pairing`, `SurfacePreparation`. Noisy preparation is covered through `SurfaceFactory` hypotheses, and (2026-12-09) as a planar memory gadget whose last round is taken perfect: the ancilla preparation of `IsFullSurgeryCNOT` (`FT/Counting/SurgeryCNOTGadget.lean`); its failure is witnessed (`IsPlanarMemory.witnessed`) but its logical action is not derived from the noiseless preparation. |
| §8.3 Plaquette and site moves `Z₁Z₂Z₀`, `X₁ → X₁X₀`; growth from distance `L` to `L + 1` | **restricted** | Moves done: `FT/Counting/DKLPCodeMoves.lean`: `DKLPGadgets.plaquetteMove_mul_toMatrix`, `siteMove_mul_toMatrix` (instances of `Clifford.cnot_mul_toMatrix`), `plaquetteMove_Z_new` (`Z₀ ↦ Z₁Z₂Z₀`), `plaquetteMove_X_left/right` (`X₁ ↦ X₁X₀`, `X₂ ↦ X₂X₀`), `siteMove_X_new`, `siteMove_Z_left/right`, `plaquetteMove_stabilizes`, `siteMove_stabilizes` (generic `mulVec_eq_of_conj`). Growth `L → L + 1` (2026-12-09, local fix and scope restriction, `docs/paper-gaps/dklp_surgery_seams.tex`): `FT/Counting/PlanarGrowthMoves.lean`: the schedule on `planarCode m n` (`X`-distance `m + 1`, `Z`-distance `n + 1`), one column step `m → m + 1` (new horizontal qubits `(m, b)` prepared in `X = +1`, new vertical qubits `(m + 1, i)` in `Z = +1`; stage 1 CNOT `(m, i) → (m + 1, i)`, stage 2 CNOT `(m, b) → (m + 1, b), (m + 1, b + 1)`: site and plaquette moves) and one row step `n → n + 1` (`colCnots`, `rowCnots`); `colCnots_x`, `colCnots_z`, `rowCnots_x`, `rowCnots_z`, `colCnots_pauli`, `rowCnots_pauli` (the composite of the CNOTs acts on Paulis by the binary symplectic maps `colX`, `colZ`, `rowX`, `rowZ`; generic `foldl_cnotFun_x`, `foldl_cnotFun_z`, `runAdds_apply`); `map_span_colInitX`, `map_span_colInitZ`, `map_span_rowInitX`, `map_span_rowInitZ` (the old checks together with the new one-qubit checks are carried exactly onto `C_X`, `C_Z` of `planarCode (m + 1) n`, resp. `planarCode m (n + 1)`; every new check has a deterministic first value); `colX_pushCol_xBar`, `colZ_pushCol_zBar`, `rowX_pushRow_xBar`, `rowZ_pushRow_zBar` (the logical operators are carried to the logical operators); `grow_planarCode` (column then row step: `planarCode m m` of distance `m + 1` to `planarCode (m + 1) (m + 1)` of distance `m + 2`, i.e. DKLP distance `L → L + 1`). Spacetime graph of the deformation: `FT/Counting/PlanarGrowthGadget.lean`: `GrowSpacetime` (the links of `RectSpacetime L W T` active at time `t` for a time-dependent rectangle `Lt t × Wt t`; rough boundary at column `0` and `Lt t`), `degreeIn_le_six`, `card_loc_le`, `card_le_of_crossing` (distance: a relatively closed set with odd crossing has `≥ min_t Lt t` links), `constEquiv`, `ends_constEquiv`, `bd_const_iff` (constant `Lt`, `Wt` is `RectSpacetime`); `IsGrowthSector`, `IsGrowthSector.witnessed` (`uniformBound c Δ p d`, `d ≥ 1`, `Δ ≥ 2`, `c ≥ 24`, at most `12d³` links), `IsGrowthSector.scaledDecodingGadget` (`B = 12`), `IsPlanarGrowth` (two sectors), `IsPlanarGrowth.witnessed`, `surface_threshold_surgery_growth` (growth steps admitted as gadgets). Restrictions: four CNOT layers act on whole rows in parallel (DKLP grow by single moves; local fix: same Clifford, fewer rounds); the boundary moves only between rounds and faults inside the growth CNOT layers are not modelled; the decoder of `IsGrowthSector` is stated on the graph, and the graph is not identified with the checks of the growing code (only the constant square case is, by `PlanarSpacetimeCode`). |

### §9 Universal gates

| Item | Status | Library / reason |
|---|---|---|
| §9 Transversal CNOT | **done** | `AFT.TransversalCSSLayer`. |
| §9 Hadamard: transversal `H` exchanges boundaries, then a boundary modification | **done** | `FT/PatchRotation.lean` (rotation and Hadamard at `L = 3`); `ToricDefects.hadamardShift`. General `L`: **restricted**. |
| §9 Phase gate via `Λ(iY) = (I⊗H)Λ(X)(I⊗H)Λ(X)` and the ancilla `a|+⟩ + b|−⟩` producing `U` or `U*`, read with a real observable | **done** | `FT/Counting/DKLPGadgets.lean`: `controlledIY_eq` (`Λ(iY) = Λ(Z)Λ(X)`), `controlledIY_eq_hadamard`. `FT/Counting/DKLPGadgetsAncilla.lean`: `expect_conj_mulVec` (for a real state `ψ` and a real Hermitian observable `A`, `⟨U*ψ|A|U*ψ⟩ = ⟨Uψ|A|Uψ⟩`), with `map_star_mulVec_of_real`, `expect_star`, `star_expect_of_isHermitian`. The preparation of the ancilla itself is not stated. |
| §9 Toffoli from the ancilla `2^{−3/2} Σ (−1)^{abc}|abc⟩`, stabilized by `Λ(Z)₁₂X₃` and cyclic shifts | **done** | `FT/Counting/DKLPGadgets.lean`: `cz_flip_toffoliAncilla`; `FT/Counting/DKLPGadgetsAncilla.lean`: `cz_flip_toffoliAncilla_shift₁`, `_shift₂` (the cyclic shifts), `eq_smul_toffoliAncilla` (every common `+1` eigenvector of the three is a multiple of the ancilla, so measuring them prepares it). Consumption (DKLP defer to Shor; the circuit used is `CCZ` teleportation): `FT/Counting/DKLPToffoliAncilla.lean`: `toffoliAncilla_eq_smul_magicStateCCZ` (the ancilla is `√8 · CCZ|+⟩^{⊗3}`), `toffoli_teleportation` (`H₂ · cczCorr b · ⟨b|_anc · CNOT^{⊗3} · H₂` on `ψ ⊗ ancilla` gives `(−1)^{b₀b₁b₂} (Tof ψ) ⊗ |b⟩`, Clifford gates and `Z` measurements only, via `GateTeleportation.ccz_teleportation` and `Clifford.hadamard_mul_ccz_mul_hadamard`), `toffoli_teleportation_prob` (each outcome with probability `1/8`). |
| §9 Purification of the ancilla | **excluded** | Stated only as a sketch with no rates. |

### §10 Four-dimensional local decoder

| Item | Status | Library / reason |
|---|---|---|
| §10 4D toric code: qubits on plaquettes, checks of weight 6 | **done** | `Stabilizer/Homological.lean`: `toric4D` and metachecks. |
| §10 Local rule: flip if 3–4 incident strings, never if 0–1, probability 1/2 if 2 | **done** | `FT/Counting/Toric4DLocalRule.lean`: `BasedComplex.hammingNorm_localRule_le` (one sweep over nonoverlapping plaquettes never increases total string length, any coins), `hammingNorm_localRule_lt` (a flip at 3 strings shortens by at least 2), on any `toricComplex L hL D`, so on `toric4D`; generic `LocalRule.card_localRule_le`. |
| §10 Heat-bath comparison, `q_c ≥ μ₄^{−4} ≈ 4.8 × 10⁻⁴` | **excluded** | Heuristic: DKLP compare with an equilibrium heat bath without a proof. |

### Gottesman Chapter 17

| Item | Status | Library / reason |
|---|---|---|
| §17.2.3 Robust decoding on `G × [1..T]` | **done** | `Toric.Spacetime` model and `ToricTimeBoundary`. |
| eq. (17.11) normalization | **done** (with correction) | `ToricDefects.faultProb_eq`; see errors table. |
| §17.3 simulated threshold `6.7 × 10⁻³` | **excluded** | Numerical. |
| §17.3.5 threshold proof ("will be added later") | **restricted** | Units 1–4 give it for a memory ending in a perfect round (`prob_logicalFailure_le_pathTail`; the 2D case on `ToricDecoding` as `Toric.prob_minCorrection_failure_le`); unit 7 bounds long relative polygons with a noisy final round; unit 8 (windows): consistency, the per-window bound, and a logical failure bound of the windowed decoder by the cluster route (`prob_logical_windowed_le`, fraction `1/6`), on the toric spacetime lattice with a concrete slab schedule and existing minimum window decoders (`prob_winding_slab_le_canonical`; unit costs, one rate, time boundaries interior). |

## Errors in the sources found by the audit

| Place | Printed | Correct | Library | Note |
|---|---|---|---|---|
| DKLP §4.1, channel | `p(1−p) ZρX` | `p(1−p) ZρZ` | — | Typographical. |
| DKLP §5.2 | the half-weight inequality holds for "any connected path, whether or not closed" | holds for every cycle (or relative cycle) contained in `E + E_min`; for such a cycle `H_m + H_e = H`. For an open path it fails (replacing a segment of `E_min` by a segment of `E` need not keep the boundary). | `decode_half_weight` (closed sets only), `exists_polygon_of_decode` | Does not affect the bound, which only uses cycles. `docs/paper-gaps/dklp_polygon_witness.tex` (with a `3 × 3` counterexample). |
| DKLP §5.3 | `n_SAP(ℓ) ≤ P₃(ℓ) μ₃^ℓ` with a polynomial `P₃` and `μ₃ ≈ 4.684` | `μ₃ ≈ 4.684` is a numerical estimate; the rigorous bound is `μ₃ < 4.7387` (Pönitz–Tittmann). For polygons, `p_n ≤ μ^n` up to a constant follows from supermultiplicativity (Hammersley), which is the rigorous form. | `prob_logicalFailure_le_pathTail` uses the crude count instead | Unit 5 states it with an imported bound on `μ`. `docs/paper-gaps/dklp_path_counting.tex`. |
| DKLP §5.3 | `p̃ < 1/87.8` gives `p < 0.0114` | gives `p < 0.01153`; `0.0114` is the bound on `p̃`, not on `p` | — | Conservative; harmless. The 2D figure `0.0373` is right. |
| DKLP §5.3, counting | the sum has "at most `2L⁴T²` terms" | depends on how `H` and `V` are ranged; the clean form sums a geometric series and gives a prefactor of order `L²T` | `prob_logicalFailure_le_pathTail` (prefactor `(6/5)TL²`) | Constant only. |
| DKLP §6 | `n_SAW` and `n_SAP` differ by a polynomial factor | not known; Hammersley–Welsh gives a factor `e^{O(√n)}`. Only the exponential rate matters for the threshold. | — | Avoided by counting non-backtracking walks. |
| DKLP §6.3 | the decoder's failure probability is monotone in the error rates | not proved, and false in general for a decoder whose weights depend on `p`. The counting bound is monotone, and under local stochastic noise with rate at most `p` it applies directly. | `IsLocalStochastic` hypotheses | Unit 9 is stated for local stochastic noise. |
| DKLP §9 | the ancilla has "fidelity that is exponentially small in `L`" | infidelity | — | Typographical. |
| DKLP §10 | closed loops counted by `n_SAW` | self-avoiding polygons | — | Terminology. |
| DKLP §5.3, planar code | the boundary has "no effect" on the count | relative polygons start and end on the boundary; the count has a different prefactor (boundary sites) and the same exponential rate | unit 6 | Constant only. |
| Gottesman eq. (17.11) | normalization constant | `(1−p)^{nT}(1−q)^{n′(T−1)}` | `ToricDefects.faultProb_eq` | Already recorded. |

## Central target

### The counting argument with explicit constants

Fix the spacetime lattice `Λ` of the toric code: `L × L` periodic in space, `T` rounds in time.
Qubit-error locations are horizontal links (rate `p`), measurement-error locations are vertical
links (rate `q`). Each vertex has degree at most 6 (`2D = 6` in three dimensions), and 4 in the
perfect-measurement plane.

1. **Witness.** If minimum-weight decoding (weights `w_h = log((1−p)/p)` on horizontal links,
   `w_v = log((1−q)/q)` on vertical links; or the unweighted cost) fails, then `E + E_min`
   contains a self-avoiding polygon `C` with nonzero spatial winding, so `C` has at least `L`
   horizontal links, and `w(C ∩ E) ≥ w(C)/2`.
2. **One polygon.** For a fixed polygon with `H` horizontal and `V` vertical links,
   `P(w(C ∩ E) ≥ w(C)/2) ≤ 2^{H+V} (p̃^H q̃^V)^{1/2}`, `p̃ = p(1−p)`, `q̃ = q(1−q)`, for
   independent noise; for local stochastic noise with unweighted cost, `≤ 2^{H+V} p^{(H+V)/2}`.
3. **Counting.** Non-backtracking walks of length `ℓ` from a fixed vertex in a graph of degree
   at most `Δ` number at most `Δ(Δ−1)^{ℓ−1}`. A polygon of length `ℓ` is such a walk from any of
   its vertices; root it at its least vertex, so the number of polygons of length `ℓ` is at most
   `|V(Λ)| · Δ(Δ−1)^{ℓ−1}`.
4. **Sum.** With `u = 2√(max(p̃, q̃))`, `P_fail ≤ |V(Λ)| · Δ/(Δ−1) · Σ_{ℓ ≥ L} ((Δ−1)u)^ℓ`.

### Proposed theorem, 2D (perfect measurement)

Toric code, distance `L ≥ 1`, one round of perfect syndrome measurement, noise local stochastic
with rate `p` on the `2L²` qubits (in particular independent flips with rate `p`), minimum-weight
decoding. If `6√(p(1−p)) < 1`, i.e. `p < 0.0286`, then

`P_fail ≤ (4/3) L² (6√(p(1−p)))^L / (1 − 6√(p(1−p)))`.

(Here `Δ = 4`, `|V| = L²`, `(Δ−1)·2 = 6`.) For local stochastic noise replace `p(1−p)` by `p`.
DKLP's `p < 0.0373` follows with `μ₂ < 2.6792` in place of `3` (optional, unit 5).

### Proposed theorem, 3D (noisy syndrome measurement)

Spacetime history of `T` noisy rounds followed by one perfect round (the library's
`Toric.Spacetime` model, `3TL²` locations), noise independent with rates `p` (qubits) and
`q` (measurements), or local stochastic with these rates, decoder `Toric.Spacetime.decode`
with any weights `w_h, w_v > 0` matching the odds. Isotropic form: if
`10√(max(p(1−p), q(1−q))) < 1`, i.e. `p, q < 0.0101`, then

`P_fail ≤ (6/5)(T+1)L² · (10√m)^L / (1 − 10√m)`, `m = max(p(1−p), q(1−q))`.

Anisotropic form: with `a = 2√(p(1−p))`, `b = 2√(q(1−q))`, the same bound with the
spectral radius of the step matrix `[[3a, 2b], [4a, b]]` in place of `10√m`; the radius is
below `1` iff `3a + b < 2` and `(1 − 3a)(1 − b) > 8ab`, equivalently `3a + b + 5ab < 1`. (Checks: `a = b` gives `a < 1/5`;
`b = 0` gives `a < 1/3`, the 2D value.) DKLP's `p, q < 0.0114` follows from
`μ₃ < 4.7387` (unit 5).

These improve the merged library constant (`p ≲ 3.4 × 10⁻⁴`, from the lattice-animal count with
degree 10 in `prob_logicalFailure_le_clusterTail`) by a factor of about 30.

Proved (2026-12-08): the isotropic 3D form with prefactor `(6/5) T L²` (the handshake count
`2 · 3TL²` of link ends replaces `|V| · Δ`), hence also `(6/5)(T+1)L²`, for local stochastic
noise with odds-matched integer costs (`prob_logicalFailure_le_pathTail`, `_succ`,
`_independent`); the 2D form with `(4/3)L²` on the spacetime model with `T = 1`
(`prob_logicalFailure_le_planeTail`). The anisotropic form
(`FT/Counting/ToricSpacetimeAnisotropic.lean`): `prob_logicalFailure_le_anisotropic`
(`P_fail ≤ 2TL²(2a x_h + b x_v) ρ^(L−1)/(1−ρ)` for any certificate `M x ≤ ρ x`, `x ≥ 1`,
`ρ < 1`) and `exists_anisotropic_threshold` (for `3a + b + 5ab < 1`, `P_fail ≤ K T L² ρ^(L−1)`
with `ρ = 1 − D/(1 + max(a, b))`, `D = 1 − 3a − b − 5ab`, `K = 2(2a(1+b) + b(1+a))(1 + max(a, b))/D²`).
The connective-constant version is proved conditionally on the polygon count (`prob_logicalFailure_le_of_count`).

### Proposed theorem, noisy ends and windows

Same model with noisy first and last rounds (`ToricTimeBoundary`), the decoder now also matching
to the time boundaries: failure requires either a winding polygon or a relative path from the
last slice of length at least the distance to the earlier windows. With windows of length
`T_w ≥ c L` and recovery committed only on the older half, the failure probability per window is
`O(L³ (10√m)^{L/2})`, giving a bound linear in the total number of rounds, with no perfect round
(units 7–8).

### Proposed theorem, circuit level

Toric code with the `ToricExtraction` schedule; independent faults with rates `p_p`
(preparation), `p_CNOT`, `p_s` (storage), `p_m` (measurement). With
`p_single = 5p_CNOT + 7p_s`, `p_hook = 2p_CNOT + p_s`, `q_single = p_p + 4p_CNOT + 6p_s + p_m`,
`q_hook = 3p_CNOT + 2p_s`: if `p_single < 1/100`, `q_single < 1/100`,
`p_hook < 5 p_single² (p_single^{−1/2} − 10)` and
`q_hook < (5/2) p_single q_single (q_single^{−1/2} − 10)`, then minimum-weight decoding fails
with probability exponentially small in `L`. In particular `p_CNOT = p_s = p_p = p_m = ε` with
`ε < 1.7 × 10⁻⁴` suffices. (Unit 11; DKLP §7.)

Proved (2026-12-09) with one rate `p` for every hardware location, on the circuit's own detector
multigraph (degree `60`, hooks and diagonal pairs as links), for each CSS sector decoded by a
minimum-location fit of its own record: `P_fail ≤ (60/59)(T+1)L²(118√p)^L/(1−118√p)`, threshold
`p < 7.2 × 10⁻⁵` (`Toric.Extraction.DetectorGraph.sectorFailureMass_le_path`). A decoder
minimizing a cost `Σ c_k` over location kinds, with rates `p_k`, fails with probability
`≤ (T+1)L²ρ^L/(1−ρ)` for `ρ = Σ_k d_k((1−p_k)/b^{c_k} + p_k b^{c_k}) < 1`, where the typed
incidence counts are proved, `d = 6, 44, 2, 8` for preparation, CNOT, measurement and storage
(`typed_degree_le`), giving the region `6p_p + 44p_CNOT + 2p_m + 8p_s < 1/240` for the
minimum-location decoder (`sectorFailureMass_le_hardware_linear`) and
`6√p_p + 44√p_CNOT + 2√p_m + 8√p_s < 1/2` for exactly realized log-odds costs
(`sectorFailureMass_le_hardware_sqrt`). The typed region above (DKLP's model) is not derived.

## Units of work

Ordered by dependency. Sizes: S (under ~300 lines), M (~300–1000), L (over 1000).

| Unit | Source | Content | Target file | Builds on | Size | Depends on | Status |
|---|---|---|---|---|---|---|---|
| 1 | DKLP §5.2 | A closed set of links with nonzero winding (in a graph, mod 2) contains a simple cycle with nonzero winding; winding is linear, cycles decompose a closed set. Combined with `decode_half_weight`: failure gives a half-faulty simple cycle with `≥ L` spatial links. | `FT/Counting/ToricSpacetimePolygon.lean` | `exists_witness_of_failure`, `decode_half_weight`, `spatial_length_of_winding`, Mathlib `SimpleGraph.Walk.IsCycle` | M | — | done: `exists_polygon_of_decode`, `exists_polygon_of_logicalFailure`; generic `LabelledCycles.exists_isSimpleCycle_of_additive` (`Binary/LabelledCycleWalks.lean`), built on `LabelledCycles.exists_cycle` |
| 2 | DKLP §5.3 | Spacetime graph has degree at most 6 (4 in a single slice); cycles of length `ℓ` through a fixed vertex number at most `Δ(Δ−1)^{ℓ−1}`. | `FT/Counting/ToricSpacetimePolygon.lean` | `card_nonBacktrackingWalk_fromVertex_le`, `IsSimplePath.isNonBacktrackingWalk`, `card_edgeFamily_of_nonBacktracking_le` (`FT/FowlerThreshold.lean`) | S | — | done by length: `degreeIn_le_six`, `degreeIn_spatialLinks_le_four`, `card_walks_le`, `card_polygons_le`; label walks in `Binary/LabelledCycleWalks.lean` instead of the `SimpleGraph` lemmas (parallel links at `L = 2`). Counts by numbers of horizontal and vertical links are replaced by weighted walk sums (unit 5, `sum_walks_some_le`) |
| 3 | DKLP §5.2–5.3 | 3D isotropic theorem: `P_fail ≤ (6/5)(T+1)L²(10√m)^L/(1 − 10√m)` for `m < 1/100`; for independent noise and for local stochastic noise. Corollary: tends to zero for `T` polynomial in `L`. | `FT/Counting/ToricSpacetimePathThreshold.lean` | units 1–2, `half_weight_odds_bound`, `momentFactor_of_odds`, `prob_logicalFailure_le` | M | 1, 2 | done: `prob_logicalFailure_le_pathTail` (`(6/5)TL²`, sharper than the target), `_succ` (`(6/5)(T+1)L²`, the target), `_independent`; generic `LabelledCycles.sum_le_of_cycle_witness` (`FT/Counting/CyclePeierls.lean`). Corollary for `T ≤ C L^k`: `FT/Counting/ToricSpacetimeConnective.lean`: `eventually_prob_logicalFailure_le`, `tendsto_pathTail_bound` |
| 4 | DKLP §5.3 | 2D theorem (perfect measurement): `p < 0.0286`, prefactor `(4/3)L²`; as the `T = 0` (or `q = 0`) case of unit 3, or directly on `ToricDecoding`. | `FT/Counting/ToricSpacetimePathThreshold.lean` | unit 3, `ToricDecoding.lean` | S | 3 | done: `Toric.prob_minCorrection_failure_le` and `prob_minWeight_failure_le` on `ToricDecoding` for every `L ≥ 2` (`FT/Counting/ToricPlaneThreshold.lean`); also `prob_logicalFailure_le_planeTail` on the spacetime model |
| 5 | DKLP §5.3 | Anisotropic `p ≠ q` bound by the step matrix `[[3a, 2b], [4a, b]]` and the region `(1−3a)(1−b) > 8ab`; optional connective-constant version taking a bound `μ_d` on rooted polygon counts as hypothesis (recovers `0.0114`, `0.0373`). | `FT/Counting/ToricSpacetimeAnisotropic.lean` | unit 3 | M | 3 | anisotropic part done: `sum_le_of_cycle_witness_weighted`, `stepCertificate`, `stepCertificate_explicit`, `prob_logicalFailure_le_anisotropic`, `exists_anisotropic_threshold` (region `3a + b + 5ab < 1`, equivalent to the printed pair). Connective-constant version conditional on the count `K μ^n`: `prob_logicalFailure_le_of_count` (`FT/Counting/ToricSpacetimeConnective.lean`) |
| 6 | DKLP §3.2, §5.3 | Planar code: relative polygons (paths between like boundaries) in the phenomenological planar spacetime graph; threshold with the same constants and a boundary prefactor. | `FT/Counting/PlanarSpacetimePathThreshold.lean` | `AFT.surfaceCode`, `AFT.surfaceCode_aft_threshold` model, `Planar.distance_planarCode`, units 1–3 | M | 3 | done: `PlanarSpacetime.prob_logicalFailure_le`, identified with `planarCode` by `prob_logicalFailure_le_planarCode` (`FT/Counting/PlanarSpacetimeCode.lean`); decoder hypotheses still in graph form; `FT/Counting/RelativeCyclePeierls.lean` |
| 7 | DKLP §6.1; Gottesman §17.2.3 | Noisy final round: decoder with time boundary, failure gives a winding polygon or a relative path to the last slice; bound for the logical state after projection onto the final slice. | `FT/Counting/ToricTimeBoundaryThreshold.lean` | `ToricTimeBoundary` (`recovery_iff`, `recovers_of_cost_sum_lt`, `late_error_indistinguishable`), unit 3 | M | 3 | restricted: `prob_relPolygon_le`, `prob_closedWinding_le`; no logical bound for open chains on the final slice |
| 8 | DKLP §6.2 | Overlapping recovery: windows of length `T_w`, commit the older half, carry the residual syndrome; failure probability linear in the number of windows; no perfect round anywhere. | `FT/Counting/WindowedRecovery.lean`, `FT/Counting/LabelComponents.lean`, `FT/Counting/FractionalPeierls.lean`, `FT/Counting/WindowedClusters.lean`, `FT/Counting/ToricWindowedClusters.lean` | unit 7 | L | 7 | mostly done (2026-12-09, scope restriction): `WindowedRecovery` (consistency, per-window bound) and, by the cluster route of `docs/paper-gaps/dklp_window_recovery.tex`, `LabelComponents` (components of label sets, `abs_sub_lt_card_of_isConnectedFinset` time span, `labelGraph_degree_le`), `FractionalPeierls` (`prob_exists_fracFaulty_connected_le`, any fraction `1/k`), `WindowedClusters` (`adjusted_invariant`, `residual_eq_symmAcc`, `logical_eq_zero_of_not_bad`, `prob_logical_windowed_le`, `prob_logical_windowed_le_linear`) and `ToricWindowedClusters` (`prob_clusterBad_le`, `prob_winding_windowed_le`, threshold `(20e)^{-6}`), `ToricSlabSchedule` (`slabSchedule`, `clusterSchedule_slab`, `isMinWindowDecoder_slab`, `prob_winding_slab_le_canonical`: failure linear in the number of windows). Missing: weighted costs and two rates; noisy time boundaries |
| 9 | DKLP §6.3, §8.1 | Transversal CNOT between two blocks: combined error chain has rates `2p(1−p)`, `2q(1−q)` (or local stochastic with rate `2p`); threshold condition `p + p_CNOT < p_c` with the unit 3 constant; nondestructive measurement through an ancilla block. | `FT/Counting/ToricTransversalCNOT.lean` | `AFT.TransversalCSSLayer`, unit 3 (or 7) | M | 3 | done (local fix, rate `2p`): `isLocalStochastic_combine`, `prob_logicalFailure_le_combine`, `prob_logicalFailure_le_combine_double`; nondestructive measurement protocol not stated |
| 10 | DKLP §4.4 | 3D exact identity: posterior of a homology class of spacetime chains equals the partition function of the random-plaquette `ℤ₂` gauge model on the Nishimori line. | `FT/Counting/SpacetimeGaugeModel.lean` | `ToricHamiltonian.cosetProb_eq_rbimPartition`, `ToricDefects.faultProb_eq` | M | — | done: `SpacetimeGauge.sum_chainProb_eq_gaugePartition`, `cosetProb_eq_gaugePartition`, `neg_one_pow_plaqBoundary`; instance `Toric.TimeBoundary.plaq`, `sum_plaq_edgeMark`, `sum_chainProb_eq_gaugePartition_toric` |
| 11 | DKLP §7 | Circuit-level threshold with hooks: effective rates `p_single`, `p_hook`, `q_single`, `q_hook`, the binomial count of hook positions, and the explicit region; `(p_s)_c > 1.7 × 10⁻⁴`. | `FT/Counting/ToricCircuitHookThreshold.lean` | `ToricExtraction`, `ToricCircuitDistance`, `ToricCircuitThreshold` (`circuitFailureMass_le`), units 1–3 | L | 3 | partial (scope restriction): generic engine `sum_le_of_mechanisms` (mechanisms flipping `≤ 2` links, one rate) and the toric instance `prob_logicalFailure_le_mechanisms` (threshold `p < 10⁻⁴/k²`), via `Witnessed.ofWalkSetsSources` (`m = 2`); the hook-position count and DKLP's printed region open. The `ToricExtraction` detector map is done (2026-12-09, `FT/Counting/ToricCircuitPathThreshold.lean`): circuit detector multigraph with hooks and diagonal pairs as links (degree `60`), `exists_walkSet_of_sectorFailure`, `sectorFailureMass_le_path` (threshold `p < 118⁻² ≈ 7.2 × 10⁻⁵`, sector-wise minimum-location decoder), `sectorFailureMass_tendsto_zero_path`. Weighted decoder with typed rates (2026-12-09, `ToricCircuitWeightedThreshold.lean`): `sectorFailureMass_le_typed`. Typed degrees proved (2026-12-09, `ToricTypedDegree.lean`): `typed_degree_le` (`6/44/2/8`), `sectorFailureMass_le_hardware`, `_linear` (region `6p_p + 44p_CNOT + 2p_m + 8p_s < 1/240`), `_sqrt`. Note `docs/paper-gaps/dklp_hook_mechanisms.tex` |
| 12 | DKLP §8.3, §9 | Small algebraic items: the moves `Z₁Z₂Z₀` and `X₁ → X₁X₀` by CNOT and growth `L → L + 1`; the phase-gate identity `Λ(iY) = (I⊗H)Λ(X)(I⊗H)Λ(X)` and the `U`/`U*` trick for real observables; the Toffoli ancilla is the common eigenstate of `Λ(Z)₁₂X₃` and its cyclic shifts. | `FT/Counting/DKLPGadgets.lean`, `FT/Counting/DKLPGadgetsAncilla.lean` | `FT/CodeDeformation.lean`, `SurfaceGateSet`, `UniversalityToffoli` | M | — | partial: `controlledIY_eq`, `controlledIY_eq_hadamard`, `cz_flip_toffoliAncilla`, `cz_flip_toffoliAncilla_shift₁/₂`, `eq_smul_toffoliAncilla`, `expect_conj_mulVec` (`U`/`U*` trick); CNOT moves done (`DKLPCodeMoves.lean`: `plaquetteMove_mul_toMatrix`, `siteMove_mul_toMatrix`, the six images, `plaquetteMove_stabilizes`, `siteMove_stabilizes`); Toffoli circuit consuming the ancilla done (`DKLPToffoliAncilla.lean`: `toffoli_teleportation`, `toffoli_teleportation_prob`); growth `L → L + 1` done with restrictions (2026-12-09, `PlanarGrowthMoves.lean`: `grow_planarCode`, `map_span_colInitX/Z`, `map_span_rowInitX/Z`; `PlanarGrowthGadget.lean`: `GrowSpacetime`, `IsPlanarGrowth.witnessed`; see the §8.3 row) |
| 13 | DKLP §10 | 4D local rule: one sweep never increases total string length; deterministic statement only. | `FT/Counting/Toric4DLocalRule.lean` | `Stabilizer/Homological.lean` (`toric4D`) | S | — | done: `hammingNorm_localRule_le`, `hammingNorm_localRule_lt` |
| 14 | DKLP §6.3; `FT/SurfaceComputation.lean` | Feed units 3, 6, 8 and 9 into the composition theorem: discharge `Witnessed` hypotheses of `surface_threshold` for memory and transversal steps with the improved path constants, and record the resulting rate. | `FT/Counting/SurfaceComputationPaths.lean`, `FT/Counting/SurfaceGadgetPaths.lean` | `Witnessed`, `Witnessed.ofCluster`, `surface_threshold`, units 6, 8, 9 | M | 6, 8, 9 | mostly done: `surface_threshold_paths` (memory); `surface_threshold_gadgets` (composites of memory, toric transversal CNOT, decoding-graph gadgets, `Z̄Z̄` merge), generic `Witnessed.ofWalkSetsSources` (labels with `≤ k` sources, sources of `≤ m` labels). `X̄X̄` merge done from the library's `RoughSeam.model` and `decode` (`SeamReadoutGraph.lean`: generic `SeamReadout.Graph.witnessed`; `RoughMergeGadget.lean`: `RoughSeam.graph`, `IsMergeXX.witnessed`, `surface_threshold_surgery`). Splits and smooth merge done (2026-12-09, `SeamSplitGadget.lean`, `SmoothSeamGadget.lean`: `Graph.witnessedSplit`, `SmoothSeam.model`, `IsSurgeryGadget`, `IsSurgeryCNOT`, `surface_threshold_surgery_split`, `surface_threshold_clifford` with no factory hypothesis when `nT = 0`; scope restriction `docs/paper-gaps/dklp_surgery_seams.tex`). Merged-patch memory discharged (2026-12-09, `MergedPatchMemory.lean`: `IsMergedPatchMemory.witnessed`, `ScaledDecodingGadget`, `surface_threshold_surgery_merged`); Pauli-frame form of memory, preparation and readout derived (`SurgeryFrameGadgets.lean`); the two smooth-merge models related through their ambiguity events, with the tie `SeamReadout.exists_tie` showing that neither failure event implies the other (`MergeZZRelation.lean`). Growth steps as gadgets (2026-12-09, `PlanarGrowthGadget.lean`: `surface_threshold_surgery_growth`). Standard circuits (2026-12-09, `SurgeryFrameStandard.lean`): `GadgetKind` (memory, `prepZ`, `prepX`, `readZ`, `readX`, `cnot`), `StdCircuit` (gadget kinds, regions and discrepancy bits only), `StdCircuit.toCircuit` (injection and record flip fixed by the kind: `toCircuit_inject`, `toCircuit_flip`; the memory, preparation and readout injections are the ones derived in `SurgeryFrameGadgets`: `mem_decoded`, `prepZ_decoded'`, `prepX_decoded'`, `readZ_decoded'`, `readX_decoded'`), `surface_threshold_standard` (no injection data, no soundness, no factory hypothesis). Open: the split frame injections (the CNOT kind uses `cnotInject`, whose split bits are still defined, not derived from a decoded-outcome identity for splits), the rotation (no fault model), injection and round soundness (inside `IsFactorySlot`, when magic states are used), `Computation.sound` (no surface-code computation is constructed), and the windowed memory of unit 8 (its toric bound `prob_winding_slab_le_canonical` is proved but not fed into `surface_threshold`) |

Remark: the general `e`-segment boundary count of §3.2 (`e − 1` qubits) is a small extension
of `BoundedSurfaceCodes.Cellulation.numLogical_add` and can be done independently (S).

## Comparison with the merged whole-computation threshold

`FT/SurfaceFactory.lean`: `surface_threshold` (with `surface_threshold_of_lt`, threshold
`thresholdRate Δ c_inj = min((2eΔ)⁻², (80e)⁻², 1/(244 c_inj))`) is a composition theorem.
For a computation with at most `N` steps under local stochastic noise of rate `p`, it gives a
code distance `d ≤ a log(N/ε) + b` with failure at most `ε`, **provided** each gadget comes with
a `Witnessed` bad family whose enumerator is at most `uniformBound c Δ p d`, each factory slot
satisfies `IsFactorySlot`, and the computation satisfies `Computation.sound`. Witnesses are
proved only for planar phenomenological memory (`Δ = 52`, threshold about `1.24 × 10⁻⁵`), the
`Z̄Z̄` merge (`Δ = 10`) and circuit-level toric memory (`Δ = 115200`, about `2.5 × 10⁻¹²`);
those memory experiments start from a known state and end with a perfect logical readout.

The DKLP target differs as follows.

- It proves a threshold for a decoder, not a composition rule: the failure event of
  minimum-weight decoding is bounded directly, with no hypothesis about witnesses or soundness.
- Its bound uses homology and the path structure of the witness (one self-avoiding polygon),
  not lattice animals, so the constants are `p, q < 0.0101` (3D) and `p < 0.0286` (2D), about
  30 times the library's toric cluster bound (`3.4 × 10⁻⁴`) and about 800 times the planar
  memory witness used by `surface_threshold`.
- It handles independent rates `p ≠ q` with log-odds weights and gives the anisotropic region.
- It removes the perfect final round (unit 7) and gives a memory of unbounded duration by
  overlapping recovery (unit 8), which the merged theorem does not have. Unit 8: consistency
  of the committed corrections, the per-window bound, and a logical failure bound of the
  windowed decoder (cluster route, fraction `1/6`, threshold `(2eΔ)^{-6}`, `(20e)^{-6}` on the
  toric spacetime lattice) are proved, under the schedule hypotheses `ClusterSchedule`, with
  unit costs and one rate; a concrete toric slab schedule and minimum window decoders are
  constructed (`ToricSlabSchedule`), giving a failure bound linear in the number of windows.
- At circuit level it gives DKLP's hook analysis with a rate near `1.7 × 10⁻⁴` instead of
  `10⁻¹²`. Proved so far: `7.2 × 10⁻⁵` for the sector-wise minimum-location decoder of the
  concrete extraction circuit, one rate for all locations (`sectorFailureMass_le_path`); a
  cost-weighted decoder with typed rates and the proved typed degrees `6/44/2/8`
  (`sectorFailureMass_le_hardware_linear`: `6p_p + 44p_CNOT + 2p_m + 8p_s < 1/240`), for the
  library's circuit model, not DKLP's.
- It does not replace the merged theorem: unit 14 uses the new bounds to discharge its
  `Witnessed` hypotheses for gadgets with a structural description (`surface_threshold_gadgets`:
  memories, transversal CNOT, decoding-graph gadgets, the `Z̄Z̄` merge); the soundness of the
  computation, the factory slots (when magic states are consumed) and the rotation remain
  hypotheses. Both merges, both splits and the lattice-surgery CNOT are discharged from seam
  readout models (`surface_threshold_surgery`, `surface_threshold_surgery_split`); for Clifford
  computations no factory hypothesis remains (`surface_threshold_clifford`).
