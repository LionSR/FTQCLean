# Coverage of the Lukin-group transversal fault-tolerance papers

**Status.** This is the working ledger for formalizing the theory in the Harvard/QuEra papers on transversal algorithmic fault tolerance, homomorphic and product-code logic, and the logical-processor experiments.

The audit of 2026-12-08 ran against FTQCLean revision `187416efbadc72b5a23f081c317a031438efc697`. It compared every definition, lemma, theorem and named construction in the theory parts of the sources (main text, Methods and Supplementary Information) with the library. A **done** status was given only after reading the Lean statement.

Sources are mirrored in `References/arXiv/<id>/`, which holds `src.tar` and the extracted `src/`. That directory is git-ignored.

Status values:

- **done**: the declaration is named and its statement matches.
- **restricted**: the declaration covers a stated special case, or takes a hypothesis the source proves.
- **open**: not covered.
- **excluded**: experimental data, numerics, hardware or compilation heuristics. The reason is given.

## Versions read

Primary sources:

| Id | Version read | Title, authors |
|---|---|---|
| 2406.17653 | v2 (revised 4 Aug 2025) | *Low-overhead transversal fault tolerance for universal quantum computation* (v1 title: *Algorithmic fault tolerance for fast quantum computing*). Zhou, Zhao, Cain, Bluvstein, Maskara, Duckering, Hu, Wang, Kubica, Lukin |
| 2403.03272 | v2 (revised 7 Apr 2025) | *Correlated decoding of logical algorithms with transversal gates*. Cain, Zhao, Zhou, Meister, Bonilla Ataides, Jaffe, Bluvstein, Lukin |
| 2308.08648 | v1 | *Constant-overhead fault-tolerant quantum computation with reconfigurable atom arrays*. Xu, Bonilla Ataides, Pattison, Raveendran, Bluvstein, Wurtz, Vasić, Lukin, Jiang, Zhou |
| 2407.18490 | v1 | *Fast and parallelizable logical computation with homological product codes*. Xu, Zhou, Zheng, Bluvstein, Bonilla Ataides, Lukin, Jiang |
| 2312.03982 | v1 (Nature 626, 2024) | *Logical quantum processor based on reconfigurable atom arrays*. Bluvstein, Evered, Geim, Li, Zhou, Manovitz, Ebadi, Cain, Kalinowski, Hangleiter, Bonilla Ataides, Maskara, Cong, Gao, Sales Rodriguez, Karolyshyn, Semeghini, Gullans, Greiner, Vuletić, Lukin |

Follow-ups, each read for its theorem environments only:

| Id | Version read | Title |
|---|---|---|
| 2412.15165 | v1 | Experimental demonstration of logical magic state distillation (Sales Rodriguez et al.) |
| 2505.13587 | v2 | Fast correlated decoding of transversal logical algorithms (Cain et al.) |
| 2404.19005 | v2 | Fault-tolerant compiling of classically hard IQP circuits on hypercubes |
| 2506.20661 | v1 | Architectural mechanisms of a universal fault-tolerant quantum computer (Bluvstein et al.). No theorems |
| 2508.10714 | v2 | Magic tricycles |
| 2510.06159 | v1 | Batched high-rate logical operations for quantum LDPC codes |
| 2601.20927 | v1 | Entangling logical qubits without physical operations (phantom codes) |
| 2610.10731 | v1 | Single-shot magic state factories for quantum LDPC codes |
| 2610.06749 | v1 | Efficient logic with ultra-high-rate codes |
| 2505.15907 | v1 | Resource analysis. Numerics only |
| 2502.09542 | v2 | Constant-overhead Bell-pair distillation. No theorem environments |
| 2408.15936 | v1 | Fast quantum interconnects and constant-rate entanglement distillation |

The following were found in the author listing but not read: 2610.06828, 2610.03605, 2604.08358, 2509.11370, 2601.21472, 2505.21621, 2502.20558 and 2105.13501. They cover cultivation cost, distillation simulation, neural decoders, benchmarking, blind computation, qubit loss and Rydberg hardware.

## Summary

The tables below have 100 rows: **done** 44, **restricted** 26, **open** 18, **excluded** 12. Excluded rows group the numerical and experimental results of each paper.

The library already has the counting core of the algorithmic fault-tolerance theorem in `FTQCLean/FT/AFT.lean`. `AFT.zhou_si_theorem_10` reproduces the printed bound `C (p/p₀)^{d/2t}` with the constants of 2406.17653 SI Theorem 10. However, the transversal distance property `d ≤ t·|f|` for logical fault sets enters as the assumed field `AFTModel.dist_spread`.

The only full instance is the surface-code memory (`surfaceCode_zhou_theorem_10`), where `t = 1` and the property is proved.

Units 11–14 add, for non-adaptive circuits in the affine record model, the frame variables, the Λ consistency step and the total-variation conclusion (`AFT.RecordModel.tvDist_le_zhou`). `dist_spread` is proved for one Pauli sector of transversal CNOT circuits on any CSS code (`AFT.SectorCircuit.dist_spread`, `t = 1`), with a surface-code instance (`AFT.surfaceSector_tvDist_le`). For circuits of `TransversalCSSLayer`s without `H` the block matrices of both sectors are derived from the layers (`AFT.CNOTCircuit`, `FT/AFTCNOTLayer.lean`), giving the surface-code bound for `p ≤ 3.8·10⁻⁸` with `p₀ = (1728e)^{−2}`. The stages of the decoder are composed by a union bound (`AFT.tvDist_commit_le`, `FT/AFTStages.lean`); with stage `j` decoded on the record model of the circuit truncated at stage `j`, the per-stage bounds are those of SI Theorem 10, giving the `N`-stage bound `(N + 1)·|faults|/(4ecr)·(p/p₀)^{⌈d/t⌉/2}` (`AFT.RecordModel.tvDist_commit_le_zhou`, `FT/AFTStageModels.lean`). The affine record model is derived from the stabilizer simulation, and hence from the Born rule, for every non-adaptive circuit of Clifford gates, Pauli measurements and Pauli faults started in a stabilizer state (`AFT.FOp.exists_probR_eq_frameLaw`, `AFT.FOp.StabLaw.tvDist_born_le_zhou`, `FT/AFTStabRecord.lean`). Fold-transversal `H` and `S` on the surface code are formalized modulo phases (`FT/AFTFold.lean`). A transversal CNOT circuit is written out as a labelled stabilizer circuit with ideal syndrome rounds, single-qubit faults and pivot readout errors (`AFT.CNOTCircuit.ops`, `FT/AFTCNOTBorn.lean`); its detectors are deterministic for a CSS code (`AFT.CNOTCircuit.detOK`, `FT/AFTCNOTDet.lean`), and its decoding problem is block diagonal with those of the two sectors. This gives SI Theorem 10 for the Born-rule output distributions of the circuit with no record-model hypothesis (`AFT.CNOTCircuit.tvDist_born_le`), and on `surfaceCode m` the bound `|faults|/(72e)·(p/p₀)^{(m+1)/2}` for `p ≤ 3.8·10⁻⁸` (`AFT.CNOTCircuit.surface_tvDist_born_le`, `FT/AFTCNOTBornTV.lean`). The physical record law is not that of the sector model (the final outcomes are random in a coset and the physical frame is larger); the identification is at the level of detectors, fault flips, outputs and frame logicals. Pauli faults of one time step correlated across blocks are added as mechanisms of the same circuit (`AFT.CNOTCircuit.CorrFaults`, `FT/AFTCNOTCorrFaults.lean`): the enlarged circuit has the same gates and measurements (`AFT.LOp.SameSkel`, `FT/AFTSkeleton.lean`), so the detectors stay deterministic, and the distance property on qubit positions (`AFT.SectorCircuit.dist_le_card_of_dataQubits`) keeps `t = 1`. For the `15` two-qubit Pauli faults after every CNOT pair (`AFT.CNOTCircuit.gateFaults`, `FT/AFTCNOTGateFaults.lean`) this gives SI Theorem 10 in Born-rule form with `p₀ = zhouThreshold (max c 3 (4c)) (9r+2)` (`AFT.CNOTCircuit.tvDist_born_le_gate`) and on `surfaceCode m` the bound `|faults|/(1216e)·(p/p₀)^{(m+1)/2}`, `p₀ = (29184e)^{−2}`, for `p ≤ 1.3·10⁻¹⁰` (`AFT.CNOTCircuit.surface_tvDist_born_le_gate`). The readout faults are true measurement errors: a block `Q, P, Q` with `Q` anticommuting with `P` flips the recorded outcome only (`AFT.FOp.simP_measFlip`, `FT/AFTMeasFlip.lean`). The staged decoder is composed for the Born-rule laws of any non-adaptive stabilizer circuit, with stage models the restrictions of the derived record model (`AFT.FOp.StabLaw.tvDist_commit_born_le_zhou`, `FT/AFTStabStages.lean`); for transversal CNOT circuits, whose logical measurements are all in the last round, this gives the staged bound with gate faults and on `surfaceCode m` the bound `(N + 1)·|faults|/(1216e)·(p/p₀)^{(m+1)/2}` (`AFT.CNOTCircuit.surface_tvDist_commit_born_le_gate`, `FT/AFTCNOTStages.lean`). Fold-transversal `S` and transversal `H` are written as gate layers with their carried operators (`AFT.apply_foldSGates`, `AFT.apply_hLayerGates`, `FT/AFTFoldGates.lean`). Circuits whose layers mix the two sectors are joint-frame circuits on a fold-symmetric CSS code: one sector circuit on the virtual blocks `(b, false)` (`X` errors) and `(b, true)` (`Z` errors composed with the fold), with each layer given by its gates and its virtual block matrix (`AFT.JointCircuit`, `FT/AFTJoint.lean`). The distance property holds with `t = 1` in virtual coordinates and `d ≤ 2·|f|` in qubit positions (`JointCircuit.dist_spread`, `dist_spread_two`); the detectors are deterministic when the code satisfies the fold-CSS condition, the layer matrices square to `1`, and each layer maps products of checks to products of checks with sign `+1` (`JointCircuit.detOK`, carried-check lemma `JointCircuit.apply_checkOp`, `FT/AFTJointDet.lean`). Under these layer hypotheses SI Theorem 10 holds in Born-rule form, and on `surfaceCode m` with layers of weight `≤ 2` the bound is `|faults|/(72e)·(p/p₀)^{(m+1)/2}` for `p ≤ 3.8·10⁻⁸` (`JointCircuit.surface_tvDist_born_le`, `FT/AFTJointSurface.lean`). Gate lists for fold `H` and fold `S` discharging the layer hypotheses are not formalized; fold `S` as `S` on every fixed point (`AFT.foldSGates`) gives sign `−1` on some surface-code `X` checks (`docs/paper-gaps/zhou_aft_frame_model.tex`).

Not yet formalized:

- the frame count `n − r_Z` per block, gate faults of the CNOT layers as separate mechanisms, and the staged (committed-readout) bound for the derived record model of a CNOT circuit
- adaptive feed-forward and magic-state inputs
- `dist_spread` for transversal H, S and fold gates (the joint two-sector decoding problem), and with circuit-level syndrome extraction

## Errors and imprecisions found by the audit

| Place | Printed | Correct | Library | Note |
|---|---|---|---|---|
| 2312.03982, Methods (CCZ error propagation) | `X⊗I⊗I ↦ ¼(XII + XZI + XIZ − XZZ)` and `CZ = ¼[II + ZI + IZ − ZZ]` | coefficient `½` in both: `CZ = ½(II + ZI + IZ − ZZ)`, and `CCZ (XII) CCZ = X ⊗ CZ` | `Clifford.cz_eq_pauli_sum`, `Clifford.ccz_conj_X_eq_pauli_sum`; the printed `¼` is refuted by `Clifford.ccz_conj_X_ne_quarter` | `docs/paper-gaps/bluvstein_ccz_coefficient.tex` |
| 2403.03272, §III.A (integer program) | constraint `Σ_{I(C_i)} E_j − 2K_i = ½(1+C_i)`, with `C_i = +1` meaning an even number of errors | right-hand side `½(1−C_i) = σ_i` | `DistProblem.IPFeasible`, `DistProblem.exists_ipFeasible_iff` | `docs/paper-gaps/cain_mle_constraint_sign.tex` |
| 2406.17653 SI Lemma *trivial action*, Case 2 | a cluster of weight `< d/t` connected to an initialization boundary has logical action in the span of the frame-logical images `P(g_l)` | holds when each code block's initialization fixes a full logical basis (Pauli inputs) and the circuit is Clifford. For general CSS LDPC codes no argument is given that the boundary-truncated action is a frame logical | `AFT.SectorCircuit.dist_spread` (one sector, transversal CNOT layers) | `docs/paper-gaps/zhou_aft_boundary_cluster.tex` |
| 2406.17653 SI Thm 10, decoding with feed-forward | union bound over clusters of the shot-dependent graph `Ξ|_j`, conclusion "logical error probability" | the noise must be independent of the logical randomness, the union bound must run over the graph of the realized branch, and the conclusion is a total-variation bound between the ideal and the noisy output distributions with an abort symbol. None of this is stated | `AFT.RecordModel.tvDist_le_zhou` (non-adaptive) | `docs/paper-gaps/zhou_aft_adaptivity.tex` |
| 2406.17653 SI, property 1 of the consistency step | any two repairs consistent with the syndrome differ by frame-logical variables | needs every logical degree of freedom of the realized circuit to be either measured deterministically or randomized by an initialization. This is an extra assumption on the circuit | `RecordModel.exists_frameLogical_iff` (automatic for non-adaptive circuits) | as above |
| 2406.17653 SI Thm 10, exponent | `(p/p₀)^{d/2t}` | `(p/p₀)^{⌈d/t⌉/2}`; the cluster weight is an integer `≥ ⌈d/t⌉`. The printed bound is weaker and follows from it | `AFT.effDist`, `AFT.zhou_si_theorem_10_nat` | local fix, no note needed |
| 2406.17653 main text, patch growth and single-shot codes | the distance `d₁` of the grown patch replaces `d` | asserted, no proof | — | heuristic |
| 2406.17653 Methods, multi-stage distillation | protection is additive (`d_in + f`) | a sketch by counterexample, not a theorem | — | heuristic |
| 2308.08648 SI, Prop. (ancilla patch) | "length at most `ker H_Ā`" | dimension of `ker H_Ā`. The proof also does not separate the stabilizer case from the logical case; both are fixable | `HGPSurgery.mem_ker_restrictToSupport_iff` | `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| 2407.18490 Thm (parallel Cliffords) | the gadgets generate the logical Clifford group of a *generic* HGP code in `O(k^{3/4})` cycles | the H-SWAP and CZ-S gadgets need `H₁ = H₂` (symmetric HGP). The proof is a constructive sketch with `m = Θ(k^{1/4})`, and the depth count is not proved | — | to write: `xu_hgp_clifford_generation.tex` |
| 2407.18490 Prop. (puncture–augment homomorphism) | `Hγ₁ = H^S = γ₀ H^{S,+H₀}` | assumes `H` has full row rank `n − k`. The same holds for the canonical HGP logical basis (full-rank `H₁`, `H₂`) | `mul_punctureIncl_eq` (any `H`), `card_canonical_eq_numLogical_hgp` | `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| 2403.03272 HUF complexity | `O(M⁴)`, improved to `O(M³ log M)` | a worst-case count of Gaussian eliminations. The improvement assumes incremental elimination and is not proved | — | excluded |

### What is rigorous, what is heuristic

**2406.17653, SI Theorems 10 and 11.**

Rigorous, with one exception: the bound on connected sets `N ≤ (ve)^{s−1}` is formalized as `card_connectedFinset_le`, and all of the following are correct:

- the counting of connected fault clusters;
- the minimum-weight half-weight argument (a decoder output `e` with `e + f` a nontrivial closed cycle forces `|e ∩ C| ≥ ⌈|C|/2⌉` on a connected component `C`);
- the transversal spreading lemma (`|supp P(f)| ≤ t|f|` per block);
- the constants `v ≤ 48cr` and `1/(1 − 11/12) = 12`.

The exception is the step that a cluster of weight below `d/t` acts trivially. It is rigorous for clusters not touching an initialization boundary (Case 1). It is asserted for those touching one (Case 2).

The heuristic or incomplete parts are:

- Case 2 above.
- The adaptive union bound.
- The treatment of magic inputs: they are taken as perfectly encoded with known stabilizers and with noise only through the local stochastic model.
- The extension to circuit-level noise and patch growth.

**Strongest rigorous statement.** The circuit must:

- be non-adaptive;
- consist of transversal CSS Clifford layers;
- be built on CSS codes with distance `d` and check degree `c`;
- have Pauli-basis initialization and measurement;
- have deterministic logical parities.

For such a circuit, minimum-weight decoding of the detector model gives

    Pr[some deterministic logical parity is decoded wrongly] ≤ C (p/p₀)^{⌈d/t⌉/2}

for `p < p₀`, with the constants of SI Thm 10. For stabilizer circuits this gives, through the affine description of the outcome distribution, a total-variation bound of the same form. Adaptive circuits and `|T⟩` inputs need an additional coupling argument that is not in the paper.

**2505.13587.** The paper redoes the argument for the surface code with matching on a decoding subgraph. The "reliable product" basis (Lemma *complete basis of measurements*) is linear algebra over `F₂` and is rigorous. Lemmas *reliable initialization* and *completeness of the subgraph* are rigorous for Clifford circuits. Lemma *matchable decoding subgraph* is a surface-code argument and is stated without a full proof. The final union bound is correct.

**2308.08648 and 2407.18490.** The proofs are rigorous apart from the theorems they cite:

- the single-shot threshold (Quintavalle et al., Thm 2);
- local stochasticity of circuit noise (Pattison et al., Thm 5.4);
- Campbell's soundness theorem.

The exceptions are the loose ancilla-patch proof and the overstated parallel-Clifford theorem listed above.

**2403.03272.** Theoretical content consists of definitions (the decoding hypergraph and the integer-program form of minimum-weight decoding) and one Pauli identity. Every threshold and logical-error figure is numerical.

## 2406.17653 (Zhou et al.), main text, Methods, SI

| Item | Content | Status | Library / reason |
|---|---|---|---|
| Def. ideal logical circuit | `|0⟩`, `I,Z,H,S,CNOT`, `Z` measurement, Clifford feed-forward, `|T⟩` inputs | open | `Circuit/Dem.lean` `FlatCircuit` is non-adaptive and has no logical layer |
| Def. local stochastic data–syndrome noise | `Pr[F ⊆ fault set] ≤ p^{|F|}` | done | `IsLocalStochastic` (`FT/Counting/Peierls.lean`) |
| Def. transversal realization, partition size `t` | blocks of `n` qubits; gates act on qubit `i` of each block | restricted | `AFT.TransversalCSSLayer` has identity, H and disjoint pairwise CNOT, but no S or CZ. `card_blockSupport_toPauliAutList_le` gives at most `2^r` blocks. Without H, the action on the `X` and `Z` parts is by the block matrices `TransversalCSSLayer.xMat`, `zMat = xMatᵀ` of row and column weight `≤ 2` (`blockX_toPauliAutList`, `blockZ_toPauliAutList`, `xMat_rowWeightLe`, `FT/AFTCNOTLayer.lean`) |
| Def. surface-code transversal realization | unrotated, `n = d² + (d−1)²`, `t = 2`, H with reflection, fold-transversal S | restricted | `FT/AFTFold.lean`, modulo phases: `AFT.foldH`, `AFT.foldS` with the reflection `AFT.hgpFold` of any symmetric hypergraph product preserve the stabilizer, its normalizer and the symplectic form (`foldH_mem_stabilizer`, `foldS_mem_normalizer`, `sympForm_foldS`); on `surfaceCode m` they act as logical H and S (`surface_foldH_logical`, `surface_foldS_logical`); spread `1` and `2` (`card_pairSupport_foldH`, `card_pairSupport_foldS_le`). As gate layers: fold `S` as `S` and `CZ` gates carries `(x, z) ↦ foldS σ (x, z)` (`AFT.apply_foldSGates`), transversal `H` exchanges `x` and `z` and fold `H` is it followed by relabelling by `σ` (`AFT.apply_hLayerGates`, `FT/AFTFoldGates.lean`). Circuits of such layers as joint-frame circuits, with the layer action, its square and the sign of carried checks as hypotheses: `AFT.JointCircuit` (`FT/AFTJoint.lean`, `FT/AFTJointDet.lean`, `FT/AFTJointSurface.lean`). Hilbert-space action and phases not proved |
| Detector construction per gate | CNOT 3-body detectors `S(i,r−1,X)S(j,r−1,X)S(i,r,X)`, S-gate detectors | restricted | `TransversalCNOTDem.detectors`, `TransversalCNOTDem.detectors_isDeterministic` (`Circuit/TransversalCNOTDem.lean`): CNOT detectors for any two CSS blocks, with syndrome extraction by ideal Pauli product measurements; S-gate detectors absent |
| Lemma *transversal* | `|supp P(f)| ≤ t|f|` per block | restricted | `weight_toPauliAutList_le`, `spatialSupport_toPauliAutList` for CSS layers; fold gates: `card_pairSupport_foldS_le` (`t = 2`, modulo phases) |
| Frame variables `g_s`, `g_l`; matrix Λ | `|G| = n − r_Z` per block | restricted | `AFT.RecordModel`, `RecordModel.frameLogical` (`FT/AFTFrame.lean`). The affine form `Pr[v | e] = Pr_g[r₀ + R g + A e = v]` with `g` uniform is derived from the stabilizer simulation for every non-adaptive circuit of Clifford gates, Hermitian Pauli measurements and Pauli faults started in a stabilizer state (`AFT.FOp.exists_probR_eq_frameLaw`, `StabLaw.recordModel`, `FT/AFTStabRecord.lean`), and equals the Born-rule probability (`FOp.born_eq_probR`, via `StabCircuit.sim_spec`). Each random measurement gives one frame variable; the count `n − r_Z` per block is not proved. For transversal CNOT circuits the derived model and the sector models `SectorCircuit.recordModel` have the same detectors, fault flips, outputs and frame logicals (`CNOTCircuit.lflip_ops`, `lflip_frame`, `isLogical_sector`, `FT/AFTCNOTBorn.lean`); the record laws differ (`docs/paper-gaps/zhou_aft_frame_model.tex`) |
| Lemma *frame_trivial* | frame variables do not change the output distribution | restricted | `RecordModel.frameLaw_ideal_add`, `frame_trivial`, `frameLaw_correctedObs_eq_ideal` (`FT/AFTFrame.lean`), in the affine record model, which holds for non-adaptive stabilizer circuits (`FT/AFTStabRecord.lean`) |
| Def. decoding strategy | partial minimum-weight decoding, then solve `(Λ g_l)_{1..j−1} = …` | restricted | `AFT.commit`, `commit_succ_agree` (`FT/AFTConsistency.lean`); union bound over `N` stages `AFT.sum_commit_bad_le` (`FT/AFTStages.lean`); stage `j` as the decoded output of the record model of the circuit truncated at stage `j`: `RecordModel.IsTruncation`, `RecordModel.stageOut` (`FT/AFTStageModels.lean`); for the Born-rule laws of a non-adaptive stabilizer circuit with restricted stage models: `RecordModel.restrict`, `FOp.StabLaw.tvDist_commit_born_le_zhou` (`FT/AFTStabStages.lean`); non-adaptive circuits (`docs/paper-gaps/zhou_aft_adaptivity.tex`) |
| Corrected observable `L_c = L(z) ⊕ F(κ) ⊕ F(λ)` | — | restricted | `RecordModel.correctedObs`, `RecordModel.decodedOut` (`FT/AFTFrame.lean`, `FT/AFTCircuit.lean`), in the affine record model |
| Lemma *trivial_action* Case 1 | cluster `< d/t` away from initialization acts trivially | restricted | `AFT.SectorCircuit.dist_spread` (`FT/AFTTransversalSpread.lean`): `d ≤ 1·|f|` for every logical fault configuration of one Pauli sector of a non-adaptive circuit of transversal layers given by arbitrary block matrices (CNOT layers among them) on any CSS code; the bound `d ≤ |Q|` for the qubit positions `Q` a logical configuration touches (`AFT.SectorCircuit.dist_le_card_of_dataQubits`) gives `t = 1` also for faults correlated across blocks and for CNOT gate faults (`AFT.CNOTCircuit.CorrFaults.dist_spread`, `FT/AFTCNOTCorrFaults.lean`); ideal syndrome extraction (`docs/paper-gaps/zhou_aft_boundary_cluster.tex`); for layers mixing the two sectors (fold `H`, fold `S`) on a fold-symmetric CSS code, `t = 1` in virtual coordinates and `d ≤ 2·|f|` in qubit positions: `AFT.JointCircuit.dist_spread`, `dist_spread_two` (`FT/AFTJoint.lean`) |
| Lemma *trivial_action* Case 2 | cluster touching initialization | restricted | covered by `AFT.SectorCircuit.dist_spread` in the same scope: on blocks initialized in the other basis the reliable parities see no frame operator |
| Lemma *logical_error_weight* | consistency and ideal conditional distribution | restricted | `AFT.commit_spec`, `commit_eq_some_of_forall` (`FT/AFTConsistency.lean`), `RecordModel.tvDist_noisyDist_le` (`FT/AFTCircuit.lean`); composed over `N` stages with an abort symbol: `AFT.tvDist_commit_le`, `tvDist_commit_le_uniform` (`FT/AFTStages.lean`); a stage without logical failure of its truncated record model is correct up to a frame image (`RecordModel.IsTruncation.agreeBelow_decodedOut`, `sum_stageBad_le`, `FT/AFTStageModels.lean`); non-adaptive |
| Counting lemma `N_v(s,α) ≤ (ve)^{s−1}` | — | done | `card_connectedFinset_le` (`ForMathlib/Combinatorics/ConnectedSetCount.lean`) |
| Half-weight lemma for minimum-weight decoding | `|e| ≥ ⌈s/2⌉` on a failing cluster | done | `exists_halfFaulty_cluster_of_fail` (`FT/AFT.lean`) |
| SI Thm 10 | `p < (121/144)p₀ ⇒ P_err ≤ C (p/p₀)^{d/2t}`, `p₀ = (96ecr)^{−2}` | restricted | `AFT.zhou_si_theorem_10` and `zhou_si_theorem_10_nat`: exact constants, with `hspread` (distance property) and `hdeg` as hypotheses, failure probability of one decoding problem. TVD form for non-adaptive circuits in the affine record model, exponent `⌈d/t⌉/2`: `AFT.RecordModel.tvDist_le_zhou` (`FT/AFTCircuit.lean`); with the distance property and the degree proved for one sector of transversal CNOT circuits: `AFT.SectorCircuit.tvDist_le_zhou` (`FT/AFTTransversalSpread.lean`). For the Born-rule output distributions of a non-adaptive stabilizer circuit: `AFT.FOp.StabLaw.tvDist_born_le_zhou` (`FT/AFTStabRecord.lean`); for transversal CNOT circuits on a CSS code with the detectors proved deterministic and the distance property and degree proved, single-qubit faults and pivot readout errors: `AFT.CNOTCircuit.tvDist_born_le` (`FT/AFTCNOTBornTV.lean`); with Pauli faults correlated across blocks at one qubit position (`AFT.CNOTCircuit.CorrFaults.tvDist_born_le`, degree `(r+2+rK)·max c 3 (2wc)`, `FT/AFTCNOTCorrFaults.lean`) and with the two-qubit faults of every CNOT gate (`AFT.CNOTCircuit.tvDist_born_le_gate`, `FT/AFTCNOTGateFaults.lean`). Composed over the `N + 1` decoding stages with the per-stage bounds derived from the truncated record models, constant `(N + 1)·|faults|/(4ecr)`: `AFT.RecordModel.tvDist_commit_le_zhou` (`FT/AFTStageModels.lean`); for the Born-rule laws of a non-adaptive stabilizer circuit: `AFT.FOp.StabLaw.tvDist_commit_born_le_zhou` (`FT/AFTStabStages.lean`); for transversal CNOT circuits with gate faults: `AFT.CNOTCircuit.tvDist_commit_born_le_gate` (`FT/AFTCNOTStages.lean`) |
| SI Thm 11 (surface code) | `p₀ = (1536e)^{−2}`, exponent `d/4` | restricted | `AFT.zhou_si_theorem_11`, `zhouThreshold_four_four`: same hypotheses. `surfaceCode_zhou_theorem_10` is the memory instance with `t = 1` and the property proved (`faultMinWt_surfaceCodeAFTDem`, `degree_surfaceCodeAFTDem_le`). `AFT.surfaceSector_tvDist_le` is the TVD instance for one sector of a transversal circuit on `surfaceCode m` with `t = 1`, `d = m + 1`, layers of row and column weight `≤ a`, `p₀ = zhouThreshold (a+1) (4+a)`. For transversal CNOT circuits (`a = 2`, both sectors, layers derived from `TransversalCSSLayer`s): `AFT.CNOTCircuit.surface_xSector_tvDist_le`, `surface_zSector_tvDist_le`, `p₀ = zhouThreshold 3 6 = (1728e)^{−2}`, constant `|faults|/(72e)`; numeric form for `p ≤ 3.8·10⁻⁸`: `surface_tvDist_le_numeric`, `lt_zhouThreshold_three_six` (`FT/AFTCNOTLayer.lean`); the same bound for the Born-rule output distributions of the physical circuit, both sectors, with explicit readout pivots: `AFT.CNOTCircuit.surface_tvDist_born_le` (`FT/AFTCNOTBornTV.lean`); with two-qubit CNOT gate faults, `p₀ = zhouThreshold 8 38 = (29184e)^{−2}`, constant `|faults|/(1216e)`, `p ≤ 1.3·10⁻¹⁰`: `AFT.CNOTCircuit.surface_tvDist_born_le_gate` (`FT/AFTCNOTGateFaults.lean`); staged form with `N + 1` stages and constant `(N + 1)·|faults|/(1216e)`: `AFT.CNOTCircuit.surface_tvDist_commit_born_le_gate` (`FT/AFTCNOTStages.lean`); for joint-frame circuits with fold layers, constant `|faults|/(72e)`, `p ≤ 3.8·10⁻⁸`, with the layer hypotheses: `AFT.JointCircuit.surface_tvDist_born_le` (`FT/AFTJointSurface.lean`) |
| Asymptotic suppression | `P_err → 0` as `d → ∞` | restricted | `AFT.tendsto_zero`, `surfaceCode_aft_tendsto_zero` (memory) |
| Steane S-factory formula | `P_out = (7P³(1−P)⁴ + P⁷)/P_ps` | done | `Steane713.yLogicalErrProb_eq`, `yAcceptProb_eq`, `yLogicalErrProb_le` (`FT/SteaneYDistillation.lean`) |
| Patch growth with single-shot codes | `d₁` replaces `d` | open | heuristic, see above |
| Multi-stage distillation additivity | — | excluded | heuristic sketch |
| 15-to-1 factory in Methods | — | done | the 15-to-1 recursion in `Codes/Quantum/MagicFactories.lean` covers the cited code-level content |
| Decoder complexity (BPOSD, HUF, MWPF) | — | excluded | numerics |
| Thresholds `≳ 0.85%`, resource estimates | — | excluded | numerics |

## 2403.03272 (Cain et al.)

| Item | Content | Status | Library / reason |
|---|---|---|---|
| Decoding hypergraph | checks are products of consecutive stabilizer measurements through gates | restricted | `Circuit/Dem.lean` `dem` and `diffDetectors` build the detector model of a flat circuit. `TransversalCNOTDem.hypergraph` is the SE–SE–CNOT–SE instance for any CSS code, with readout errors and single-qubit data errors at three slices only; `mem_hyperedge_data_X_control` gives the copied-error hyperedges |
| Irreducible weight-3 hyperedge | a measurement error next to a CNOT flips three checks | restricted | `TransversalCNOTDem.hyperedge_readout_control_Z`, `order_readout_control_Z`, `hyperedge_readout_target_X`: the hyperedge is exactly the three detectors. Irreducibility into lower-order hyperedges is not proved; ideal syndrome extraction |
| Minimum-weight decoding as an integer program | `max Σ log p_j E_j + log(1−p_j)(1−E_j)` with `Σ_{I(C_i)} E_j − 2K_i = ½(1+C_i)` | done | `DistProblem.IPFeasible`, `exists_ipFeasible_iff`, `ipObjective_eq_log`, `IsIPOptimal`, `isIPOptimal_const_iff`, `isMinWeight_of_isIPOptimal` (`FT/Decoding/IntegerProgram.lean`); right-hand side corrected to `σ_i` (erratum above) |
| HUF satisfaction check | cluster valid iff an `F₂` system is solvable | done | `DistProblem.IsSatisfiable`, `isSatisfiable_iff_exists_mulVec`, `isSatisfiable_iff_forall_vecMul_eq_zero`, `mulVec_sum_eq_of_isSatisfiable` (`FT/Decoding/IntegerProgram.lean`) |
| HUF complexity `O(M⁴)` / `O(M³ log M)` | — | excluded | algorithmic count, not proved |
| Weights `w = log(p/(1−p)) r^ε` | — | excluded | heuristic reweighting |
| CCZ propagation `X⊗I⊗I ↦ X⊗CZ` | — | done | `Clifford.ccz_conj_X`, `Clifford.ccz_conj_X_eq_pauli_sum` (`Clifford/CCZPropagation.lean`) |
| Transversal CCZ between three `[[15,7,3]]` codes | — | done | `Codes/Quantum/TransversalCCZ.lean`: `CSSCode.SatisfiesTrilinear`, the QRM15 three-block instance |
| Thresholds 4.9% / 10.1%, 0.56% / 0.87%; fit `P_L = 32 C n_r α^{(d+1)/2}` | — | excluded | numerics |

## 2308.08648 (Xu et al.), SI

| Item | Content | Status | Library / reason |
|---|---|---|---|
| Def. circuit-level depolarizing noise | — | open | `FaultModel` in `Circuit/Dem.lean` is per-location but not depolarizing at the circuit level |
| Def. local stochastic syndrome–data noise | — | done | `IsLocalStochastic` |
| Thm (cited, Pattison Thm 5.4): circuit noise is local stochastic at rate `Δ2^{Δ+1} p^{1/(2Δ+2)}` | — | open | cited result |
| Def. reduced weight; Def. confinement | — | done | `FTQC.Greedy.reducedWeight`, `FTQC.Greedy.IsLinearConfined` (`FT/Decoding/Greedy.lean`); confinement uses the plain syndrome weight, local fix in `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| Thm (cited, Quintavalle Thm 2): confinement gives a single-shot threshold | — | restricted | cited result; a probabilistic threshold over repeated noisy rounds, proved by percolation. Adversarial multi-round model with residual errors: `FTQC.MultiRound.residual`, `IsRoundContracting`, `residual_le`; from soundness `checkReducedWeight_residual_le_of_isSound` (`FT/Decoding/MultiRound.lean`). Small-set-flip on hypergraph products of expanders under syndrome noise, in the adversarial form of 1808.03821 §3.2 (`Z` errors, `δ₁ = δ₂ = δ ≥ 0`): residual `(1−16δ)·min(Δ₁,Δ₂)·|r|_red ≤ 4|D|` (`CSSCode.exists_residual_hgp`, `exists_residual_hgp_of_le`, robustness `robust_hgp`, `Stabilizer/SmallSetFlipNoisy.lean`); one-round contraction with `f(a,b) = C b`, `C ≥ 4/((1−16δ) min(Δ₁,Δ₂))`, and the residual bound in every round (`FTQC.MultiRound.isRoundContracting_ssf_hgp`, `reducedWeight_residual_le_ssf_hgp`, `FT/Decoding/SmallSetFlipRounds.lean`). The stochastic threshold is open; scope restriction (adversarial noise, `Z` errors) in `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| Def. local greedy decoder; Lemma: an `(s,c)`-greedy decoder gives `(s,1/c)`-confinement | proof given | done | `FTQC.Greedy.IsLocalGreedyDecoder`, `reducedWeight_le_mul_of_isLocalGreedyDecoder`, `isLinearConfined_of_isLocalGreedyDecoder` |
| Thm: qLDPC codes with greedy decoders are single-shot | — | restricted | with perfect syndromes and adversarial errors of weight `≤ s` per round: `FTQC.MultiRound.reducedWeight_residual_eq_zero_of_isLocalGreedyDecoder` (`FT/Decoding/MultiRound.lean`); noisy syndromes and the stochastic threshold open (cited Quintavalle theorem) |
| Def. HGP `H_Z = (I⊗H_Bᵀ, H_A⊗I)`, `H_X = (H_Aᵀ⊗I, I⊗H_B)` | — | done | `hgpHX`, `hgpHZ`, `CSSCode.hgp`, `numLogical_hgp` (`Stabilizer/HGP.lean`) |
| HGP distance `min(d_A, d_B, d_Aᵀ, d_Bᵀ)` | — | done | `min_minDist_le_distance_hgp`, `xDistance_hgp_le_right` |
| Def. ancilla patch; Prop. `k = 1`, `d = min(|X̄_A|, |Z̄_B|)` | — | done | `HGPSurgery.mem_ker_restrictToSupport_iff` (`ker H_Ā = {0, 𝟏}`), `finrank_ker_restrictToSupport`, `numLogical_ancillaPatch` (`k = 1`), `xDistance_ancillaPatch` (`d_X = m_A`), `zDistance_ancillaPatch` (`d_Z = m_B`, via `card_le_zDistance_of_disjoint`), `distance_ancillaPatch` in `FT/HGPSurgery.lean`; local fix in `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| Def. merged patch; Prop. stabilizers commute and `X̄_C X̄_A ∈ ⟨S_M⟩` | — | done | `HGPSurgery.mergedCode`, `mergedHX_mul_mergedHZ_transpose`, `jointX_mem_mergedCode`, `jointX_mem_mergedCode_restrict` (`FT/HGPSurgery.lean`); logical count `k_M = k_A`: `HGPSurgery.numLogical_mergedCode`, `finrank_ofGenerator_mergedHX`, `finrank_ofGenerator_mergedHZ`, `gaugeZ_hgp_eq` (`FT/HGPSurgeryMerged.lean`) |
| Def. subsystem code, dressed distance | — | done | `Stabilizer/Subsystem.lean` |
| Thm: dressed distance of the merged code `≥ min(d_A, d_B)` | — | done | generic for CSS codes joined along a logical: `HGPSurgery.xPart_dressedDistGE` (row-parity argument), `zPart_dressedDistGE`, `dressedDistGE_surgery`, `min_le_dressedDistance_surgery`; HGP instance `dressedDistGE_hgpSurgery`, `min_le_dressedDistance_hgpSurgery`, `gaugeX_hgp_eq_ofGenerator_mergedHX` (`FT/HGPSurgeryDressed.lean`) |
| Surface-code lattice surgery (comparison) | — | done | `FT/LatticeSurgery*.lean` |
| Parallel teleportation for HGP `(H,H)` with `k₀ = √k` | — | open | an architecture description; its logical content is the PPM action (done) |
| Constant space overhead claim | — | open | depends on the cited threshold theorems |
| Log-depth atom rearrangement, `O(√L)` time, LP-code parameters `k ≈ 0.38 n^{0.85}`, product colouration circuit | — | excluded | hardware and numerics |

## 2407.18490 (Xu et al.)

| Item | Content | Status | Library / reason |
|---|---|---|---|
| Def. product complex, total complex | — | done | `Stabilizer/Homological.lean` `BasedComplex` tensor product, Künneth |
| Def. homomorphic CNOT from a chain map `γ : Q′ → Q` | — | done | `PauliAut.homCNOT`, `CSSCode.mapAut_homCNOT_iff`, `BasedComplex.ChainMap`, `ChainMap.mapAut_homCNOT` (`Stabilizer/HGPHomomorphism.lean`) |
| Prop. tensor product of classical homomorphisms is a product-complex homomorphism | — | done | `ChainMap.tensor`, `ChainMap.mapAut_homCNOT_tensor` |
| Prop. it induces a total-complex homomorphism | — | done | `hgpChainMap`, `mapAut_homCNOT_hgp` |
| Def. puncturing, augmenting, expurgating | — | restricted | `punctureAugment` (puncturing followed by augmenting); shortening and expurgating as separate operations are absent |
| Prop. puncture–augment homomorphism `Hγ₁ = H^S = γ₀ H^{S,+H₀}` | needs full-rank `H` | done | `mul_punctureIncl_eq` (any `H`, local fix), `mapAut_homCNOT_hgp_punctureAugment` |
| Puncturing on information bits preserves distance | — | done | `minDist_le_minDist_punctureAugment` (any punctured set), `LinearCode.IsInfoSet.puncture`, `finrank_ofCheck_puncture_add_card` (`Stabilizer/HGPLogicalBasis.lean`) |
| HGP canonical logical basis `X̄_{ij} = b¹_i ⊗ e_j`, `Z̄_{ij} = e_i ⊗ b²_j`, dual pairing `δδ` | — | done | `LinearCode.IsInfoSet`, `exists_isInfoSet`, `hgpCanonicalX`, `hgpCanonicalZ`, `hgp_canonical_dotProduct`, `hgp_canonical_X_independent`, `hgp_canonical_Z_independent`, `card_canonical_eq_numLogical_hgp` (full rank) |
| HGP parameters `[[n₁n₂ + r₁r₂, k₁k₂, min(d₁,d₂)]]` | — | done | `numLogical_hgp`, `min_minDist_le_distance_hgp` |
| Alg. horizontal PPM; Thm: `k₁ × |E_h|` PPMs in parallel, fault-tolerantly | — | restricted | logical action: `HorizontalHyperedges.mapAut_homCNOT_ppmMap`, `homCNOT_ancillaZ`, `homCNOT_canonicalX_of_mem`, `homCNOT_canonicalX_of_mem_punct`, `ancillaX_dotProduct_ancillaZ`, `minDist_le_minDist_ancillaCheck` (`Stabilizer/HGPHorizontalPPM.lean`); completeness of the ancilla basis `isInfoSet_rootSet`, `finrank_ofCheck_ancillaCheck`, `ancillaZ_eq_canonical`, `card_ancillaLogical_eq_numLogical`; Steane readout `StabCode.hat_measure_mapAut_homCNOT_ofZ_inr`, `HorizontalHyperedges.hat_measure_ancillaZ` (`Stabilizer/HGPGridPPM.lean`); joint transversal readout `StabCode.foldl_measureHat_eq`, `foldl_measureHat_eq_of_span_eq`, `mem_foldl_measureHat_targetZ` (`Stabilizer/HGPGridPPMReadout.lean`, classes only); `X`-type fault distance `min(d, d_X)`: `HorizontalHyperedges.ppmMap_transpose_mulVec_mem`, `xFaultDist_ancillaZ_eq_min` (`Codes/HGPGridPPMFaultDistance.lean`); fault distance at least `min(d(ker B), d(ker Aᵀ), d(ker A), d(ker Bᵀ))`, which is `d` for full-rank `A`, `B`: `d_X ≥ min(d(ker B), d(ker Aᵀ))` (`HomMeasFault.le_dX`, `HorizontalHyperedges.minDist_transpose_le_ancillaCheck`, `le_xFaultDist`), `Z`-type `le_zFaultDist`, combined `le_faultDist` (`Codes/HGPGridPPMFaultDistanceBounds.lean`); scope restriction: one read-out logical, single-round fault model of 2610.10731 Prop. `fd` |
| Def. grid PPMs; Alg. GPPM | — | restricted | `HorizontalHyperedges.gridZ`, `ppmMap_mulVec_gridAncillaZ`, `canonicalX_dotProduct_gridZ`, `hat_measure_gridAncillaZ` (`Stabilizer/HGPGridPPM.lean`); mask step and joint readout at the level of classes: `form_isMaskX_gridAncillaZ`, `gridAncillaZ_mem_foldl_mask`, `gridZ_mem_readout` (`Stabilizer/HGPGridPPMReadout.lean`), with step 4 modelled as direct measurement of the mask-step logical `X` classes (scope restriction: mask-code realization); `X`-type fault distance `xFaultDist_gridAncillaZ_eq_min` (`Codes/HGPGridPPMFaultDistance.lean`) and its lower bound `le_xFaultDist_gridAncillaZ`; `Z`-type and combined bounds `le_zFaultDist`, `le_faultDist` (`Codes/HGPGridPPMFaultDistanceBounds.lean`), at least `d` for full-rank `A`, `B`; scope restriction: one read-out logical, mask-code realization (`docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex`) |
| Table of HGP gadgets (H-SWAP, CZ-S need `H₁ = H₂`) | — | open | fold-transversal gates absent |
| Thm (parallel Cliffords), `O(k^{3/4})` cycles | — | open | overstated, see above |
| Defs. reduced weight, soundness, single-shot preparation | — | done | `FTQC.Greedy.checkReducedWeight`, `isSound_iff_checkReducedWeight_le`, `FTQC.Greedy.IsSingleShotPrep` (`FT/Decoding/Greedy.lean`) |
| Lemma: soundness gives single-shot preparation with `q = ½ min(t, d_SS)` | proof given | done | `FTQC.Greedy.isSingleShotPrep_of_isSound`, `singleShotDecode_matches_of_isExactBelow`; typos recorded in `docs/paper-gaps/xu_hgp_homomorphic_gadgets.tex` |
| Prop. 4D homological product, `q = d₁/2`, `f = x³/4` (cites Campbell) | — | restricted | 4D toric complexes and `IsSound` exist; the product statement is absent |
| Resource estimates, quasi-cyclic code tables, numerics | — | excluded | numerics |

## 2312.03982 (Bluvstein et al.), theory in Methods

| Item | Content | Status | Library / reason |
|---|---|---|---|
| `[[8,3,2]]` code, `d_X = 4`, `d_Z = 2` | — | done | `quantumReedMuller_0_1_3`, `xDistance = 4`, `zDistance = 2` (`Codes/Quantum/ReedMuller.lean`) |
| Transversal CCZ by the alternating T/T† pattern | — | done | `Cube832.transversalAltT_mulVec_logicalBasis` (eigenvalue `(−1)^{a₀a₁a₂}`), `map_codeSpace_transversalAltT` |
| Uniform T† gives `CCZ·CZ₁₂CZ₁₃CZ₂₃·Z₁Z₂Z₃` | — | done | `Cube832.transversalTdag_mul_encoder` (`Codes/Quantum/Cube832Gates.lean`) |
| T on the top face, T† on the bottom face gives `CCZ·CZ₂₃CZ₁₃·Z₃` | — | done | `Cube832.topBottomT_mul_encoder`; the opposite orientation is `topBottomT_swap_mul_encoder` |
| In-block CZ from an S/S† pattern on a face | — | done | `Cube832.faceS_mul_encoder` |
| In-block CNOT by a qubit permutation | — | done | `Cube832.qubitPerm_mul_encoder`, `qubitPerm_mulVec_logicalBasis` |
| Transversal CNOT between blocks | — | done | `transversalCNOT_mulVec_cosetState` (`FT/Transversal.lean`) |
| Preparation of `|−,+,−⟩` from two GHZ₄ states | — | open | the circuit is given only in the extended-data figure `edfig:hypercube`; see `docs/paper-gaps/bluvstein_iqp_scope.tex` |
| CCZ error propagation (Methods) | — | done | `Clifford.cz_eq_pauli_sum`, `Clifford.ccz_conj_X_eq_pauli_sum`, with the coefficient `½` (erratum above) |
| IQP and hypercube IQP circuits; XEB `= 2^N Σ p q − 1` | — | done | `IQP.ampOf`, `cubicPhase`, `sum_probOf`, `pathSum_equiv`, `xeb`, `xeb_uniform`, `avgIdealXEB_eq` (`FT/IQPXEB.lean`); the amplitude `⟨x|H U H|0⟩` of a sequence of library `Z`, `CZ`, `CCZ`, `CNOT` gates is the IQP path sum of its phase polynomial: `IQP.amplitude_eq_ampOf`, `amplitude_eq_ampOf_of_isDiag`, `exists_cubicPhase_of_isDiag`, `circuitPhase_cubicGates` (`FT/IQPGateSequence.lean`); hypercube connectivity `IQP.Hypercube.coupled_iff_hammingDist`, transversal CNOT layers `transCNOT_mul_enc`, phase patterns `physPattern_mul_enc`, the whole physical circuit on `[[8,3,2]]` blocks implements the logical one `physCircuit_mul_enc`, `amplitude_logCircuit`, and the `D = 4` counts (48 qubits, 96 CNOTs, 48 CCZs) (`FT/IQPHypercube.lean`); `|+⟩_L` and `X` readout enter as Hadamard layers (scope restriction, `docs/paper-gaps/bluvstein_iqp_scope.tex`) |
| Degree-3 IQP: second moments, anticoncentration, XEB | uniform `Z`, `CZ` exponents, any fixed `CCZ` part | done | `IQP.avgCollisionCubic_eq` (`3·2^{−N} − 2^{1−2N}` for every cubic part), `avgIdealXEB3_eq` (`2 − 2^{1−N}`), `avgProb_eq`, `avgProbSq_eq`, `paleyZygmund`, `anticoncentration` (`(1−θ)²/(3 − 2^{1−N})` of the circuits have `p_x > θ/2^N`), `xeb_mix_uniform` (white noise scales XEB by `F`) (`FT/IQPCubicCollision.lean`); the hypercube ensemble (ED Fig. 8a) is numerical |
| All experimental fidelities, XEB values and Bell-state results | — | excluded | experiment |

## 2412.15165 (Sales Rodriguez et al.)

| Item | Content | Status | Library / reason |
|---|---|---|---|
| Bravyi–Kitaev 5-to-1 distillation with `[[5,1,3]]` | acceptance `1/6` at the ideal input, quadratic suppression | done | `FaceDistillation.protocol135Output_eq`, `acc5_zero`, `err5_eq_sq_mul`, `tendsto_err5_div_sq` (`Codes/Quantum/Distillation.lean`); `err5_le_sq`, `err5_eq_t_form`, `acc5_strictAntiOn` (`FT/FiveToOneDistillation.lean`) |
| Threshold fidelity `≈ 0.83` | fixed point of the output map | done | `FaceDistillation.bkThreshold_eq`, `err5_eq_self_iff`, `err5_lt_self_iff_lt_threshold`, `one_sub_bkThreshold_mem` (fidelity in `(0.826, 0.828)`) |
| `[[7,1,3]]` and `[[17,1,5]]` colour codes | — | restricted | Steane code present; `[[17,1,5]]` absent |
| Experimental fidelities | — | excluded | experiment |

## Follow-ups (theorem environments only)

| Item | Status | Note |
|---|---|---|
| 2505.13587 Def. reliable Pauli product; Lemma complete basis (full-rank `V`) | restricted | `AFT.IsReliableProduct`, `mem_reliable_iff_isReliable`, `RecordModel.exists_complete_basis` (`FT/AFTConsistency.lean`), in the affine record model |
| 2505.13587 Lemmas reliable initialization, completeness of the subgraph | open | Clifford back-propagation exists as `backPropSymp` |
| 2505.13587 Lemma matchable subgraph, Thm single product, Thm universal | open | surface-code instance of unit 14 |
| 2505.13587 Thm local stochastic for one CNOT; Lemma reduced SE rounds; Lemma union bound | open | — |
| 2404.19005 collision probability `3·2^{−n} − 2^{−2n+1}` of random degree-2 IQP | done | `IQP.avgCollision_eq` (`FT/IQPCollision.lean`), via `IQP.card_goodQuad_add` |
| 2404.19005 Cor. `cor:bremner anticoncentration` and anticoncentration of uniform IQP | done | `IQP.avgCollisionCubic_eq` (also with any fixed diagonal cubic part), `IQP.anticoncentration` by Paley–Zygmund (`FT/IQPCubicCollision.lean`) |
| 2404.19005 sparse-circuit anticoncentration (`lem:ac`, `cor:degree-d anticoncentration`), statistical-mechanics model | open | see `docs/paper-gaps/bluvstein_iqp_scope.tex` |
| 2404.19005 conditional hardness, XEB vs fidelity | excluded | complexity-theoretic and conditional; white-noise XEB is `IQP.xeb_mix_uniform` |
| 2601.20927 only CNOT circuits arise from permutations in a CSS basis | done | `CSSCode.permX_sub_mem`, `permZ_sub_mem`, `permZMatrix_eq` (`Codes/CSSPermutationCNOT.lean`); `CSSCode.exists_permLogicalMatrix_eq_prod_cnot`, `Matrix.exists_eq_prod_transvection_of_det_ne_zero` (`Codes/CSSPermutationCNOTCircuit.lean`), binary (Heisenberg-picture) action |
| 2601.20927 Def. phantom code; Props basis independence, `ΠH` invariance; hypercube codes are phantom | restricted | `CSSCode.LogicalBasis`, `LogicalBasis.PhantomIn`, `IsPhantom`, `LogicalBasis.permXMatrix_mul`, `phantomIn_iff` (every logical CNOT circuit is a permutation), `permXMatrix_basis_change`, `isPhantom_iff`, `IsPhantom.dual`, `IsPhantom.reindex`, `comp_mulVec_mem_reedMuller`, `hypercube_isPhantom` (`QRM(0, D−2, D)`), `quantumReedMuller_0_1_3_isPhantom`; Hilbert-space form for `[[8,3,2]]` `Cube832.exists_qubitPerm_mul_encoder` (`Codes/PhantomCodes.lean`); scope restriction: binary logical action (`docs/paper-gaps/phantom_codes_scope.tex`) |
| 2601.20927 phantom qRM codes, punctured hypercube codes, Hamming-type bound, interblock CNOT depth | open | see `docs/paper-gaps/phantom_codes_scope.tex` |
| 2610.10731 `(1+g)c′ = u` solvable iff `N_g u = 0`; fault distance `min(d, d_X, d_Z)` | restricted | solvability and coset of solutions done: `GroupAlgebraNorm.exists_one_add_single_mul_eq_iff`, `one_add_single_mul_eq_zero_iff`, `one_add_single_mul_eq_iff_exists` (`Codes/GroupAlgebraNorm.lean`); fault distance `min(d, d_X, d_Z)`: `HomMeasFault.xFaultDist_eq_min`, `zFaultDist_le`, `faultDist_eq_min_of_split` (`Codes/HomomorphicMeasurementFaultDistance.lean`), with Prop. `chain` as a hypothesis and a local fix for `d_Z ≤ d` |
| 2508.10714 tricycle codes, distance bound, soundness over `F_{2^k}` | open | outside the scope of this ledger's units |
| 2510.06159 batched SE action, code switching | open | depends on units 6–7 |
| 2610.06749 squared-log overhead theorem | open | depends on the threshold theorems |
| 2408.15936 constant-overhead entanglement distillation, stochastic dominance lemmas | open | outside scope |

## Units of work

The units are ordered by value against cost. Small, complete units come first. Sizes are S (under 300 lines), M (300–1000 lines) and L (over 1000 lines).

| # | Unit | Source | Statement | Target file | Builds on | Size | Depends |
|---|---|---|---|---|---|---|---|
| 1 | `[[8,3,2]]` logical gate table | 2312.03982 Fig. 2 and Methods | On the code space of `quantumReedMuller_0_1_3`: uniform `T†` acts as `CCZ·CZ₁₂CZ₁₃CZ₂₃·Z₁Z₂Z₃`; top-T/bottom-T† acts as `CCZ·CZ₂₃CZ₁₃·Z₃`; the face S/S† pattern acts as a logical CZ; the cube permutation acts as a logical CNOT | `FTQCLean/Codes/Quantum/Cube832Gates.lean` | `Cube832.logicalBasis`, `span_logicalBasis_eq_codeSpace`, `transversalAltT_mulVec_logicalBasis` | S | — |
| 2 | CZ Pauli expansion and CCZ propagation | 2312.03982 Methods; 2403.03272 | `CZ = ½(II + ZI + IZ − ZZ)`; `CCZ (X⊗I⊗I) CCZ† = ½(XII + XIZ + XZI − XZZ)`. Record the printed `¼` as an erratum | `FTQCLean/Clifford/CCZPropagation.lean` | `Clifford.ccz_mul_toMatrix_X` | S | — |
| 3 | Detector model of SE–CNOT–SE | 2406.17653 SI; 2403.03272 | For two CSS blocks with one SE round before and one after a transversal CNOT, the products `S(i,r−1,X)S(j,r−1,X)S(i,r,X)` (and the Z analogue) are deterministic detectors, and a measurement error on block `j` flips three of them | `FTQCLean/Circuit/TransversalCNOTDem.lean` | `FlatCircuit`, `IsDeterministic`, `diffDetectors`, `mapAut_transversalCNOT` | M | — |
| 4 | Minimum-weight decoding as linear algebra | 2403.03272 §III | On a detector model, the minimum-weight error with a given syndrome equals the optimum of the integer program with slack `K_i`; a cluster admits a valid local correction iff its restricted `F₂` system is solvable | `FTQCLean/FT/Decoding/IntegerProgram.lean` | `dem`, `Decoder` | S | — |
| 5 | Bravyi–Kitaev 5-to-1 distillation | 2412.15165; Bravyi–Kitaev 2005 | For a depolarized `T`-type input of error `ε`, postselected `[[5,1,3]]` decoding has acceptance `1/6` at `ε = 0`, output error `O(ε²)` with explicit rational coefficients, and a fixed point at input fidelity about `0.83` | `FTQCLean/FT/FiveToOneDistillation.lean` | `FT/SteaneYDistillation.lean` pattern, `[[5,1,3]]` code | M | — |
| 6 | Homomorphic CNOT from chain maps | 2407.18490 §II and App. A | A chain map `γ : Q′ → Q` of CSS complexes gives a CNOT pattern preserving both stabilizer groups; tensor products of classical homomorphisms are chain maps of the total complex; the puncture–augment homomorphism (full-rank `H`) | `FTQCLean/Stabilizer/HGPHomomorphism.lean` (done) | `F2ChainComplex`, `BasedComplex` tensor product, `transversalCNOT` | M | — |
| 7 | Canonical HGP logical basis | 2407.18490 App. B | For full-rank `H₁`, `H₂`: `X̄_{ij} = b¹_i ⊗ e_j`, `Z̄_{ij} = e_i ⊗ b²_j` are logical and dually paired; puncturing on information bits preserves distance | `FTQCLean/Stabilizer/HGPLogicalBasis.lean` (done) | `hgpHX`, `hgpHZ`, `numLogical_hgp` | M | — |
| 8 | HGP ancilla and merged patches | 2308.08648 SI §IV | Non-degenerate ancilla patch has `k = 1`, `d = min(|X̄_A|, |Z̄_B|)`; merged-patch stabilizers commute and `X̄_C X̄_A ∈ ⟨S_M⟩`; dressed distance `≥ min(d_A, d_B)` | `FTQCLean/FT/HGPSurgery.lean` (ancilla patch `k = 1`, `d = min(m_A, m_B)`, merged-patch commutation and `X̄_A X̄_C ∈ ⟨S_M⟩` done); `FTQCLean/FT/HGPSurgeryDressed.lean` (dressed distance, done); `FTQCLean/FT/HGPSurgeryMerged.lean` (merged logical count, done) | `CSSCode.hgp`, `Stabilizer/Subsystem.lean` | M | 7 |
| 9 | Greedy decoders, confinement, single-shot preparation | 2308.08648 SI §II; 2407.18490 App. D | An `(s,c)`-greedy decoder gives `(s,1/c)`-confinement; soundness gives single-shot preparation with `q = ½ min(t, d_SS)` | `FTQCLean/FT/Decoding/Greedy.lean` (done); `FTQCLean/FT/Decoding/MultiRound.lean` (adversarial multi-round residual model, restricted); `FTQCLean/Stabilizer/SmallSetFlipNoisy.lean`, `FTQCLean/FT/Decoding/SmallSetFlipRounds.lean` (small-set-flip under adversarial syndrome noise, `Z` errors, restricted) | `IsSound`, the Campbell single-shot repair | S | — |
| 10 | Logical action of grid Pauli product measurements | 2407.18490 §III | The horizontal PPM gadget on HGP measures the products `∏_{j∈E} X̄_{ij}` for `k₁` rows in parallel; GPPMs measure grid products | `FTQCLean/Stabilizer/HGPHorizontalPPM.lean` (horizontal PPM logical action done); `FTQCLean/Stabilizer/HGPGridPPM.lean` (ancilla-basis completeness, Steane readout per measured parity, GPPM logical action, done); `FTQCLean/Stabilizer/HGPGridPPMReadout.lean` (joint transversal readout and mask step at the level of classes, restricted); `FTQCLean/Codes/HGPGridPPMFaultDistance.lean` (`X`-type fault distance, restricted); `FTQCLean/Codes/HGPGridPPMFaultDistanceBounds.lean` (fault distance at least `d` in the single-round model, restricted); parallel teleportation open | units 7, 8 | M | 7, 8 |
| 11 | Frame variables | 2406.17653 SI §B | For a stabilizer circuit with random-outcome initializations, the frame variables (`g_s`, `g_l`) parametrize equally likely outcome patterns; adding a frame variable leaves the output distribution unchanged | `FTQCLean/FT/AFTFrame.lean`, `FTQCLean/FT/AFTStabRecord.lean` (affine law derived from the stabilizer simulation), `FTQCLean/FT/AFTCNOTBorn.lean`, `FTQCLean/FT/AFTCNOTDet.lean` (identification with the CNOT sector models at the level of the decoding problem; frame count open) | `IsStateDeterministic`, `recordShift_eq_sum_pauliFlipVec` | M | — |
| 12 | Distance property for transversal CSS circuits | 2406.17653 SI Lemma *transversal*, *trivial action* Case 1 | For a non-adaptive circuit of `TransversalCSSLayer`s with Pauli initialization, every logical fault set `f` of its detector model satisfies `d ≤ t·|f|`, discharging `AFTModel.dist_spread` | `FTQCLean/FT/AFTTransversalSpread.lean` | `weight_toPauliAutList_le`, `card_blockSupport_toPauliAutList_le`, `AFTModel` | L | 3 |
| 13 | Consistency step | 2406.17653 SI §C; 2505.13587 Lemma 1 | Solvability of `(Λ g_l)_{1..j−1} = b`, and the reliable-product basis (full-rank `V` whose columns are deterministic or independent uniform) | `FTQCLean/FT/AFTConsistency.lean` | `backPropSymp` | M | 11 |
| 14 | Non-adaptive AFT theorem with TVD conclusion | 2406.17653 SI Thm 10 (restricted) | For non-adaptive transversal CSS Clifford circuits with Pauli inputs, the decoded output distribution is within `C (p/p₀)^{⌈d/t⌉/2}` in total variation of the ideal one; surface-code instance | `FTQCLean/FT/AFTCircuit.lean`, `FTQCLean/FT/AFTStageModels.lean` (`N`-stage composition with stage bounds from the truncated record models), `FTQCLean/FT/AFTCNOTBornTV.lean` (Born-rule bound for transversal CNOT circuits and its surface-code instance), `FTQCLean/FT/AFTSkeleton.lean`, `FTQCLean/FT/AFTCNOTCorrFaults.lean`, `FTQCLean/FT/AFTCNOTGateFaults.lean` (correlated and CNOT gate faults), `FTQCLean/FT/AFTMeasFlip.lean` (readout faults as true measurement errors), `FTQCLean/FT/AFTStabStages.lean`, `FTQCLean/FT/AFTCNOTStages.lean` (staged form for the Born-rule laws) | `zhou_si_theorem_10`, units 11–13 | L | 11, 12, 13 |
| 15 | Fold-transversal H and S on the surface code | 2406.17653 Def. surface-code realization | Fold-transversal S and H-with-reflection implement logical S and H on `surfaceCode m`, with spread `t = 2` | `FTQCLean/FT/AFTFold.lean` (logical action and spread modulo phases done), `FTQCLean/FT/AFTFoldGates.lean` (fold `S` and transversal `H` as gate layers with their carried operators), `FTQCLean/FT/AFTJoint.lean`, `FTQCLean/FT/AFTJointDet.lean`, `FTQCLean/FT/AFTJointSurface.lean` (joint-frame circuits: two-sector `dist_spread` with `t = 2`, deterministic detectors and the surface-code bound, with the layer action, square and check sign as hypotheses; gate lists discharging them open) | `surfaceCode`, `transversalS`, `toPauliAut` | L | — |
| 16 | Adaptive AFT with feed-forward and `|T⟩` inputs | 2406.17653 SI Thm 10 (full) | Coupling version of unit 14 for adaptive circuits with perfectly encoded magic inputs and noise independent of logical randomness | `FTQCLean/FT/AFTAdaptive.lean` | unit 14 | L | 14, 15 |
| 17 | Small follow-up statements | 2404.19005; 2601.20927; 2610.10731 | Collision probability `3·2^{−n} − 2^{−2n+1}` of random degree-2 IQP; permutation automorphisms of a CSS code act as CNOT circuits; `(1+g)c′ = u` solvable iff `N_g u = 0` in `F₂[G]` | separate files under `FTQCLean/FT/` and `FTQCLean/Codes/` (`(1+g)c′ = u` and its coset in `Codes/GroupAlgebraNorm.lean`, IQP collision probability in `FT/IQPCollision.lean`, binary action of CSS permutation automorphisms in `Codes/CSSPermutationCNOT.lean`, CNOT-circuit decomposition in `Codes/CSSPermutationCNOTCircuit.lean`, fault distance in `Codes/HomomorphicMeasurementFaultDistance.lean`, IQP normalization and XEB in `FT/IQPXEB.lean`, gate-sequence path sum in `FT/IQPGateSequence.lean`, hypercube circuit and connectivity in `FT/IQPHypercube.lean`, degree-3 moments and anticoncentration in `FT/IQPCubicCollision.lean`, phantom codes and hypercube codes in `Codes/PhantomCodes.lean` done; phantom qRM and punctured codes open) | — | S each | — |
