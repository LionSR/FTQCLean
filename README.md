<div align="center">

# FTQCLean

<p><b>Quantum error correction and fault-tolerant quantum computation, formalized in Lean 4.</b></p>

<p>
  <a href="https://github.com/LionSR/QICLean">QICLean</a> ·
  <a href="https://github.com/LionSR/TNLean">TNLean</a> ·
  <a href="docs/architecture.md">Architecture</a> ·
  <a href="docs/strengthenings.md">Strengthenings</a> ·
  <a href="docs/new-results/README.md">New results</a> ·
  <a href="docs/paper-gaps/">Paper-gap notes</a>
</p>

</div>

**FTQCLean** is a [Lean 4](https://lean-lang.org/) library built on [Mathlib](https://github.com/leanprover-community/mathlib4) (Lean `v4.37.0-rc2`) and the companion quantum-information library [QICLean](https://github.com/LionSR/QICLean). It formalizes quantum error-correcting codes, stabilizer and Clifford theory, circuit-level noise models, fault-tolerant gadgets, and threshold theorems: concatenated thresholds and their overhead, the Aharonov–Ben-Or theorem for polynomial codes, Knill's C4/C6 scheme, surface-code computation by lattice surgery, and constant-overhead fault tolerance. Much of the fault-tolerance material follows D. Gottesman's book draft *Surviving as a Quantum Computer in a Classical World*.

FTQCLean is the third library in the family with QICLean and [TNLean](https://github.com/LionSR/TNLean) and uses the same conventions: docstrings cite the source theorem they formalize, hypotheses match the cited statement, and discrepancies found against cited sources are written up in [`docs/paper-gaps/`](docs/paper-gaps/). It imports QICLean but not TNLean. The library has 6,421 modules and contains no `sorry`; some theorems keep an unproved fact as an explicit hypothesis, and [`docs/assumptions.md`](docs/assumptions.md) lists them; unfinished target statements go in the separate `FTQCSkel` library under [`skeleton/`](skeleton/), which is empty at present. The entire library loads as a single import:

```lean
import FTQCLean
```

## Take part

Anyone can add a proof, with or without AI. [mission.yaml](mission.yaml) lists what to read first, the theorems to prove next, an experiment to compare with, and open problems. Agents start with [AGENTS.md](AGENTS.md).

## What is formalized

### Codes

- **Classical codes:** linear codes over finite fields, Hamming, Reed–Muller, Reed–Solomon, and convolutional codes, MacWilliams identities, the Singleton bound, the `q`-ary Griesmer bound (`LinearCode.griesmer_bound`), and exact finite-width simultaneous bidirectional expansion of seven permutations (`PermutationExpansion.seven_good_count`, `PermutationExpansion.exists_seven`).
- **Stabilizer codes:** qubit and qudit Pauli groups and their symplectic representation, stabilizer, CSS, subsystem, and codeword-stabilized codes, codes over GF(4), concatenation and arbitrary-stabilizer interleaved concatenation (`StabCode.interleave`, `StabCode.iterate`), local Clifford equivalence of graph states, code-counting, hashing, Nemec–Tansuwannont degenerate quantum Hamming bounds (`StabCode.degenerate_hamming_one`, `StabCode.degenerate_hamming_two`, `StabCode.degenerate_hamming_asymptotic`), general stabilizer LDPC rate ceilings at growing and superlogarithmic distance (`CheckWeight.limsup_general`, `CheckWeight.limsup_labels`, `CheckWeight.limsup_growing`, `CSSCode.ofCheck_limsup_superlog`, `CSSCode.ofCheck_dist_le_exp_of_weight_four`, `CSSCode.ofCheck_tendsto_rate_zero_of_weight_four`, strictly beating Mergen Theorem 6), correlated flagged erasure optimal decoders, local commutation recovery, overlapping-hazard Shearer couplings, arbitrary-pattern bounded-step concentration, arbitrary-encoder paired converses, dyadic-interpolation and fractional-footprint finite random stabilizer coding, exact `1 - 2ρ` quantum capacity for paired erasures of subquadratic read weight, sharp two-threshold sliding-window erasure capacities on an open line (`2wp ≤ 1`, `(w+1)p < 1`, nonstationary bursts, and stabilizer capacity, [write-up](docs/research/overlapping-erasure-capacity.md)), and variance-sensitive converses, Finner/Harris exponential moment bounds, and strong converses (`GroupLoss.optimal_fidelity`, `PatternLoss.optimal_fidelity`, `PatternLoss.coherent_le`, `PatternLoss.log_le`, `PatternLoss.exists_fidelity_ge`, `PatternLoss.Reads.exists_error_le_exp`, `PatternLoss.Reads.fidelity_le_exp`, `PatternLoss.achievable_of_reads`, `PatternLoss.capacity_of_reads`, `PatternLoss.stabilizer_capacity_of_reads`, `HazardLoss.Line.capacity`, `HazardLoss.Line.eventually_paired_iff`, `HazardLoss.Line.positive_capacity_iff`, `HazardLoss.Line.capacity_zero`, `HazardLoss.Line.positive_capacity_iff_margin`, `HazardLoss.Line.achievable_pair`, `HazardLoss.Ring.capacity`, `KrausFamily.bellAdjoint_cross_le`, `ErasedTest.overlap_le`, `PatternLoss.fidelity_cube_le`, `PatternLoss.CommonBound.fidelity_sq_le`, `HazardLoss.fidelity_le_groups`, `HazardLoss.Line.fidelity_le_blocks`, `PatternLoss.Bounded.inverseClasses_le_product`, `PatternLoss.Bounded.inverseClasses_le_exp`, `PatternLoss.Bounded.fidelity_le_of_density`, `HazardLoss.fidelity_le_regular`, `HazardLoss.fidelity_le_pair_weightSix`, `BernoulliLaplace.finner`, `BernoulliLaplace.centered_le`, `GroupLoss.recoveryBase_lt_delfosseZemor`, `GroupLoss.entFidelity_iid_weightSix`, `GroupLoss.entFidelity_iid_weightSix_third`, `GroupLoss.entFidelity_iid_le_exp_at_delfosseZemor_all`, `GroupLoss.entFidelity_iid_weightSix_distTwo`, `GroupLoss.entFidelity_iid_weightFour_tenth`, `GroupLoss.entFidelity_iid_weightFour_tenth_rate45`, `HazardLoss.paired_uniform`, `PatternLoss.meanLogical_ge`, strictly beating Delfosse–Zémor Theorem 3.8 for every `w ≥ 2` and `0 < p < 1/2`), workspace-independent low-energy, width-independent sparse-barrier and logical-barrier pulse-depth ([write-up](docs/research/qldpc-barriers.md)), quadratic/linear distance-exponent, coherent Hamming-ball and syndrome-band, closed-walk loop-centralizer and exact coherent error-space seed/profile/length-separation ([write-up](docs/research/qldpc-error-spaces.md)), non-commuting local ground-space noise transfer, protected subcode extraction, two-sided coherent preparation, paired-Dicke matching `Θ(d²/N)` vacuum-loss, and block-entanglement preparation converses (`AtomArray.Preparation.distance_or_data_energy`, `AtomArray.Preparation.data_distance_energy`, `AtomArray.Preparation.barrier_energy`, `AtomArray.Preparation.depth_of_barrier`, `AtomArray.Preparation.depth_of_sparse_barrier`, `AtomArray.Preparation.depth_of_sparse_barrier_ball`, `AtomArray.Preparation.exp_mul_ball_data_syndromeMass_le`, `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_le`, `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_quadratic_le`, `Pauli.protects_of_loopSpace`, `Pauli.le_of_protects_band`, `Pauli.protects_band_iff`, `StabCode.protects_errorSpace_iff`, `StabCode.protects_errorSpace_le`, `StabCode.protected_ball_length`, `StabCode.exists_errorSeparation`, `QCode.LocalGroundSpace.protects_noiseBall_iff`, `QCode.Protects.exists_subcode`, `QCode.exists_protected_interior_iff`, `QCode.DistGE.noisy_overlap`, `StabCode.IsGeneratedBy.cluster_deficit`, `StabCode.IsGeneratedBy.cluster_tail`, `F2.Boltzmann.shifted_partition_le`, `F2.Boltzmann.isGreatest_moment`, `F2.Boltzmann.local_stochastic`, `F2.Boltzmann.hasLocalMoment`, `StabCode.IsGeneratedBy.traceDistance_cold_rate`, `AtomArray.Preparation.depth_of_gibbs`, `SingleShotCSSFamily.traceDistance_gibbs`, `SingleShotCSSFamily.exists_gallager_requiresSqrtSpread` ([thermal write-up](docs/research/qldpc-thermal.md)), `StabCode.IsGeneratedBy.mul_syndromeBallMass_le_of_blockRankProd`, `QCode.DistGE.exp_mul_prepared_dataOp_le`, `QCode.DistGE.exp_mul_ball_dataOp_le`, `QCode.LogicalDimensionGE.exp_mul_ball_dataOp_le`, `QCode.CheckedBy.exp_mul_prepared_dataOp_le`, `QCode.CheckedBy.exp_mul_ball_dataOp_le`, `QCode.DistGE.vacuum_rejection`, `QCode.exists_pairedCode`, `QCode.basisOverlap_cover`, `QCode.exists_degree_one_sharp`, `Dicke.chebyshevCode_bounds`), and the catastrophicity of recursive quantum convolutional encoders (`Convolutional.Frame.not_recursive_and_not_catastrophic`).
- **Fourier bounds on quantum codes.** In any local dimension the two Shor–Laflamme coefficients are related by a Fourier transform on individual Weyl labels (`QCode.dualWeylCoeff_eq_weylFourier`). A test function gives a dimension bound for arbitrary codes (`QCode.finrank_le_of_weylFourier`). A matrix on a weight layer supplies such a test (`QuditPauli.LayerBound.finrank_le`), with a bound using two consecutive Krawtchouk values (`QuditPauli.LayerBound.finrank_le_of_sphereOverlap`). These are finite bounds from [Zhang and Chen, Supplemental Material, eqs. (2)–(4), (7)–(9) and (13)–(14)](https://arxiv.org/abs/2611.35732v2).
- **Bounds for every qubit code:** the quantum Hamming bound `K V_t(n) ≤ 2ⁿ`, `t = ⌊(d − 1)/2⌋`, for every qubit code `((n, K ≥ 2, d))`, degenerate, impure and nonadditive codes included (Zhang–Chen, arXiv:2606.15558, Theorem 1; `QCode.hamming_bound_qubit`), and Rains' length bound (quant-ph/9611001, Theorem 15) for every `t`: `QCode.six_mul_sub_one_le_card_of_distGE` (distance `2t + 1`) and `QCode.six_mul_add_four_le_card_of_distGE_even` (distance `2t + 2`). The "Moreover" part of Theorem 15 is proved for every `t`, but only its count `K ≤ 2` (`QCode.not_distGE_of_card_eq_six_mul_sub_one`); the even-subcode statement is not. For qudits of local dimension `d ≥ 4`, the quantum Hamming bound `K V_t(n) ≤ dⁿ` holds for every `((n, K ≥ 2, d))_d` code, degenerate codes included (`QCode.quditHammingBound_four`, `QCode.quditHammingBound_four'`; for `d ≥ 5` also `QCode.quditHammingBound`). For qutrits (`d = 3`) it holds on two of the three ranges of lengths of Zhang–Chen (arXiv:2606.22538, eq. (8)): `17n ≤ 72t` (`QCode.quditHammingBound_three_short`) and `84(n − 1) ≥ 373t` (`QCode.quditHammingBound_three_long`). The middle range is open: it is reduced to the inequality `QuditBridge.BridgeCore` (`QCode.quditHammingBound_three_of_core`), which is not proved yet.
- **Code families:** small codes, the Steane and five-qubit codes, Bacon–Shor, color codes, bivariate bicycle and hypergraph-product codes, 4D homological product codes with Campbell's cubic soundness `f(x) = x³/4` and single-shot preparation (`BasedComplex.isSound_tensor_cubic`, `BasedComplex.isSound_homProd4_X`, `BasedComplex.isSound_homProd4_Z`, `BasedComplex.isSingleShotPrep_homProd4_X`, `BasedComplex.isSingleShotPrep_homProd4_Z`), Floquet codes, surface and 2D/3D/4D toric codes with their detectors, matching decoders, readout, exact 4D toric distance `L²` (`BasedComplex.distance_toric4D_css`), and unconditional multi-round single-shot stability (`BasedComplex.toric4D_singleShot_multiRound_bounded_X`, `BasedComplex.toric4D_singleShot_multiRound_bounded_Z`), and an Error Correction Zoo catalog (`Codes/Zoo/`, [`docs/eczoo.md`](docs/eczoo.md), 176 links to 141 Zoo entries).

### Clifford circuits and simulation

- **Clifford group:** generation, counting, tableau simulation (Aaronson–Gottesman), CNOT and layered synthesis, encoders, and the Clifford hierarchy.
- **Circuits and noise:** flat circuits with locations, detector error models, Kraus marginals and the Born rule, atom loss, and addressed fault histories.
- **Decoding:** Edmonds' blossom algorithm with matching duality and matching certificates (wired directly to the toric code, boundary-patch `MatchingGraph` circuit decoders—both unit-weight and positive-integer-weighted via edge subdivision—and universally to every column-weight-`≤ 2` `DistProblem` in `MatchingGraph.isMinCost_blossomDecoder`, `MatchingGraph.isMinCost_linkCost_weightedBlossomDecoder`, and `DistProblem.isMinWeight_blossomMinWeightDecoder`), complex local-Kraus paired-path local stochasticity and trace-distance transfer (`SyndromeTransfer.Paths.Bounds.isLocalStochasticSet`, `SyndromeTransfer.Paths.Bounds.norm_sum_bad_le`, `SyndromeTransfer.Hybrid.isLocalStochasticSet`, `SyndromeTransfer.Hybrid.traceDistance_le`), union-find, renormalization-group, and local cellular-automaton decoders, and NP-completeness of classical and stabilizer syndrome decoding via Cook–Levin (`SyndromeDecoding.isNPComplete_lightError`, `SyndromeDecoding.isNPComplete_lightPauli`).
- **[Exact probability of a binary syndrome](docs/research/qldpc_syndrome_packing.md).** Under local stochastic noise with total site rate at most one on each check, the worst probability of a given syndrome is the sum of the rate products over its inclusion-minimal solutions. For a protected bit the same analysis gives the [sharp uniform distance exponent](docs/research/qldpc_syndrome_packing.md#the-sharp-uniform-exponential-base), including a converse for all syndrome predictors.
- **[Minimum-weight recovery under local channel noise](docs/research/qldpc_syndrome_transfer.md).** The ideal syndrome has exactly the law of a locally stochastic Pauli error (`SyndromeTransfer.LocalChannel.Noise.recovery`, `SyndromeTransfer.LocalChannel.models_of_trajectories`, `SyndromeTransfer.LocalChannel.MixedNoise.models`, `SyndromeTransfer.ReadoutLaw.expected_cost_le`, `SyndromeTransfer.Concentration.ArrayCode.born_models_iff`). For overlapping local channels the recovered encoded channel satisfies a distance-power bound in diamond norm (`SyndromeTransfer.LocalChannel.Noise.diamond`, `SyndromeTransfer.LocalChannel.MixedNoise.recovery`, `SyndromeTransfer.LocalChannel.MixedNoise.diamond`, `SyndromeTransfer.LocalChannel.Implements.comp`, `SyndromeTransfer.LocalChannel.Implements.protect`, via sharp Kraus centering `KrausCenter.exists_residual_le_iff` and serial infidelity accumulation `KrausCenter.abs_infidelity_sub_sum_le`, `SyndromeTransfer.Concentration.ArrayCode.metrics_necessary`), with a stronger exponent for coherent errors and heterogeneous per-location coherent/stochastic budgets.

### Fault tolerance and thresholds

- **Concatenated thresholds** (Gottesman Ch. 14; Aliferis–Gottesman–Preskill): extended rectangles, malignant-set counting, level reduction, and the threshold and polylogarithmic-overhead theorems (`FTQCLean/FT/ThresholdTheorem.lean`):

```lean
theorem ConcatThreshold.threshold_exists_level {N : ℕ} {ε C p : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hC : 0 < C) (hp0 : 0 ≤ p) (hp : p < C⁻¹) :
    ∃ L : ℕ, (N : ℝ) * levelErr C 2 p L ≤ ε
```

  For the concatenated Steane code with verified ancillas, `AGP.statDist_le` proves the threshold `1/38923 ≈ 2.57 × 10⁻⁵` for CSS circuits and local stochastic Pauli noise (`FTQCLean/FT/Tower/AGP/Threshold.lean`). Only the listed locations count: an idle qubit is a location only at a listed rest, and, as in the paper, a verified ancilla is ready when it is needed. The paper prints `2.73 × 10⁻⁵`; [docs/coverage/agp_threshold.md](docs/coverage/agp_threshold.md) and the paper-gap note explain the difference. With classical control, the outcome distributions on every level are the Born rule of the circuit, if every qubit is prepared before it is used (`AGP.born_toleratesRate`, `FTQCLean/FT/Tower/AGP/BornThreshold.lean`).

- **Gadgets:** verified ancilla and cat-state preparation (including expander-matching parallel Bell-pair cat verification preserving record distance at every fault weight, compiled to cat-assisted CSS syndrome-extraction instruments and stochastic/coherent paired-bath memory thresholds on the moving atom array ([write-up](docs/research/rydberg-cat.md), `PermutationCat.exists_verifier`, `PermutationCat.Quantum.Design.threshold`, `PermutationCat.Quantum.Design.paired_bound`, `PermutationCat.Quantum.Execution.traceDistance_le`, `PermutationCat.Quantum.Process.traceDistance_le`, `AmplitudeMasks.dilation`, `AtomArray.Transport.Cat.implements`, `AtomArray.Transport.Cat.branch_cat`, `AtomArray.Transport.Cat.Array.realize`, `AtomArray.Transport.Cat.Instrument.projective`, `AtomArray.Transport.Cat.Contacts.correct`, `AtomArray.Transport.Cat.Perturbations.traceDistance_le_sectors`, and `AtomArray.Transport.Cat.Perturbations.destructive_distance`)), Steane, Shor, and Knill error correction, fault-tolerant measurement, transversal gates, gate teleportation, magic-state injection, and distillation—including Gottesman's Protocol 13.4 for every stabilizer code with one logical qubit and every `t` (`Distill134.Stab.Branch.isFTPrep`), Bravyi–Haah's end-to-end teleported distillation subroutine (`TriorthogonalMatrix.bravyiHaah_subroutine_magicStateX_of_twirlT`) and randomized input-cost lower bound (`DistillationCost.pow_card_le_errRate_of_internalRandomness`), and unconditional quantum concatenated `[[4(ℓ+1)², 4(ℓ+1)² - 2, 2]]` Bell-pair distillation (`BellDistillation.ed_round_bounds_of_prod`, `BellDistillation.concat_levelError_le`, `BellDistillation.concat_blockErr_le`, `BellDistillation.concat_overhead_le_three`, `BellDistillation.concat_yield_ge_one_third`, `BellDistillation.StochDomNat.compound`, overhead `≤ 3` / yield `≥ 1/3`).
- **Threshold schemes:** concatenated towers for Clifford and universal gate sets under stochastic, coherent, block-local CP, and Hamiltonian noise—including Gottesman's Theorem 15.5 for circuits of instruments on arbitrary stabilizer codes (`HilbertMB.Kit.ACircuit.StabKit.threshold_hamiltonian_instrument`), the `[[17, 1, 5]]` tower (`FTQCLean.Tower.D5.toleratesRate_selLevel`), the `[[15, 7, 3]]` quantum Hamming register tower (`FTQCLean.Tower.Hamming.Q15.regLevelCompile_toleratesRate`), the Fibonacci scheme at `6.7 × 10⁻⁴` (`FibonacciScheme.threshold_ge`), and biased-noise CSS simulation at `2.53 × 10⁻³` for bias `10⁴` (`BiasedRep.thresholdOn_ge`); the Aharonov–Ben-Or threshold theorem for every universal gate set (their Theorem 14), also with gates between neighbours on a lattice (Theorem 15), both for source circuits of arbitrary gates on a bounded number of qudits of any dimension, such as the layered circuits of QICLean, with a threshold that depends only on the hardware gate set, and their fault-tolerant procedures for CSS and polynomial codes (Theorems 5 and 6); Knill's C4/C6 scheme with postselection and flagged decoding; algorithmic fault tolerance for transversal CSS circuits with one round of syndrome extraction per step (`TimedCircuit.tvDist_withExtraction_depolarizing_le`), adaptive surface-code mid-circuit Born laws (`AFT.SurfaceMidProgram.tvDist_born_le_adaptive`), and matchable reliable-product decoding subgraphs with `5r + 7` reduced syndrome-round merging, concrete Edmonds' blossom single-product / complete-basis TVD thresholds at `((24 * e) ^ 2)⁻¹ ≈ 2.35 × 10⁻⁴` for surface-code transversal CNOT, fold-`H`, and fold-`S` circuits (`AFT.FoldCode.surface_reliableProductSubgraph`, `AFT.FoldCode.surface_singleProduct_blossom_le`, `AFT.FoldCode.surface_exists_blossomSubgraph_tvDist_le`), and toric-spacetime transversal-CNOT `O(p)` local-stochastic error propagation under concrete Edmonds' blossom decoding (`Toric.Spacetime.toricCNOT_blossom_localStochastic`); surface-code computation by lattice surgery, patch rotation, and code growth—including an unconditional `{H, T, T†, CNOT}` threshold (`SurfaceComputation.Src.surface_threshold_words_had`) and a single-pass streaming adaptive Clifford+T threshold with matching logarithmic `ZZ` and preparation decision windows and sharp fixed-deadline / private-input converses (`LatticeSurgery.Seam.Parallel.Register.Factory.Prepared.Streaming.compiled_threshold`, `LatticeSurgery.Seam.Parallel.Merged.Deadline.Mixed.Circuit.separation`, `LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.logarithmic_at_distance`, `LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message.sharp`); and constant-overhead fault tolerance with quantum expander codes (`SingleShotCSSFamily.constant_overhead_main`, `SingleShotCSSFamily.staggered_overhead_tower_noise`, `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`, `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit`), exact FGL17 α-percolation (`SimpleGraph.prob_maxConnAlpha_ge_le_fglThreshold`, `SimpleGraph.prob_maxConnAlpha_ge_le_iid`), exact FGL18 Theorem 13 (`HGPSSF.FGL.theorem13_exact_of_expansion_cond`), syndrome-rate-controlled parallel FGL18 residual bounds (`HGPSSF.FGL.exists_parallel_residual_synd_of_expansion_cond`), and Gottesman Theorem 3's conditional local-stochastic residual (`Decoder.IsClusterHalving.isLocalStochastic_residual_cond`). Composable statements are given as statistical distance from the ideal output, in the form of He–Nguyen–Pattison. Results that strengthen their cited sources or settle open questions are collected in [`docs/strengthenings.md`](docs/strengthenings.md) and [`docs/new-results/README.md`](docs/new-results/README.md).
- **Circuit-level surface-code and toric thresholds** (Fowler, arXiv:1206.0800 and arXiv:1009.3686; DKLP, quant-ph/0110143): the matching graph and the rates of its edges are derived directly from the syndrome-extraction circuit, for both logical operators, under depolarizing noise on every preparation, wait, gate, and measurement. For Fowler's printed eight-step circuit (`1206.0800v2`, Fig. 2), the proved threshold is `p ≤ 1/960 > 1.04 × 10⁻³` (`FowlerCircuit.eightStep_tvDist_memoryLaw_le_of_side`, and directly with a fixed `p`-independent integer-weighted Edmonds' blossom decoder in `FowlerCircuit.eightStep_weightedBlossom_tvDist_memoryLaw_le`), and `1/740 > 1.35 × 10⁻³` for the six-step circuit (`FowlerCircuit.sixStep_tvDist_memoryLaw_le_of_side`, `FowlerCircuit.sixStep_weightedBlossom_tvDist_memoryLaw_le`). For the repeated-measurement circuit without ancilla reset (`1009.3686`, Fig. 1; `FTQCLean/FT/FowlerCircuit/RepeatedThreshold.lean`, `RepeatedMinWeight.lean`, `BlossomDecoder.lean`), concrete Edmonds' blossom decoders (`Blossom.algorithm_correct`, zero decoder-existence assumptions) achieve `p ≤ 1.5 × 10⁻³` unweighted (`FowlerCircuit.tvDist_repeatedLaw_blossom_le`), `p ≤ 1.66 × 10⁻³` weighted (`FowlerCircuit.tvDist_repeatedLaw_weightedBlossom_le`, matching `FowlerCircuit.tvDist_repeatedLaw_weighted_le`), the full threshold region `OpRates.InRegion` containing `1.5 × 10⁻³` (standard), `1.7 × 10⁻³` (balanced), and `2.16 × 10⁻³` (ion-trap) (`FowlerCircuit.OpRates.InRegion.tvDist_repeatedLaw_blossom_le`), and `1.1 × 10⁻³` under arbitrary splits between wrong projections and wrong reports (`FowlerCircuit.tvDist_repeatedLaw_misreportBlossom_le`). For the toric extraction circuit, `Toric.Extraction.DetectorGraph.sectorFailureMass_le_hardware_linear` proves an explicit typed-degree threshold region, while `DKLPRates.propagate_printedPair` shows that DKLP's printed CNOT schedule fails to measure the site checks.

```lean
theorem FowlerCircuit.eightStep_tvDist_memoryLaw_le_of_side {p : ℝ} (hp : 0 < p)
    (hp0 : p < 1 / 960) (hm : 1 ≤ m) {dec : Decoder (problem b m T)}
    (hdec : IsSideDecoder p p dec) :
    tvDist (memoryLaw p p dec) (delta (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 960) ^ (m + 1) / (1 - √(p * 960))
```

- **Universality and synthesis:** the Solovay–Kitaev theorem for `SU(D)` with its running time, exact synthesis, the density of the Clifford group with any one non-Clifford gate (Gottesman's Theorem 6.9, `FTQCLean/Clifford/Matrix/Universality.lean`), Eastin–Knill, encoded universality from exchange interactions (`FTQCLean/FT/SolovayKitaev/SpecialUnitary.lean`), and universal quantum computation by braiding Fibonacci anyons (`Fibonacci.exists_braid_circuit`):

```lean
theorem SolovayKitaev.solovayKitaev_specialUnitary {S : Set SU[n]} (hS : IsInvClosed S)
    (hdense : Dense (Subgroup.closure S : Set SU[n])) :
    ∃ K : ℝ, ∀ (U : SU[n]) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ l : List SU[n], IsWord S l ∧ ‖((l.prod : SU[n]) : Matrix n n ℂ) - U‖ < ε ∧
        (l.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM (Fintype.card n - 1)
```

### Channels and cryptography

- **Quantum codes and channels:** the Knill–Laflamme conditions, approximate error correction, recovery maps, erasure correction, quantum and entanglement-assisted capacities with converses, no-cloning, decoherence-free subspaces and noiseless subsystems, entanglement distillation, and quantum repeaters.
- **Cryptography:** BB84 and QKD security, authentication, secret sharing and verifiable quantum secret sharing, and multiparty quantum computation.

## Organization of the source

| Path | Contents |
| --- | --- |
| `FTQCLean/ForMathlib` | Mathlib candidates: connected-set counting (including FGL17 Lemma 27 / Corollary 28), Vizing's edge-colouring theorem (`SimpleGraph.exists_edgeColoring_vizing`), Beneš rearrangeable routing (`Benes.two_pass`), Shearer's hard-core measure (`ShearerMeasure.exists_law`), binomial tails, Krawtchouk polynomials, statistical distance, GF(4), symplectic bases; also some information theory, concentration bounds and matrix inequalities, which the library does not use yet. |
| `FTQCLean/Binary` | Linear algebra over F₂, Edmonds' blossom algorithm, matching duality and certificates. |
| `FTQCLean/Symplectic`, `.../Pauli`, `.../Clifford` | Symplectic spaces, qubit and qudit Pauli groups, the Clifford group, tableaux, synthesis, and the Clifford hierarchy. |
| `FTQCLean/Classical` | Classical linear codes and their bounds. |
| `FTQCLean/Stabilizer` | Stabilizer, CSS, subsystem, and graph-state theory; code families; MBQC; hashing bounds. |
| `FTQCLean/Codes` | Concrete codes: small codes, Steane, surface and toric codes, magic-state distillation and factories, Knill C4/C6. |
| `FTQCLean/Circuit` | Flat circuits, detector error models, Kraus marginals, loss, fault histories. |
| `FTQCLean/Quantum` | Quantum codes and channels, capacities, decoherence-free subspaces, exchange-only universality. |
| `FTQCLean/FT` | Locations and noise, exRecs, gadgets, thresholds and towers, Aharonov–Ben-Or, Knill, surface-code computation, constant overhead, dense gate sets, Solovay–Kitaev. Guide to the Aharonov–Ben-Or files: [README](FTQCLean/FT/AharonovBenOr/README.md). |
| `FTQCLean/Crypto` | QKD, authentication, secret sharing, multiparty computation. |
| `FTQCLean/Semantics`, `.../Machine`, `.../Cert` | Denotation into QICLean circuits and loss semantics; atom arrays, schedules, Rydberg preparation converses, and matching neutral-atom syndrome-extraction transport, coherence-limited velocity, temporal-cut basis-change budgets, integrated Hadamard-volume and near-unit-rate dephasing bounds, tilted dephasing-mask Pauli contraction, interval readout-bit demands, and nonlinear-decoder dephasing bounds (`AtomArray.Transport.Zoned.ldpc`, `extraction_lower`, `robust_time_bound`, `exponential_time_bound`, `randomized_exponential_time`, `fast_failure`, `PhaseNoise.Damped.decoder_bound`, `PhaseNoise.storage_bare`, `PhaseNoise.DephasesFor.cut`, `PhaseNoise.DephasesFor.duty`, `PhaseNoise.DephasesFor.tangent`, `PhaseNoise.DephasesFor.high_rate`, `PhaseNoise.DephasesFor.crossover`, `PhaseNoise.DephasesFor.readout_tail`, `PhaseNoise.DephasesFor.readout_demand`, `PhaseNoise.DephasesFor.reliable_readout`, `PhaseNoise.MovesDephase.below_cz_threshold`, `PhaseNoise.SiteLaw.Split.below_cz_threshold`, `PhaseNoise.SiteLaw.Split.below_pulse_threshold`, `CheckDeficit.low_energy`, `CheckDeficit.mean`, `LinkMeasure.Requires.work_bound`, `PhaseNoise.DephasesFor.cz_volume`, `PhaseNoise.DephasesFor.cz_storage`, `PhaseNoise.DephasesFor.cz_threshold`, `few_pulses_failure`, `fast_frame_failure`, `DephasingStorageGeneral.NormalizedFrame.log_time`, `basis_budget`, `Symp.mask_contraction`, `Symp.mask_survival`, `FlatCircuit.recordPull_labels`, `MaskedLayer.mix_labels`, `AtomArray.Transport.Cat.branch_cat`, `AtomArray.Transport.Cat.Array.realize`, `KrausFamily.HasTestBudget.shannon`, `KrausFamily.phasePeak_bounds`); kernel-checked certificates. |
| `tests/` | Regression files for concrete instances (Aharonov–Ben-Or, Steane, surface-code seams, toric code). |
| `skeleton/` | `FTQCSkel`: target statements with `sorry` proofs, not built by `lake build`; see [`skeleton/README.md`](skeleton/README.md). |
| `comparator/` | `FTQCComparator`: the statements of the most important new results against definitions only, for `lake comparator`; see [`comparator/README.md`](comparator/README.md). |
| `docs/` | Documents, coverage tables, and paper-gap notes. |

## Building

The Lean version is pinned in [`lean-toolchain`](lean-toolchain); Mathlib and QICLean are pinned in [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json).

```bash
# Download prebuilt Mathlib artifacts before building.
lake exe cache get

# Build the default library target (FTQCLean); warnings are errors.
lake build

# Build a single module.
lake build FTQCLean.FT.ThresholdTheorem
```

On a shared machine, run Lean through `tools/lake.sh`. It passes on only `build`, `lean`, and `env lean`, mounts the shared packages read-only, and limits the number of concurrent compilations with `tools/slot.sh`. `tools/new_tree.sh` creates a private working tree that reuses the existing build outputs.

```bash
tools/lake.sh lean tests/SteaneWiring.lean
```

The distances of the bivariate bicycle codes `[[90, 8, 10]]`, `[[108, 8, 10]]` and `[[144, 12, 12]]` are certified by a search that the kernel evaluates (`FTQCLean/Stabilizer/ClusterSearch.lean`). `tools/bb_cluster_search.py` generates its tables and splits it into chunks; the kernel checks every table, so a wrong table fails to build.

## Proof standards

- Theorems depend only on the three standard axioms: no `sorry`, `admit`, new axioms, `native_decide`, or `bv_decide`. `sorry` is allowed only in `skeleton/` and in the comparator challenges under [`comparator/`](comparator/README.md), whose solutions prove the same statements by the theorems of the library.
- No hypothesis is added that the cited statement does not have; inequalities are transcribed as printed; restricted versions are stated separately; cases the source does not cover are recorded in `docs/paper-gaps/`.
- Every note in `docs/paper-gaps/` has a kind and a status. `tools/gaps.py` lists the open ones, and `tools/gaps.py --check` tests the table and [`docs/open-gaps.md`](docs/open-gaps.md). `tools/check_doc_names.py` tests that the Lean names in the documents exist.
- `lake build` checks only the modules that `FTQCLean.lean` imports, directly or not. `tools/check_modules.py` tests that these are all modules and that every one is committed.

## Documents

The first four documents are in Chinese. They were rewritten or checked against the source in December 2026; where they disagree with the source, the source is current.

| Document | Covers |
| --- | --- |
| [`docs/architecture.md`](docs/architecture.md) | Scope, decisions that still hold, certificates |
| [`docs/definitions.md`](docs/definitions.md) | The core definitions, where they are, and conventions |
| [`docs/roadmap.md`](docs/roadmap.md) | The original targets, what is proved, what comes next |
| [`docs/references.md`](docs/references.md) | Primary sources pinned to arXiv versions, conventions, declaration-to-source map |
| [`docs/strengthenings.md`](docs/strengthenings.md) | Theorems stronger than their cited source statements, and refuted conjectures |
| [`docs/new-results/README.md`](docs/new-results/README.md) | Write-ups of new results settling open questions from early FTQC papers |
| [`docs/research/results_by_importance.md`](docs/research/results_by_importance.md) | Detailed research and formalization catalog ordered by importance |
| [`docs/eczoo.md`](docs/eczoo.md) | Links between FTQCLean codes and the Error Correction Zoo (141 entries) |
| [`docs/assumptions.md`](docs/assumptions.md) | Theorems that keep a declared assumption |
| [`docs/open-gaps.md`](docs/open-gaps.md) | Open paper gaps, written by `tools/gaps.py` |
| [`docs/coverage/`](docs/coverage/) | Theorem-by-theorem coverage of single papers |
| [`docs/audits/`](docs/audits/) | Records of reviews of the library, such as long proofs that were read and left |

## References

- D. Aharonov, M. Ben-Or, *Fault-Tolerant Quantum Computation with Constant Error Rate*, [arXiv:quant-ph/9906129](https://arxiv.org/abs/quant-ph/9906129), SIAM J. Comput. **38**, 1207–1282 (2008).
- A. R. Calderbank, E. M. Rains, P. W. Shor, N. J. A. Sloane, *Quantum Error Correction via Codes over GF(4)*, [arXiv:quant-ph/9608006](https://arxiv.org/abs/quant-ph/9608006), IEEE Trans. Inf. Theory **44**, 1369–1387 (1998).
- S. Aaronson, D. Gottesman, *Improved Simulation of Stabilizer Circuits*, [arXiv:quant-ph/0406196](https://arxiv.org/abs/quant-ph/0406196), Phys. Rev. A **70**, 052328 (2004).
- E. Knill, *Quantum computing with realistically noisy devices*, [arXiv:quant-ph/0410199](https://arxiv.org/abs/quant-ph/0410199), Nature **434**, 39–44 (2005).
- P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated distance-3 codes*, [arXiv:quant-ph/0504218](https://arxiv.org/abs/quant-ph/0504218), Quantum Inf. Comput. **6**, 97–165 (2006).
- P. Aliferis, D. Gottesman, J. Preskill, *Accuracy threshold for postselected quantum computation*, [arXiv:quant-ph/0703264](https://arxiv.org/abs/quant-ph/0703264), Quantum Inf. Comput. **8**, 181–244 (2008).
- D. Gottesman, *An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation*, [arXiv:0904.2557](https://arxiv.org/abs/0904.2557) (2009).
- D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*, [arXiv:1310.2984](https://arxiv.org/abs/1310.2984), Quantum Inf. Comput. **14**, 1338–1372 (2014).
- H. Zhou et al., *Low-Overhead Transversal Fault Tolerance for Universal Quantum Computation*, [arXiv:2406.17653](https://arxiv.org/abs/2406.17653).
- Z. He, Q. T. Nguyen, C. A. Pattison, *Composable Quantum Fault-Tolerance*, [arXiv:2508.08246](https://arxiv.org/abs/2508.08246).
- D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft, 2026).
- [Mathlib4](https://github.com/leanprover-community/mathlib4), the Lean 4 mathematics library.

## License

FTQCLean is released under the Apache License 2.0 (see [`LICENSE`](LICENSE)), matching QICLean and TNLean.
