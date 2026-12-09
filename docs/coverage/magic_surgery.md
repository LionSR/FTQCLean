# Coverage of seven papers on transversal gates, magic states and lattice surgery

**Status.** Working ledger for the formalization of seven papers: two no-go theorems for
transversal and locality-preserving gates, three on magic-state distillation and cultivation,
and two on lattice surgery. Every definition, theorem, lemma, protocol and parameter claim of
each paper was compared with the library by reading the Lean statements. The papers'
mathematical content was read in full from the arXiv TeX sources. The mirror is local and
git-ignored: `References/arXiv/<id>/src/`, with `/` in old-style ids replaced by `-`.

| Paper | arXiv id (verified on arxiv.org by title and authors) | Version read | Main file |
|---|---|---|---|
| B. Eastin, E. Knill, *Restrictions on transversal encoded quantum gate sets*, PRL 102 (2009) 110502 | 0811.4262 | v2 | `transversalGates.tex` |
| S. Bravyi, R. König, *Classification of topologically protected gates for local stabilizer codes*, PRL 110 (2013) 170503 | 1206.1609 | v1 | `main2.tex` |
| S. Bravyi, A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy ancillas*, PRA 71 (2005) 022316 | quant-ph/0403025 | v2 | `final.tex` |
| S. Bravyi, J. Haah, *Magic state distillation with low overhead*, PRA 86 (2012) 052329 | 1209.2426 | v1 | `magic.tex` |
| C. Gidney, N. Shutty, C. Jones, *Magic state cultivation: growing T states as cheap as CNOT gates* | 2409.17595 | v1 | `main.tex` |
| C. Horsman, A. G. Fowler, S. Devitt, R. Van Meter, *Surface code quantum computing by lattice surgery*, NJP 14 (2012) 123011 | 1111.4022 | v3 | `Planar.tex` |
| D. Litinski, *A Game of Surface Codes: large-scale quantum computing with lattice surgery*, Quantum 3 (2019) 128 | 1808.02892 | v3 | `parallelproducts.tex` |

All seven ids in the request were correct.

Audit revision: the audit started at `a21ffcb` and this file was written at `203bc03`, the
HEAD on 2026-12-08. Other work was merged during the audit, so later revisions may have moved
declarations. The names below were read at the revisions stated.

Status values:
- **done**: the Lean declaration and its file are named, and the statement was read.
- **restricted**: a narrower or differently phrased Lean statement exists, and the
  restriction is named.
- **open**.
- **excluded**: the reason is given. Numerics, hardware layout, resource counts and
  heuristics are excluded.

In the tables, `FT/`, `Codes/`, `Clifford/` and `Stabilizer/` are directories under
`FTQCLean/`.

**Sign conventions.**

| Source | Rotation convention | T gate |
|---|---|---|
| Library hierarchy (`Clifford/Hierarchy.lean`) | `R_θ = diag(e^{−iθ}, e^{iθ}) = exp(−iθZ)` | `R_{π/8}` |
| Litinski | `P_φ = exp(−iPφ)` | `Z_{π/8}` (the same as the library) |
| `UniversalityPauliRotation.pauliRot θ P` | `cos θ + i sin θ P = exp(+iθP)` | — |

So `P_φ = pauliRot (−φ) P`. Bravyi–Kitaev write `|A_θ⟩` and `T` for the order-3 Clifford
`e^{iπ/4} S H`, not for the π/8 gate.

## 1. Eastin–Knill (0811.4262v2)

| Item | Status | Library / reason |
|---|---|---|
| Setup: composite system `Q = ⊗ Q_i` with arbitrary finite local dimensions, logical unitaries `PUP = UP` | **done** | `FT/EastinKnill.lean`: `LocalUnitary X`, `toMatrix`, `PreservesCode`, codes `QCode (∀ i, X i)` with arbitrary local types |
| Lemma 1: the logical unitaries form a group | **restricted** | `TransversalGroup Q` is a subgroup, but only of the product unitaries. The general statement is immediate: `U C ⊆ C` with `U` unitary and `C` finite-dimensional gives `U C = C`, so `U† C = C`. It is not stated separately and nothing needs it. |
| Lemma 2: the logical operators in a Lie group form a Lie subgroup (closedness, Cartan) | **restricted** | No Lie-group structure is used. `FT/ClosedSubgroupTangent.lean` proves the part needed: `exists_mem_exp_of_tangent`, the real subspace `lieAlgebra K` (Lie–Trotter), `conj_mem_lieAlgebra`, `exists_mem_lieAlgebra_of_not_finiteModPhases`. Mathlib has no closed-subgroup theorem for `U(d)`. |
| "Local-error-detecting": every error on one subsystem is detectable | **done** | `QCode.DistGE 2`; for stabilizer codes, `StabCode.toMatrix_mem_detectable_iff`, `distGE_codeSpace_iff` (`Stabilizer/Hilbert/Detection.lean`) |
| Key step: a one-parameter subgroup of logical product unitaries has generator `Σ_i h_i`, each `h_i` local and detectable, so it acts as a scalar on `C` | **done** | `transversalExp_eq_exp_sumLocalOp`, `sumLocalOp_mem_detectable`, `oneParam_actsAsScalar`, `oneParam_mem_scalarKernel` |
| Theorem 1: for a nontrivial local-error-detecting code, the logical product unitaries are not universal | **done** | `finite_logicalQuotient` (`Finite (TransversalGroup Q ⧸ ScalarKernel Q)` under `Q.DistGE 2`); `not_dense_logicalAction` (needs `2 ≤ finrank ℂ Q`, which is the paper's "nontrivial"); `exists_pos_dist_logicalAction`. The proof avoids Lie theory: nearest-point projection onto the compact `ScalarKernel`, a tangent limit, and powers `w_n^{⌊t/ε_n⌋}`. |
| Theorem 1 for stabilizer codes | **done** | `finite_logicalQuotient_stabCode`, `not_universal_stabCode`, `exists_pos_dist_stabCode_transversal1` |
| Corollary 1: transversal gates on several blocks (products over transversal parts) are not universal | **done** | `FT/EastinKnillBlocks.lean`: `blockCode Q β` (`m` blocks indexed by `β`, regrouped over the parts `i`), `blockCode_distGE_two`, `finite_logicalQuotient_blockCode`, `not_dense_logicalAction_blockCode` (needs `2 ≤ finrank ℂ Q` and `Q.DistGE 2`, as in Theorem 1). |
| Discussion of evasions (code switching, non-transversal fault tolerance) | **excluded** | Prose, no claim. |

## 2. Bravyi–König (1206.1609v1)

| Item | Status | Library / reason |
|---|---|---|
| Definition of `P_j`: `P_1` is the Pauli group, `P_j = {U : U P_1 U† ⊆ P_{j−1}}` | **done** | `Clifford.hierarchy` (`Clifford/Hierarchy.lean`), `mem_hierarchy_succ_iff_commutator`, `hierarchy_mono` |
| `P_2` is the Clifford group; `√K` (the π/8 rotation) is in `P_3` | **done** | `tGate_mem_hierarchy_three`; `rot_mem_hierarchy_iff` (`R_θ ∈ C_k` iff `θ ∈ (π/2^k)ℤ`) shows `T ∉ C_2` |
| "`P_j` is not a group unless `j = 1, 2`" | **open** | Stated without proof. A counterexample for `j = 3` is not in the library and was not checked here. |
| Footnote: `P_D` is finite modulo phases, `|P_D| ≤ |P_{D−1}|^{2k} ≤ 2^{(2k)^D}` | **done** | Finiteness: `hierarchy_finite_mod_phase`, `phaseClasses_hierarchy_finite`. The printed bound is false (§8): `ncard_phaseClasses_hierarchy_two_fin_one` (24 on one qubit), `not_ncard_le_printed_bound`. Corrected bound: `ncard_phaseClasses_hierarchy_add_two_le`, `ncard_phaseClasses_hierarchy_two_le` (`Clifford/HierarchyCount.lean`; note `docs/paper-gaps/bravyi_koenig_hierarchy_count.tex`). |
| Stabilizer setup: support, logical operators, encoding isometry `J`, encoded operator `J† O J`, distance, correctable subsets | **done** | `StabCode.IsCorrectable`, `isCorrectable_of_card_lt` (`Stabilizer/BPT/Correctable.lean`) |
| Topological stabilizer code (generators of diameter `ξ = O(1)` on `[1,L]^D`) | **restricted** | Only `D = 2`: `IsLocal2D G w` (`Stabilizer/BPT/Lattice.lean`) |
| Cleaning Lemma | **done** | `IsCorrectable.exists_mul_support_subset_compl`, `IsCorrectable.exists_clean` (`Stabilizer/BPT/Cleaning.lean`) |
| Union Lemma | **done** | `IsCorrectable.union`, `isCorrectable_biUnion`, `IsCorrectable.union_of_support_subset` |
| Theorem 1 (`D = 2`): a constant-depth local circuit preserving the code space implements a Clifford | **open** | No locality-preserving unitary predicate. `UpperBounds.HasLightCone` (`FT/UpperBounds.lean`) is a layer light cone, not a geometric one. Unit U15. |
| Theorem 1 (general `D`): the gate implemented lies in `P_D` | **open** | Unit U16 |
| General form: a locality-preserving morphism `U Π_1 U† = Π_2` between two TSCs is a `P_D`-morphism | **open** | Units U15 and U16 are stated for morphisms. |
| Extension to depth-`h` circuits of range `r`, `ξ, hr ≪ d^{1/D}` | **open** | Asymptotic phrasing. Unit U15 states it with an explicit correctability hypothesis instead. |
| Toric code example (the transversal gates of the toric code are Clifford) | **open** | The `D = 2` case of U15 |
| Corollary 1: `⟨G_{h,L}⟩ ⊆ P_D` for large `L` when `k` is fixed | **open** | Unit U16. The proof needs that `G_{h,L}` is closed under inverses (§8). |
| 2D color codes have transversal Clifford gates | **done** | `ColorComplex2D` with transversal CNOT, H, and S for doubly even faces (`Stabilizer/ColorCode.lean`) |
| The 3D color code has a transversal π/8 rotation in `P_3 \ P_2` | **done** | `tetra15` (= `QRM15`) and transversal T on `QRM15` (`Codes/Quantum/ReedMuller.lean`); `tGate_mem_hierarchy_three` |
| Relation to Eastin–Knill (transversal gates generate a finite group) | **done** | See §1. |
| Remarks on topological order and Bombin's classification | **excluded** | Prose about other work. |

## 3. Bravyi–Kitaev (quant-ph/0403025v2)

| Item | Status | Library / reason |
|---|---|---|
| Model `O_ideal`: Clifford unitaries, `|0⟩` preparation, `Z` measurement, adaptive classical control | **excluded** | A computational model, not a theorem. Clifford circuits with measurements are `StabCircuit`. |
| Theorem (Gottesman–Knill, octahedron form): if the polarization of `ρ` lies in `conv{±e_x, ±e_y, ±e_z}`, the computation is classically simulable | **restricted** | `SimTableau.gottesman_knill_zero` (`Clifford/TableauSim.lean`) simulates stabilizer inputs. The convex reduction is `MagicPolytope.exists_convex_eigenProj_iff` (`Codes/Quantum/MagicPolytope.lean`); the simulation of the mixtures is not assembled. "Efficiently" is a complexity claim, excluded. |
| Definition of `|T⟩`, `|H⟩`; eight `T`-type and twelve `H`-type magic states | **done** | `MagicTwirl.lean`: `rGate`, `twirlR_eq_faceState` (`T`-type); `uT`, `twirlT_eq_zError` (`H`-type). Counts: `MagicPolytope.ncard_orbit_tState` (8), `MagicPolytope.ncard_orbit_hState` (12), with `tState_eq_projRPlus`; the orbits are `orbit_bloch_const`, `orbit_bloch_edge` (`Codes/Quantum/MagicPolytope.lean`). |
| Theorem 1 (`T`-type): UQC whenever `F_T(ρ) > [(1+√(3/7))/2]^{1/2} ≈ 0.910` | **restricted** | `FT/BravyiKitaevThresholds.lean`: `tendsto_iterate_err5` (iterated 5-to-1 error `→ 0` for `0 ≤ ε < ε₀`), `iterate_err5_bkThreshold` (sharp at `ε₀`), `lt_bkThreshold_iff` (`ε < ε₀ ⟺ F_T² > (1+√(3/7))/2`); at the density-matrix level `roundIter_succ_eq` (after `r+1` rounds the normalized output is `(1−ε_{r+1})\|T₀⟩⟨T₀\| + ε_{r+1}\|T₁⟩⟨T₁\|`), `trace_protocol135Output_roundIter_pos` (every round accepts with probability `acc5 ε_r > 0`), `tendsto_roundIter` (outputs `→ \|T₀⟩⟨T₀\|`). Restriction: the rounds are not composed into one Clifford protocol on `ρ^{⊗N}`, and the universality conclusion is the separate `cliffordT_dense_specialUnitaryGroup` (`docs/paper-gaps/bk_thresholds_assembly.tex`). |
| Theorem 2 (`H`-type): UQC whenever `F_H(ρ) > F_H ≈ 0.927` | **restricted** | `FT/BravyiKitaevThresholds.lean`: `bk15Threshold` (the unique fixed point of `distill15Step` in `(0, 1/2)`, `distill15Step_eq_self_iff`), `distill15Step_lt_self_iff`, `lt_distill15Step_of_bk15Threshold_lt`, `tendsto_distill15Err` (iterated 15-to-1 error `→ 0` for `0 ≤ p < ε_H`, extending the `p ≤ 1/100` of `tendsto_zero_distill15Err`). Restriction: the round is the post-selected error of the twirled independent-`Z`-error model (`twirlT_eq_zError`, `distill15Step_eq`), not a decoded density matrix; rounds and universality are not composed (`docs/paper-gaps/bk_thresholds_assembly.tex`). |
| §2: for independent commuting stabilizers `S_1..S_k` there is a Clifford `V` with `V S_j V† = σ^z_j` | **restricted** | `UniversalityPauliRotation.exists_clifford_conjAut_Z` does a single Pauli. A simultaneous version was not located. The printed statement needs independence (§8). |
| §3: the gate `Λ(e^{−iπ/4})` by teleportation with `|A_{π/4}⟩` | **done** | `FT/GateTeleportation.lean` (T teleportation, `tGateCorr`); `FT/MagicM.lean` `zz_teleportation_zero`, `zz_teleportation_one` |
| §3: `⟨Cl, Λ(e^{−iπ/4})⟩` is dense (modulo phases) | **done** | `Universality.cliffordT_dense_specialUnitaryGroup`; one qubit `dense_closure_insert_of_not_mem` (`FT/UniversalityGeneral.lean`) |
| §3: `⟨Cl, Λ(e^{−iπ/6})⟩` is dense modulo phases | **done** | `dense_closure_insert_of_not_mem` applies to every non-Clifford one-qubit gate. |
| §3: from `|H⟩`, `HK|H⟩ = e^{iπ/8}|A_{−π/4}⟩` | **done** | `BravyiKitaevAngles.hadamard_sGate_hKet` (`FT/BravyiKitaevAngles.lean`) |
| §3: one step of the θ-procedure (a `ZZ`-type measurement with `|A_θ⟩` applies `Λ(e^{±iθ})`, the sign known) | **done** | `MagicM.zz_teleportation_zero`, `zz_teleportation_one` (`FT/MagicM.lean`) |
| §3: repeating it realizes `Λ(e^{iθ})` with probability 1; tail `c N^{−1/2}` in general, exponential when `θ ∈ 2πℚ` (walk on `ℤ_q`) | **open** | Unit U12 (the paper states both tails correctly) |
| §3: from two `T`-type states, a `|A_{−π/6}⟩` state, hence `Λ(e^{−iπ/6})` | **done** | `BravyiKitaevAngles.zzPlus_tKet_prob` (`p₊ = 2/3`), `xor_zzPlus_tKet`, `sqrt_two_thirds_mul_cos_pi_div_twelve`, `sqrt_two_thirds_mul_sin_pi_div_twelve`, `hadamard_gammaKet` (`FT/BravyiKitaevAngles.lean`); the gate then by `MagicM.zz_teleportation_zero`, `zz_teleportation_one`. **Local fix:** the printed `H|Ψ₂⟩ = |A_{−π/6}⟩` holds up to the global phase `e^{iπ/12}` (`docs/paper-gaps/bravyi_kitaev_t_gadget_phase.tex`). |
| §4: error accumulation with noisy ancillas (fidelity, trace-distance bounds) | **open** | The specific statements were not located; the generic trace-norm triangle inequality suffices. Low value. |
| §5: `T`-twirl; 5-qubit code; projector; `p_s`; `ε_out`; threshold `ε_0 = (1−√(3/7))/2`; convergence | **done** | `Codes/Quantum/Distillation.lean` (`FaceDistillation`): `protocol135Output_eq`, `trace_oneError_mul_projector`, the threshold `(7−√21)/14` |
| Appendix: the equation `Tr(Π |T̂_1⟩⟨T̂_1|) = 1/6` (eq. `frac16`) via the 16-element stabilizer group | **done** | `trace_oneError_mul_projector` |
| §6: `H`-twirl (dephasing to `ρ = (1−ε)|A_0⟩⟨A_0| + ε|A_1⟩⟨A_1|`) | **done** | `MagicTwirl.twirlT_eq_zError`, `IsSpectralFamily.twirlList_eq_pinch`, `piKronecker_twirlT_eq_sum` |
| §6 Lemma (weights): the weight distributions of the classical codes `L_1`, `L_2` behind the 15-qubit code, used for `p_s` and `ε_out` | **done** | `eight_dvd_hammingNorm_C_X`, `four_dvd_hammingNorm_mul_C_X`, `two_dvd_hammingNorm_triple_C_X`, `hammingNorm_one_add_mod_eight`; `QRM15.card_logicalZ_weight_three` (35) |
| §6 Lemma CSS=CSS: the rotated CSS code `CSS(A, L_1; B, L_2)` has the same syndrome decomposition as the standard one | **open** | `Codes/Quantum/DistillationHilbert.lean` measures the standard CSS syndrome on `QRM15` (`protocol132_output`, `CSSCode.projector_eq_projX_mul_projZ`), not the rotated one. Unit U17. |
| §6: `p_s`, `ε_out` (degree-15 rational function), `ε_out ≈ 35 ε³` | **done** | `distill15Step_eq`, `tendsto_distill15Step_div_cube` (limit 35), `distill15Step_lt_iff` |
| §6: threshold `ε ≈ 0.141`, `F_H ≈ 0.927` | **done** | `BravyiKitaevThresholds.bk15Threshold_mem` (`ε_H ∈ (0.141, 0.142)`), `sqrt_one_sub_bk15Threshold_mem` (`√(1−ε_H) ∈ (0.926, 0.927)`), `distill15Step_eq_self_iff` (uniqueness in `(0, 1/2)`) (`FT/BravyiKitaevThresholds.lean`) |
| §7: octahedron conjecture and open problems | **excluded** | Conjectures. |

## 4. Bravyi–Haah (1209.2426v1)

| Item | Status | Library / reason |
|---|---|---|
| Definition 1: `G` (rows `G_1` odd-weight, `G_0` even-weight) is triorthogonal if every pair and every triple of rows overlaps evenly | **done** | `Triorthogonal.IsTriorthogonal`, `oddRows`, `evenRows` (`Codes/Quantum/Triorthogonal.lean`), with no independence hypothesis; `exists_triorthogonalMatrix` builds `TriorthogonalMatrix` from it. |
| Lemma 1 (i) rows of `G_1` independent, (ii) `G_0 ∩ G_1 = 0`, (iii) `G_0 = G ∩ G^⊥`, (iv) `G_0^⊥ = G_1 ⊕ G^⊥` | **done** | `Triorthogonal.linearIndependent_oddRows` (i), `span₀_inf_span₁` (ii), `span₀_eq_inf_dual` (iii), `dual_span₀_eq` and `span₁_inf_dual` (iv) (`Codes/Quantum/Triorthogonal.lean`). |
| Lemma 2: there is a Clifford `U` made of `Λ(Z)` and `S` only with `|A^{⊗k}⟩ = U T^{⊗n} |G⟩` | **done** | `TriorthogonalMatrix.exists_diagCliffordGates_mulVec_gState` (`Codes/Quantum/TriorthogonalClifford.lean`): for every triorthogonal matrix and every pattern of `T`/`T†` signs there is a list of physical `S` and `CZ` gates (`DiagCliffordGate`) whose product `U` satisfies `U T^{⊗n} |G⟩ = e^{iθ} |A^{⊗k}⟩`, with no balance condition on `G_0`; on each encoded basis state, `exists_diagCliffordGates_mulVec_logicalBasis`. The phases `Q` realized by `S` and `CZ` are the subgroup `sczPhases` (`exists_gates_of_mem`). Earlier logical form: `transversalSignedT_mulVec_logicalBasis`, `transversalT_logical`. |
| Lemma (3 rows): if `G` has no zero column, `G_1 ≠ ∅` and `G_0` has fewer than three rows, then `G_0` has a zero column | **done** | `Triorthogonal.exists_zero_column_of_card_evenRows_lt_three`: the zero column of `G_0` lies in the support of a row of `G_1`; the hypothesis "no zero column" is not needed. |
| Lemma (code): `CSS(X, G_0; Z, G^⊥)` has `k` logical qubits, logical `X̄_a = X(f^a)`, `Z̄_a = Z(f^a)`; `|G_0⟩`, `|G⟩`, `|A^{⊗k}⟩` are the encoded `|0^k⟩`, `|+^k⟩`, `|A^k⟩` | **done** | `toCSSCode`, `transversalSignedT_mulVec_logicalBasis`, `transversalT_logical` |
| Distillation subroutine: twirl, measure the stabilizers, success probability `P_s = 1 − (8+3k)p + O(p²)` (for the family), per-output error `q_a`, total `(1+3k)p²` | **done** | `bravyiHaah_abs_acceptProb_sub_le` gives `P_s = 1 − (8+3k)p + O(p²)` for the whole family, with an explicit constant (`Codes/Quantum/BravyiHaahOutputErrors.lean`). The generic expansions `CSSCode.abs_logicalZErrProb_sub_le`, `abs_outputErrProb_sub_le`, `abs_div_acceptProb_sub_le` reduce the `p²` coefficients to counts of undetected weight-2 patterns, and these are decided for `k = 2, 4`: `q_a = 7p²` and `13p² = (1+3k)p²`, before and after post-selection (`bravyiHaah_two_postSelected_output_expansion`). For every `k = 2m ≥ 2`: `bravyiHaah_card_output` (`3k + 1` undetected weight-2 errors flip each output), `bravyiHaah_card_logical` (`3k(k−1)/2 + 4` in total), and the expansions `bravyiHaah_outputErrProb_expansion`, `bravyiHaah_postSelected_output_expansion`, `bravyiHaah_logicalZErrProb_expansion`, `bravyiHaah_postSelected_expansion`. The exact MacWilliams formulas (beyond leading order) are open (U9). Older crude bounds: `bravyiHaah_logicalZErr_le`, `bravyiHaah_postSelectedErr_le`, `bravyiHaah_distillation_improves`. |
| Full protocol, yield exponent `γ = log(n/k)/log d → log_2 3` | **done** | `distillBHErr_le_doubly_exp`, `tendsto_bravyiHaahGamma` (limit `log₂ 3`), `bravyiHaahGamma_lt_bravyiKitaev`; 15-to-1 comparison `distill15Err_le_triply_exp`, `distill15_round_cost` |
| Family `[[3k+8, k, 2]]` from explicit triorthogonal matrices (k even) | **done** | `bravyiHaah m` (`[[6m+8, 2m, 2]]`), `bhG₁`, `bhG₀`, `bravyiHaah_distance`; instances BH14, BH20, BH26 |
| Comparison tables with other protocols | **excluded** | Numerics. |
| Conjecture `γ ≥ 1` and its supporting argument | **excluded** | Conjecture. The sound sub-lemma is unit U6 (§8). |
| §Linear equations: triorthogonality of `G` is a linear system in the column multiplicities `N_x` mod 2 | **done** | `Triorthogonal.colMult`, `isTriorthogonal_iff_colMult`, `dotProduct_self_eq_colMult`, `ofMultiplicities`, `isTriorthogonal_ofMultiplicities_iff`. |
| Alternative distillation subroutine | **open** | Low value; not in the units. |
| 49-to-1 protocol, `[[49,1,5]]` triorthogonal code, its weight enumerator (`W_49` sums to `2^13`, checked) | **done** | `BH49.bh49` (`Codes/Quantum/BH49.lean`): the printed matrix is triorthogonal (`bh49Row_isTriorthogonal`, by `decide +kernel`), one logical qubit, transversal `T` (`bh49_transversalT_logical`), `Z`-distance 5 (`bh49_zDistGE_five`, attained: `bh49_exists_logical_weight_five`). `Codes/Quantum/BH49Enumerator.lean`: `weightCount_C_X` (the enumerator of `G_0` is `W_49 = 1 + 32x⁸ + 442x¹⁶ + 6696x²⁴ + 1021x³²`, by kernel enumeration of the `2^13` codewords), `weightCount_C_X_dual_five` (`1411` words of weight 5 in `G_0^⊥`, by MacWilliams), `card_logical_weight_five` (all are logical), `logicalZErrProb_expansion` and `postSelected_expansion` (`q_49 = 1411 p⁵ + O(p⁶)`, before and after post-selection). |

## 5. Gidney–Shutty–Jones (2409.17595v1)

| Item | Status | Library / reason |
|---|---|---|
| Injection stage (non-fault-tolerant encoding of `|T⟩` in a distance-3 color code) | **excluded** | A specific circuit tuned by simulation; its correctness is a finite stabilizer computation of low value. |
| Cultivation stage: checking the logical `T` state by measuring the logical `H_XY` transversally, controlled by a GHZ state (phase kickback) | **open** | Unit U8. No `H_XY` in the library. |
| Transversal `H_XY` on a color code: `H_XY^{⊗n}` preserves the code with `+1` stabilizers iff every face has `|f| ≡ 0 (mod 4)`; otherwise a `Z(c)` correction with `c · f ≡ |f|/2 (mod 2)` is needed | **open** | Derived in this audit (§8); unit U8. `ColorComplex2D` has transversal CNOT, H, S, `transversalAltS`. |
| Double checking with time reversal; `CNOT_{p→d}|+⟩_p|ψ⟩_d` is swap-symmetric | **open** | Unit U8 (the swap symmetry was checked by hand) |
| Growing the color code from `d = 3` to `d = 5` | **open** | Codes `tri7`, `tri17`, `tri19` exist; the growth step is not formalized. Low value. |
| Escape stage (grafting into a matchable code, then the surface code) | **excluded** | Circuit design validated by simulation. |
| Decoding with complementary-gap postselection | **excluded** | Heuristic decoder. |
| Errata section (the paper's own corrections) | **excluded** | Recorded by the authors; the `H_XY` sign issue is restated in §8. |
| Results, Assumption 1 (`T` error ≈ 2 × `S` error), simulations, noise model, chunked construction, bonus figures | **excluded** | Numerics, a hardware assumption and software. |

## 6. Horsman–Fowler–Devitt–Van Meter (1111.4022v3)

| Item | Status | Library / reason |
|---|---|---|
| §2 planar code: stabilizers, rough and smooth boundaries, logical strings, distance | **done** | `Codes/Quantum/Planar.lean` (`distance_planarCode`), `surfaceCode m`, `Codes/Quantum/PlanarBoundaries` |
| §3 merge as a measurement of `X̄X̄` (rough) or `Z̄Z̄` (smooth); the product of the seam checks is the joint logical | **done** | `LatticeSurgery.surfaceMerge_seam_prod_eq_ZZ` (`FT/LatticeSurgery.lean`); `LatticeSurgery.roughMerge_seam_sum` (`FT/LatticeSurgeryXX.lean`) |
| Merged code parameters (one logical qubit, distance preserved) | **done** | `surfaceMerge_numLogical_eq_one`, `surfaceMerge_distance`, `surfaceMerge_css`; `roughMerge_numLogical`, `roughMerge_distance` |
| Merge map on logical states (eq. `ems`): `αα'|0⟩ + ββ'|1⟩` for outcome `+1` | **done** | `LatticeSurgery.xxMerge_eq_encode` (`FT/LatticeSurgeryMergeIsometry.lean`): the rough merge of `α|0̄⟩ + β|1̄⟩` and `α'|0̄⟩ + β'|1̄⟩` with outcome `M` is `1/√2` times the isometric encoding (`LogicalBlock.star_encode_dotProduct`) into the merged block `grownBlock` of `(αα' + (−1)^M ββ', βα' + (−1)^M αβ')`; `xxMerge_stabrep` (the form `α'|ψ⟩ + (−1)^M β'|ψ̄⟩` of eq. `stabrep`, in the frame `X̄' = X̄₁`), `xxMerge_prob` (probability of `M`), `xxMerge_mem_codeSpace`. Two-block projections: `zzMerge_action_on_basis`, `xxMerge_action_on_basis`. |
| Eq. `stabrep`, eq. `mergstate` normalization | **excluded** | Printed errors (§8); the library statements are the corrected ones. |
| Split (eq. `mnb`) | **done** | `LatticeSurgery.roughSplit_iff`; the split embedding of the general merge layer (`LatticeSurgery.mergeStab`) |
| §4 CNOT by smooth merge/split then rough merge/split with an intermediate patch | **done** | `latticeSurgeryCNOT_exact`, `latticeSurgeryCNOT_prob`, `latticeSurgeryCNOT_logical_heisenberg`, `surfaceCode_latticeSurgeryCNOT` |
| §4 state injection (corner injection, then growth) | **restricted** | Growth by merges: `grow_by_merge`, `SurfaceGateSet.growth_error_le`. The paper's corner-injection layout is not formalized (procedural). |
| §4 Hadamard (transversal `H` plus patch rotation) | **done** | `PatchRotation.hadamard`, `PatchRotation.rotation`, `PatchRotation.encodesOne_stages` (Gottesman's procedure, `L = 3`, `FT/PatchRotation.lean`) |
| §4 `T` and `S` gates via magic states | **done** | `surfaceCode_latticeSurgeryT`, `latticeSurgeryT_exact`, `latticeSurgeryS_exact`, `protocol_17_7` |
| Resource counts (`2d²`, `6d²`, `37d²`, `2d(3d+2)` and so on) | **excluded** | Counts. |
| Relation to defect-based computation | **excluded** | Prose comparison. |
| §5.1 rotated lattice: distance 3 with 9 data qubits; the table of stabilizers | **done** | `rotatedSurfaceCode m` (`Codes/Quantum/SurfaceCodes.lean`, `[[(2m+1)², 1, 2m+1]]`), `Rotated.rotatedCode`. The printed table was checked by hand (eight independent commuting checks on qubits 2, 4–10, 12; `X_2X_7X_{12}` logical). |
| §5.2 Experiment 1: Bell and GHZ states by successive splits of a `|+̄⟩` patch | **restricted** | Hadamard-basis form (rough splits) at the level of logical blocks: `LatticeSurgery.grownBlock_ket_zero_eq_ketX` (the `|0̄⟩` of a patch merged from two is `(|+̄ +̄_M⟩ + |−̄ −̄_M⟩)/√2`) and `grownBlock_grownBlock_ket_zero` (from three, the GHZ state with the frame of the two outcomes), `FT/LatticeSurgeryMergeIsometry.lean`. Not composed with the planar patch geometry; the computational-basis (smooth) form and `r > 2` splits are open (U14; `docs/paper-gaps/horsman_merge_logical_level.tex`). `zzMerge_fanout` is the merge analogue. |
| §5.3 Experiment 2: smallest planar CNOT, qubit counts | **excluded** | Counts. |
| Appendices A, B: distance-2 merge and split stabilizer tables | **excluded** | Illustrations of the general statements above, which cover them. |

## 7. Litinski (1808.02892v3)

| Item | Status | Library / reason |
|---|---|---|
| Pauli product rotations `P_φ = exp(−iPφ)`; Clifford gates as π/4 rotations, `T = Z_{π/8}` | **done** | `pauliRot`, `dense_of_clifford_le_of_pauliRot` (`FT/UniversalityPauliRotation.lean`); the calculus `FT/PauliRotationCalculus.lean` (`rot φ P = cos φ − i sin φ P`). Every Clifford is a phase times a product of π/4 Pauli rotations: `LitinskiNormalForm.exists_eq_smul_prod_rot` (via `hadamard_eq`, `cnot_eq`, `smul_rot_mul_rot_mul_rot`, `half_eq_exp_smul_rot`); `T = Z_{π/8}`: `LitinskiNormalForm.rot_toMatrix_Z` (`FT/LitinskiNormalForm.lean`). |
| `C(P_1, P_2)` as a product of π/4 rotations (Fig. 1) | **done** | `PauliRotationCalculus.multiControlled_eq_prod_rot` with two factors (three rotations by `±π/4`) |
| Commutation rules: `P_{π/4}` past `P'_φ` (commute: unchanged; anticommute: `P'_φ ↦ (iPP')_φ`); Clifford absorbed into a measurement | **done** | `PauliRotationCalculus.commute_rot_rot`, `rot_mul_rot_pi_div_four_of_anticommute`, `conj_rot_pi_div_four_of_anticommute`, `conj_pi_div_four_of_anticommute`, `conj_pi_div_four_of_commute`, `conj_rot`, `rot_mul_rot`, `smul_mul_mul_self` (`iPP'` squares to 1) |
| Normal form: every Clifford+T circuit with final `Z` measurements equals π/8 rotations followed by Pauli product measurements | **done** | `LitinskiNormalForm.litinski_normal_form` (arbitrary angles, Hermitian Pauli axes), `litinski_normal_form_cliffordT` (`t` rotations by π/8, `t` the `T` count): `eval c = C * rotProd R`, and the `Z`-measurement branches equal `C` times the branches of the commuting Hermitian Paulis `C† Z_i C`, with equal norms (`FT/LitinskiNormalForm.lean`). |
| Greedy layering algorithm; merging two equal π/8 rotations in a layer into a π/4 | **excluded** | Heuristic. The merging identity is trivial and is part of U2. |
| `P_{π/8}` by a `P ⊗ Z` measurement with `|m⟩`, an `X` measurement and a `P_{π/4}` correction on outcome `−1` | **done** | For any `P` with `P² = 1`: `PauliProductInjection.piEight_injection` (branch `P^b P_{−π/4}^a P_{π/8}`), `piEight_injection_corrected`, `piEight_injection_prob` (each branch `1/4`, `P` Hermitian) (`FT/PauliProductInjection.lean`); `latticeSurgeryT_exact` for `P = Z̄` |
| Pauli product measurements by multi-patch lattice surgery in 1 time step | **restricted** | Two-patch merges are done (§6). A `k`-patch product measurement through an ancilla patch is open (unit U18). Twist-based `Y` measurement is excluded (layout). |
| `Y_{π/4} = Z_{π/4} X_{π/4} Z_{−π/4}` | **done** | `PauliRotationCalculus.rot_pi_div_four_pauliY` |
| Data blocks (compact `1.5n+3`, intermediate `2n+4`, fast `2n+√(8n)+1` tiles; 9, 5, 1 time steps) | **excluded** | Layout. Internal inconsistency recorded in §8. |
| Patch rotation in 3 time steps | **restricted** | `PatchRotation.rotation` proves Gottesman's rotation (four ancillas); Litinski's corner-moving version is not formalized. |
| 15-to-1 circuit: encoding CNOTs commute through and cancel, leaving 11 `Z`-type π/8 rotations on 5 qubits | **done** | `TriorthogonalRotations.m15_rotation_form` (transversal π/8 rotations times the encoding map equal the encoding map times the column rotations of `M_15`), `m15_isTriorthogonal`, `m15_unit_columns`, `m15_card_rotations` (11), `rot_pi_div_eight_mulVec_xKet_zero` (unit columns absorbed into `\|m⟩`) (`FT/TriorthogonalRotations.lean`). `M_15` is Litinski's matrix; its identification with `QRM15` is not stated in Lean. |
| General translation: an `[[n,k]]` code with `m_x` `X`-stabilizers gives `n − m_x` rotations on `m_x + k` qubits | **done** | `TriorthogonalRotations.rot_Z_mul_encodeMat`, `prod_rot_Z_mul_encodeMat` (any binary matrix `M`: `Z_j`-rotations pass the encoding map `x ↦ xM` as rotations about `Z(M_{·j})`), `conjTranspose_encodeMat_mul_self` (an isometry for injective `M`), `card_compl_range` (`n − m_x` non-unit columns) (`FT/TriorthogonalRotations.lean`) |
| Triorthogonal matrices, puncturing, the matrices `G`, `G̃`, `M_15`, `M_14`, `M_20` | **restricted** | `TriorthogonalMatrix`, `QRM15`, `bravyiHaah` (`[[14,2,2]]` = BH14, `[[20,4,2]]` = BH20). The paper's mod-8/4/2 notion is not the library's (§8). `G` triorthogonal in Litinski's sense: checked. |
| 14-to-2 output error `7p²`; 20-to-4 `22p²` | **done** | `bravyiHaah_one_postSelected_expansion` (`7p²`), `bravyiHaah_two_postSelected_expansion` (`22p²`), each with an explicit `O(p³)` constant (`Codes/Quantum/BravyiHaahOutputErrors.lean`). **Local fix:** `22p²` is the probability that some output fails; each output has `13p²` (`bravyiHaah_two_postSelected_output_expansion`), not `5.5p²` (`docs/paper-gaps/litinski_twenty_to_four_output_error.tex`). |
| Semi-triorthogonal matrices; the Clifford correction by adding column pairs | **restricted** | Checked: the 24-column matrix is triorthogonal mod 2 only, and adding the 8 printed columns makes it triorthogonal mod 8/4/2 (row weights 16,16,16,8,8,8,8). The library uses a logical correction (`transversalSignedT`) and, for any triorthogonal (mod 2) matrix, a physical correction by `S` and `CZ` gates (`TriorthogonalMatrix.exists_diagCliffordGates_mulVec_gState`, U13), not Litinski's added column pairs. |
| Auto-corrected π/8 rotation; selective π/4 rotation (`\|0⟩`, `P ⊗ Y` measurement, then `X` or `Z` measurement) | **done** | Selective π/4: `PauliProductInjection.selective_piFour_X`, `selective_piFour_Z`, with probabilities. Auto-corrected: `correctedBranch_Z`, `correctedBranch_X` (every branch in closed form), `autoCorrected_eq` (every outcome yields `P^j P_{π/8}` with nonzero amplitude, the correction basis chosen by the first outcome) (`FT/PauliProductInjection.lean`). Branch probabilities of the composition are not stated. |
| Distillation cost formula, tile counts, benchmark table | **excluded** | Resource counts. Inconsistencies recorded in §8. |
| Concatenation: `35(35p³)³ = 1 500 625 p⁹` | **done** | Exact recursion `distill15Step_eq`, `distill15Err` trees, `tendsto_distill15Step_div_cube`; the arithmetic `35⁴ = 1 500 625` was checked. |
| 116-to-12 (`41.25p⁴`) and 912-to-112 (`10.63p⁶`) | **excluded** | Numbers quoted from another paper (Haah et al. 2018), not derived here. |
| `T`-count and `T`-depth trade-offs, units, time-optimal scheme, distributed computing | **excluded** | Resource engineering. |
| Teleportation through a gate `U` (Bell pair by `ZZ` measurement, Bell measurement) | **done** | `HierarchyTeleportation.gate_teleportation`, `teleportCorr_mem_hierarchy`, `compressed_teleportation` |
| Teleporting through a π/8 layer turns `P_{π/8}` into `P_{±π/8}` up to Pauli; post-corrected π/8 rotations | **done** | `PauliRotationCalculus.conj_rot_of_commute`, `conj_rot_of_anticommute`; the post-corrected rotation is `correctedBranch_X`/`correctedBranch_Z` read with the correction deferred: measuring the correction qubit in `X` gives `P_{−φ}`, in `Z` gives `P_{+φ}`, up to Paulis (`FT/PauliProductInjection.lean`). |
| Clifford+φ: `|φ⟩ = |0⟩ + e^{2iφ}|1⟩` consumed for `P_φ`, failure gives `P_{−φ}` and the correction cascade `P_{2φ}, P_{4φ}, …` | **restricted** | `MagicM.zz_teleportation_zero`, `zz_teleportation_one`, `phaseRot_two_mul_phaseRot_neg` for `P = Z` on one qubit. "8 `t_m` on average for 100 rotations" is excluded (numerics; consistent with `E[max of 100 geometric(1/2)] ≈ 7.98`). |
| Multi-controlled Paulis: `C(P_1, …, P_m)` is a product of `2^m − 1` rotations by `π/2^m`; rotation depth one | **done** | `PauliRotationCalculus.multiControlled_eq_prod_rot`, `card_rotations` (commuting factors, so depth one). **Local fix:** the printed index is off by one (§8; `docs/paper-gaps/litinski_multicontrolled_count.tex`). |
| Shorter measurements | **excluded** | Hardware trade-off. |
| Appendix A: surface-code implementation of initialization, measurement, two-patch surgery, boundary and corner moves | **restricted** | Merges, splits and moves are done (§6; `LatticeSurgeryMove.latticeSurgeryMove`, `FT/CodeDeformation.lean` `protocol_sound`). Twist defects and corner moves are not. |
| Appendix B: a patch with `2N + 2` corners encodes `N` qubits with boundary operators `X_1, X_1X_2, …, X_N` and `Z_1, …, Z_N, Z_1⋯Z_N` | **open** | Not in the units (geometric; low value until multi-patch surgery exists). |
| Appendix C: proof-of-principle device, `(3d−1)·2d = 6d² − 2d` qubits | **excluded** | Count (arithmetic checked: 48, 140, 280). |
| Appendix D: 7-to-1 `|Y⟩` distillation from the Steane code; 4 rotations | **done** | `Steane713.yLogicalErrProb_eq`, `yAcceptProb_eq`, `yLogicalErrProb_le` (`FT/SteaneYDistillation.lean`); `LatticeSurgery.steane_logicalZErrProb`. The rotation-circuit form is part of U7. |

## 8. Errors and imprecise statements in the sources

| Place | Printed | Correct | Library |
|---|---|---|---|
| EK, proof of Thm 1 | "`F` is finite, being a discrete subset of a compact group" | A discrete subset of a compact group need not be finite unless it is closed. The valid argument: the logical product group `G` is closed in the compact product group, hence compact; its identity component is open in `G`, so the quotient is finite. The rigorous version without Lie theory is in the library. | `finite_logicalQuotient` |
| EK, Lemma 2 | "logical operators in a Lie group form a Lie subgroup" | True by Cartan's closed-subgroup theorem (closedness from `PUP = UP`). Mathlib lacks Cartan for `U(d)`; the library uses `FT/ClosedSubgroupTangent.lean` instead. | `exists_mem_exp_of_tangent` |
| EK, Cor 1 | proof "by replacing subsystems with transversal parts" | Correct, but it needs one line: an operator `E` on one transversal part is a sum of products `⊗_b E_b` with each `E_b` on one subsystem of block `b`, and `Π^{⊗m} (⊗_b E_b) Π^{⊗m} = (∏_b c_b) Π^{⊗m}`, so `E` is detectable by linearity. | — (U1) |
| B–König, footnote | `|P_D| ≤ |P_{D−1}|^{2k} ≤ 2^{(2k)^D}` | False: for `k = 1`, `D = 2` it gives 16 < 24 = the size of the one-qubit Clifford group modulo phases. Correct: `|P_D/U(1)| ≤ (2 |P_{D−1}/U(1)|)^{2k}`. `U X_j U†` is determined modulo phase by its class, and the phase is fixed up to sign because the square is `I`. | `Clifford/HierarchyCount.lean`: `ncard_phaseClasses_hierarchy_add_two_le`, `not_ncard_le_printed_bound` |
| B–König, proof for `D > 2` | "`K_j` acts trivially on `∪ Λ_k`" from supports alone | A group commutator of local operators is not supported on the intersection of their supports in general (`CNOT_{12} CNOT_{23} CNOT_{12} CNOT_{23}` acts on qubits 1 and 3). The correct route: if `P` is a Pauli product then `supp(P V P†) ⊆ supp V`, and `K_j = (P_j† K_{j−1} P_j) K_{j−1}†` has support in `supp K_{j−1} ∩ B_{2ρ_{j−1}}(supp P_j)`, so the spread obeys `ρ_j ≤ 2ρ_{j−1} + O(1)`. | — (U15, U16) |
| B–König, Thm 1 | "`ξ, hr ≪ d^{1/D}`", "for all large enough `L`" | Asymptotic. A rigorous form replaces it by an explicit hypothesis: every set of diameter at most `c_D (hr + ξ)` is correctable. A sufficient condition is `(c_D (hr+ξ))^D < d`. | — (U15) |
| B–König, Cor 1 | `s_*` "is well defined" | Needs two facts not stated. (a) `G_{h,L}` is closed under inverses: the reversed adjoint circuit has the same depth and preserves the code space. (b) For `G ⊆ P_D`, if every positive word lies in `P_D` then so does `⟨G⟩`: the monoid is finite modulo phases, so inverses are positive powers. | — (U16) |
| B–Kitaev, §3 | "the group generated by `Λ(e^{−iπ/4})` and `Cl_1` is dense in `U(2)`" | False as stated, since the determinants lie in a finite group. Correct: dense modulo phases (its closure contains `SU(2)`). The same holds for `Λ(e^{−iπ/6})`. | `dense_closure_insert_of_not_mem` |
| B–Kitaev, §2 | "for any pairwise commuting stabilizers `S_1, …, S_k` there is a Clifford `V` with `V S_j V† = σ^z[j]`" | Needs independence: `−I ∉ ⟨S_j⟩` and the `S_j` independent. | `exists_clifford_conjAut_Z` (one operator) |
| B–Kitaev, §6 | `H`-type threshold `ε ≈ 0.141`, `F_H ≈ 0.927` | Numerical root. Rigorous: the unique root of `ε_out(ε) = ε` in `(1/8, 1/4)`, not in closed form. `F_H*` is a sufficient bound: `{F_H ≤ F_H*}` is strictly larger than the octahedron. | U11: root defined as `bk15Threshold`, in `(0.141, 0.142)` |
| B–Kitaev, §6 | exponents in `p_s` for the `H`-type code (`L_1`, `L_2` roles) | The two expressions are equal by the complement symmetry `L_1^⊥ = L_2 ⊕ [1]`, so the swap is harmless. | `QRM15.acceptProb_eq` |
| B–Kitaev, §3 | `H|Ψ₂⟩ = 2^{−1/2} e^{iγ}(|0⟩ + e^{−2iγ}|1⟩) = |A_{−π/6}⟩` | The last equality holds up to the global phase `e^{iπ/12}`; harmless. | `BravyiKitaevAngles.hadamard_gammaKet`; `docs/paper-gaps/bravyi_kitaev_t_gadget_phase.tex` |
| B–Haah, §2 | `S = exp(iπZ/4)` | Wrong sign. `S ∝ exp(−iπZ/4) = e^{−iπ/4} diag(1, i)` is needed so that `T² = S` and `A = e^{−iπ/4} S X` fixes `|A⟩`. Checked by explicit computation. | `MagicM.vGate_mulVec_magicM` |
| B–Haah, §1 | "Reichardt: `|A⟩` is distillable iff `⟨A|ρ|A⟩ > 0.854`" | Holds only for states diagonal in the `|A⟩` basis; `T`-type states with low fidelity to `|A⟩` still give UQC. | — |
| B–Haah, §6 (conjecture `γ ≥ 1`) | "`α ≥ d`" | Unsupported. The sound part is a lemma: if inputs fail independently with probability `p` and the protocol accepts the all-failed input with probability 1, then `ε_out ≥ p^C` with `C` the number of inputs, so `C ≥ log(1/ε)/log(1/p)`. | `Codes/Quantum/DistillationCostBound.lean`: `DistillationCost.pow_card_le_errRate`, `log_div_log_le_card`, `CSSCode.pow_card_le_logicalZErrRate` |
| Gidney et al., cultivation | `H_XY^{⊗n}` is the logical `H_XY` of a color code | `H_XY X H_XY = Y`, `H_XY Z H_XY = −Z`, `X^{⊗w}Z^{⊗w} = (−i)^w Y^{⊗w}`. So `H_XY^{⊗n}` maps the face check `X(f)` to `i^{|f|} X(f) Z(f)`. It preserves the code with `+1` signs iff `|f| ≡ 0 (mod 4)` for every face; faces of weight 6 need a `Z(c)` correction with `c · f ≡ |f|/2`. (The paper's own errata discuss this.) | — (U8) |
| Horsman, eq. `stabrep` | `α|φ⟩ + (−1)^M β|φ̄⟩ = α'|ψ⟩ + (−1)^M β'|ψ̄⟩` | For `M = 1` the two sides differ by a logical `Z^M`; they are equal only after the Pauli-frame correction. | `latticeSurgeryCNOT_exact` (frame explicit) |
| Horsman, eq. `mergstate` | normalization `1/√2` | Outcome-dependent: the factor is `1/√(prob(m))`, with `prob(m) = |α α'|² + |β β'|²` for `m = 0`; `1/√2` only for special inputs. | `zzMerge_action_on_basis` (unnormalized) |
| Horsman, §3 smooth merge | overline "denotes `σ_x`" | Should be `σ_z` for the smooth merge. | — |
| Horsman, §3 | intermediate qubits "in `|+⟩_L`" | Physical `|+⟩` (or `|0⟩`) qubits; they carry no logical qubit. | `roughMerge_Z_check` |
| Litinski, §3.2 (puncturing) | "puncturing an `a × b` triorthogonal matrix `k` times yields `m_x = b − k` and `n = a − k`" | Swapped. For an `a × b` matrix (`a` rows), `n = b − k` and `m_x = a − k`; for `G̃` (5 × 16, `k = 1`): `n = 15`, `m_x = 4`. | — |
| Litinski, §3.2 (terminology) | "triorthogonal" = row weights ≡ 0 mod 8, pairs mod 4, triples mod 2, citing Bravyi–Haah | Bravyi–Haah's triorthogonality is the mod-2 condition, which Litinski calls "semi-triorthogonal". Litinski's condition is strictly stronger (no Clifford correction is needed). | `TriorthogonalMatrix` (mod 2) |
| Litinski, §3.2 | 20-to-4: "`22p²`; treating it as `5.5p²` per magic state" | `22p²` is the probability that some output fails (checked). The marginal error of each output is `13p² = (1+3k)p²` (checked: 13 undetected weight-2 patterns per output). `5.5 = 22/4` is neither marginal nor total. | `bravyiHaah_two_postSelected_expansion`, `bravyiHaah_two_postSelected_output_expansion`; `docs/paper-gaps/litinski_twenty_to_four_output_error.tex` |
| Litinski, §3.3 | success probability `∼(1−p)^n` "since any error will result in failure" | Errors of logical type are accepted. For 15-to-1 the exact acceptance under `Z` noise is `(1 + 15(1−2p)^8)/16 > (1−p)^{15}`; `(1−p)^n` is the leading-order value. | `QRM15.acceptProb_eq` |
| Litinski, §3.3 | `1.5(m_x+k)+4` tiles; 15-to-1 uses 11 tiles (`121d³`); 20-to-4 `238d³`; 116-to-12 "44 tiles" | The formula gives 11.5, 14.5 and 47.5 tiles, not the 11, 14 and 44 used. The table entries are per block (11·11, 14·17), while eq. `distcost` is per output state. | excluded |
| Litinski, §2 vs Fig. 11 caption | intermediate block "`2n + 4` tiles" | The caption says `2.5n + 4`. | excluded |
| Litinski, §6.1 | "any multi-controlled Pauli gate with `n` controls can be constructed from `2^n − 1` `P_{π/2^n}` rotations" | With `n` controls (that is, `m = n+1` Pauli factors): `2^{n+1} − 1` rotations by `π/2^{n+1}`. From `C(P_1..P_m) = exp(iπ ∏_j (1−P_j)/2)` = `exp(iπ 2^{−m} Σ_{S ⊆ [m]} (−1)^{|S|} P_S)` up to a global phase. The figure caption "15 `π/15` rotations" should be `π/16`. | `PauliRotationCalculus.multiControlled_eq_prod_rot`, `card_rotations` |

Physics-style proofs and what a rigorous finite-dimensional version needs:

- **Eastin–Knill.** It needs neither Lie groups nor Cartan in Mathlib. The library's version
  is already rigorous.
- **Bravyi–König.** It needs no Lie theory. It needs:
  - a support-propagation predicate for unitaries (open);
  - the cleaning lemma and the union lemma (have);
  - a correctable partition of the lattice: in 2D the ABC partition of
    `Stabilizer/BPT/Lattice.lean`; for general `D`, an explicit cubical colouring (U16);
  - "commutes up to phase with every Pauli ⇒ Pauli up to phase" (have, as the `k = 1` case of
    `mem_hierarchy_succ_iff_commutator`);
  - "`P_1 · P_j ⊆ P_j`" (have, the hierarchy closures in `Clifford/Hierarchy.lean`);
  - a lemma that an operator supported on a correctable set acts on the code space as a
    scalar. That lemma follows from the Pauli-level definition by expanding in the Pauli basis
    (`StabCode.toMatrix_mem_detectable_iff`).
- **Bravyi–Kitaev density claims.** These need no compact-Lie machinery for one-qubit extra
  gates (`UniversalityGeneral`). A general multi-qubit non-Clifford gate would need Cartan or
  Nebe–Rains–Sloane; this is noted in `FT/UniversalityPauliRotation.lean` and none of the
  seven papers needs it.
- **Distillation analyses.** These are finite-dimensional and exact. The "thresholds" are
  roots of explicit polynomials, and only brackets are formal.

## 9. Units of work

Ordered by value over cost. Paths are under `FTQCLean/FTQCLean/`. "Builds on" lists declarations
read in this audit.

| Unit | Source | Precise statement | Target file | Builds on | Size | Depends on |
|---|---|---|---|---|---|---|
| U1 Eastin–Knill for several blocks (**done**) | EK Cor 1 | For a code `Q ⊆ ⊗_i X_i` with `Q.DistGE 2` and `dim Q ≥ 2`, and `m ≥ 1` blocks, the group of unitaries `⊗_i V_i` with `V_i` on the transversal part `(X_i)^{⊗m}` that preserve `Q^{⊗m}` is finite modulo the scalar kernel and its logical action is not dense in `U(Q^{⊗m})`. Proof: `Q^{⊗m}`, viewed over the parts `i`, has `DistGE 2` by the linearity argument of §8; then apply `finite_logicalQuotient`. | `FT/EastinKnill.lean` (new section) or `FT/EastinKnillBlocks.lean` | `finite_logicalQuotient`, `not_dense_logicalAction`, `QCode.DistGE` | S | — |
| U2 Pauli-rotation calculus (**done**) | Litinski §2 Figs 1, 4; §6.1 Figs 27–28 | (a) For commuting Hermitian Paulis `P, P'`, `P_{π/4} P'_φ = P'_φ P_{π/4}`; for anticommuting ones, `P'_φ P_{π/4} = P_{π/4} (iPP')_φ`, with `iPP'` a Hermitian Pauli. (b) `P_φ P_ψ = P_{φ+ψ}`. (c) For pairwise commuting Hermitian Paulis `P_1..P_m` with `∏`-independent products, `C(P_1,…,P_m) := 1 − 2∏_j (1−P_j)/2 = e^{iθ_0} ∏_{∅≠S⊆[m]} (P_S)_{(−1)^{|S|+1} π/2^m}`, the factors commuting. (d) `Y_{π/4} = Z_{π/4} X_{π/4} Z_{−π/4}`. | `FT/PauliRotationCalculus.lean` | `UniversalityPauliRotation.pauliRot` (`P_φ = pauliRot (−φ) P`), `Pauli.toMatrix`, Pauli commutation lemmas | S/M | — |
| U3 Triorthogonal matrices without the independence hypothesis (**done**) | BH Def 1, Lemma 1, Lemma 3rows, §Linear equations | (a) For `G` (rows split into odd `G_1`, even `G_0`) with all pairwise and triple overlaps even, the rows of `G_1` are linearly independent and (ii)–(iv) of Lemma 1 hold; build `TriorthogonalMatrix` from these data. (b) If `G` has no zero column, `G_1 ≠ ∅`, and `G_0` has at most two rows, then `G_0` has a zero column (so the code has distance 1). (c) Triorthogonality is equivalent to the linear system in the column multiplicities `N_x mod 2`. | `Codes/Quantum/MagicFactories.lean` or `Codes/Quantum/Triorthogonal.lean` | `TriorthogonalMatrix`, `linearIndependent_G₀`, `toCSSCode` | S | — |
| U4 Octahedron and magic-state counts (**done**) | BK §1, Thm (Gottesman–Knill), Def magic | (a) A one-qubit density matrix with Bloch vector `r` is a convex combination of the six Pauli eigenprojectors iff `|r_x|+|r_y|+|r_z| ≤ 1`. (b) Its orbit under `Cl_1` modulo phases has 8 elements for `|T⟩` and 12 for `|H⟩`, in bijection with the 3-fold and 2-fold symmetry axes of the octahedron. | `Codes/Quantum/MagicPolytope.lean` | `Clifford` one-qubit group, `MagicTwirl.rGate`, `uT` | S | — |
| U5 Corrected hierarchy cardinality (**done**) | B–König footnote | For `k` qubits, `|C_D / U(1)| ≤ (2 |C_{D−1}/U(1)|)^{2k}`, and in particular `|C_2/U(1)| ≤ (2·4^k)^{2k}`. Witness that the printed bound fails at `k = 1`, `D = 2` (`|C_2/U(1)| = 24 > 16`). | `Clifford/HierarchyLevels.lean` | `hierarchy_finite_mod_phase`, `mem_hierarchy_succ_iff_commutator` | S | — |
| U6 A lower bound on distillation cost (**done**) | BH §6 (sound part of the `γ ≥ 1` argument) | Let a protocol take `C` inputs, each independently bad with probability `p ∈ (0,1)`. If the all-bad input is accepted with a bad output with probability 1 (a hypothesis on the protocol's combinatorial model, as `Distillation.combine`), then `ε_out ≥ p^C / P_acc ≥ p^C`, so `C ≥ log(1/ε_out)/log(1/p)`. | `Codes/Quantum/MagicFactories.lean` | `CSSCode.acceptProb`, `CSSCode.logicalZErrProb` | S | — |
| U7 Magic-state consumption for Pauli products (**done**: `FT/PauliProductInjection.lean` has the injection, the selective `P_{π/4}`, and the auto- and post-corrected compositions (`autoCorrected_eq`); `FT/TriorthogonalRotations.lean` has the rotation form for any binary matrix and `M_15` (`m15_rotation_form`); still open: branch probabilities of the corrected compositions, the Steane 7-to-1 rotation form, and the Lean link `M_15` ↔ `QRM15`) | Litinski §2 Fig. 3; §3.4 Fig. 12a–b; §5 post-corrected rotations; App. D | For a Hermitian Pauli `P` on `n` qubits and `|m⟩ = |0⟩ + e^{iπ/4}|1⟩`: measuring `P ⊗ Z` (outcome `a`) and then `X` on the ancilla (outcome `b`) yields `P^b (P_{π/4})^a P_{π/8} |ψ⟩`, each branch with probability 1/4. The same with `|0⟩` and `P ⊗ Y`, then `X` or `Z`, gives the selective `P_{π/4}` or the identity. The auto-corrected and post-corrected rotations are compositions of these. Also: `Q P_φ Q† = P_{±φ}` for Paulis `Q`. Also: the rotation form of an `[[n,k]]` code with transversal `T`: `n − m_x` rotations on `m_x + k` qubits, for `QRM15` (11 rotations on 5 qubits). | `FT/PauliProductInjection.lean` | `Pauli.measProj`, `LatticeSurgery.latticeSurgeryT_exact` (the case `P = Z`), `pauliRot`, `DistillationHilbert.protocol132_output` | S/M | U2 |
| U8 Transversal `H_XY` on color codes and the cultivation check | Gidney et al. §2.3, errata | (a) For a 2D color code (`ColorComplex2D`) with `+1` checks `X(f)`, `Z(f)`: `H_XY^{⊗n}` maps the code space to itself iff `|f| ≡ 0 (mod 4)` for every face; in general, for `c` with `c · f ≡ |f|/2 (mod 2)` for all faces, `Z(c) H_XY^{⊗n}` preserves the code and acts as the logical `H_XY` (up to a logical Pauli fixed by `c`). (b) GHZ-controlled measurement: on `|GHZ⟩_a ⊗ |ψ⟩`, applying `C(a_i → H_XY on qubit i)` for all `i` and measuring the GHZ parity measures the logical `H_XY`. (c) `CNOT_{p→d}(|+⟩_p ⊗ |ψ⟩_d)` is invariant under swapping `p` and `d`. | `Stabilizer/ColorCodeHXY.lean` | `ColorComplex2D`, `tri7`, `tri17`, `transversalAltS`, `Pauli.measProj` | M | — |
| U9 Exact output errors of the Bravyi–Haah family (**done to order `p²`** for every `k`, in `Codes/Quantum/BravyiHaahOutputErrors.lean`: `bravyiHaah_card_logical`, `bravyiHaah_card_output` and the expansions; the exact MacWilliams expressions are open) | BH §4–§5; Litinski §3.2 | For `bravyiHaah m` with `k = 2m` and independent `Z` noise of rate `p`: `P_s = 1 − (8 + 3k) p + O(p²)`. The probability that output `a` is wrong given acceptance is `q_a = (1 + 3k) p² + O(p³)`. The probability that some output is wrong is `c_k p² + O(p³)`, with `c_k` the number of undetected weight-2 logical patterns. Exact values: `c_2 = 7`, `c_4 = 22`, marginal 13 for `k = 4`. The exact rational expressions come from the MacWilliams identity for `G_0^⊥`. | `Codes/Quantum/MagicFactories.lean` (new section) | `bravyiHaah`, `bhG₁`, `bhG₀`, `CSSCode.acceptProb`, `CSSCode.logicalZErrProb`, `bravyiHaah_logicalZErr_le` | M | U3 |
| U10 Litinski normal form (**done**: `FT/LitinskiNormalForm.lean`, `litinski_normal_form`, `litinski_normal_form_cliffordT`, `exists_eq_smul_prod_rot`) | Litinski §2 | Every circuit of Clifford gates and `T` gates on `n` qubits followed by `Z` measurements of all qubits has the same outcome distribution as `t` rotations `(P_j)_{π/8}` (with `t` the `T` count) followed by measurements of `n` commuting Hermitian Pauli products `C† Z_i C`. Every Clifford is a product of π/4 Pauli rotations up to phase. | `FT/PauliRotationCalculus.lean` | U2, `Clifford.exists_of_tableau`, `SimTableau` | M | U2 |
| U11 Bravyi–Kitaev Theorems 1 and 2, assembled (**done as restricted**: `FT/BravyiKitaevThresholds.lean`; thresholds, recursion and convergence proved, the `T`-type recursion at the density-matrix level; composition into one Clifford protocol and the universality conclusion not combined, `docs/paper-gaps/bk_thresholds_assembly.tex`) | BK Thm 1, Thm 2 | (T) If `F_T(ρ)^2 > (1 + √(3/7))/2` then for every `δ > 0` there are `N` and an adaptive Clifford protocol on `ρ^{⊗N}` producing, with positive probability, a state `δ`-close to `|T⟩⟨T|`. (H) The same for `F_H(ρ)^2 > 1 − ε_H`, where `ε_H` is the unique fixed point of `distill15Step` in `(1/8, 1/4)` (with `ε_H` defined as that root, not as `0.141`). Combined with density, this gives universality. | `Codes/Quantum/Distillation.lean` (new section) | `twirlR_eq_faceState`, `twirlT_eq_zError`, `protocol135Output_eq`, `distill15Step_eq`, `distill15Step_lt_iff`, `cliffordT_dense_specialUnitaryGroup` | M | — |
| U12 Angle gadgets of Bravyi–Kitaev ((a), (b) **done** in `FT/BravyiKitaevAngles.lean`; (c) open) | BK §3 | (a) `H K |H⟩ = e^{iπ/8} |A_{−π/4}⟩` (in BK's conventions). (b) From two `T`-type states, Clifford operations and a measurement produce `|A_{−π/6}⟩` (BK eq. before `Λ(e^{−iπ/6})`), with the success probability computed. (c) Repeating the one-step gadget gives exponents `p_1, p_2, …` performing a simple random walk; for `θ = 2π a/q` the walk lives on `ℤ_q`, hits `1` almost surely, and `P(T > N) ≤ C ρ^N` with `ρ < 1` explicit; for general `θ`, `P(T > N) ≤ c N^{−1/2}`. | `FT/MagicM.lean` or `Codes/Quantum/MagicAngles.lean` | `MagicM.aState`, `phaseRot`, `zz_teleportation_one` | S/M | — |
| U13 Bravyi–Haah Lemma 2 with a physical correction (**done**: `Codes/Quantum/TriorthogonalClifford.lean`, `TriorthogonalMatrix.exists_diagCliffordGates_mulVec_gState`; the clause `U = I` under Litinski's mod 8/4/2 conditions is not restated for the gate list) | BH Lemma 2; Litinski §3.2 | For a triorthogonal `G`, there is a diagonal Clifford `U`, a product of `CZ` gates and `S` gates determined by the pair and single overlaps mod 4 and 8, with `U T^{⊗n} |G⟩ = |A^{⊗k}⟩`. If the weights satisfy Litinski's mod 8/4/2 conditions, `U = I`. | `Codes/Quantum/MagicFactories.lean` | `transversalSignedT`, `IsStabilizerBalanced`, `transversalSignedT_mulVec_logicalBasis` | M | U3 |
| U14 GHZ by splitting; merge as an isometry (**partly done**: `FT/LatticeSurgeryMergeIsometry.lean`, the rough merge as an isometry and the Hadamard-basis Bell and three-party GHZ states, at the level of logical blocks; the planar-patch composition, the smooth form and `r > 2` splits are open) | Horsman §5.2, eq. `ems` | Splitting a `|+̄⟩` patch of `surfaceCode` along a smooth cut, with outcome-dependent frame, gives the logical Bell state; `r` successive splits give `GHZ_{r+1}`. For outcome `m`, `ZZ`-merge followed by the merged-code identification is the map `α|0̄⟩⊗α'|0̄⟩ + … ↦ (α α'|0̄⟩ + (−1)^m β β'|1̄⟩)` up to the explicit normalization `prob(m)^{−1/2}`. | `FT/LatticeSurgery.lean` (new section) | `zzMerge_action_on_basis`, `zzMerge_fanout_superpos`, `mergeStab`, `roughSplit_iff` | S | — |
| U15 Bravyi–König in two dimensions | B–König Thm 1 (`D = 2`) and its general form | Define `IsLocalityPreserving U ρ`: for every operator `O` supported on `A ⊆ Fin L × Fin L`, `U O U†` is supported on `B_ρ(A)`; a depth-`h` circuit of range-`r` gates satisfies it with `ρ = hr`. Let `S₁`, `S₂` be stabilizer codes on `Fin L × Fin L` with `IsLocal2D` generators of diameter `≤ ξ`, every set of diameter `≤ c(ρ + ξ)` correctable for both, and `U Π_1 U† = Π_2`. Then `J₂† U J₁ ∈ Clifford.hierarchy 2` up to phase. | `Stabilizer/BPT/TopologicalGates.lean` | `IsCorrectable.exists_mul_support_subset_compl`, `IsCorrectable.union`, `isCorrectable_latticeRect_square`, `StabCode.toMatrix_mem_detectable_iff`, `mem_hierarchy_succ_iff_commutator` | L | — |
| U16 Bravyi–König in `D` dimensions, and Corollary 1 | B–König Thm 1, Cor 1 | Same hypotheses on `Fin L^D` with correctability at diameter `c_D (ρ + ξ)`: `J₂† U J₁ ∈ C_D`. Partition: colour `x` by the number of coordinates within `w` of a grid hyperplane mod `R`; each colour class splits into components of diameter `O(R)` separated by more than `ξ`, so it is correctable by the union lemma. Corollary: for codes with fixed `k`, the group generated by such `U` lies in `C_D`. | `Stabilizer/BPT/TopologicalGates.lean` | U15, `isCorrectable_biUnion`, `hierarchy_finite_mod_phase` | L | U15, U5 |
| U17 Bravyi–Kitaev Lemma CSS=CSS | BK §6 | For anticommuting Hermitian unitaries `A, B` with `A² = B² = I` and `L_A ⊥ L_B`, the decomposition of `(ℂ²)^{⊗n}` into syndrome spaces of `CSS(A, L_A; B, L_B)` is the image of that of `CSS(X, L_A; Z, L_B)` under `V^{⊗n}` for `V` with `V X V† = A`, `V Z V† = B`. For `QRM15`, measuring the `A`-rotated syndrome on `ρ^{⊗15}` is the protocol of BK §6. | `Codes/Quantum/DistillationHilbert.lean` | `CSSCode.projector_eq_projX_mul_projZ`, `protocol132_output` | M | — |
| U18 Multi-patch lattice surgery | Litinski §2 Fig. 5, App. A | For `k` surface-code patches and an ancilla region prepared in `|+⟩`, a certified sequence of rounds (`CodeDeformation.ProtocolOK`) measures `⊗_j Z̄_j`; the measured value is the product of the new checks. State it for any number of patches arranged along an ancilla strip, at least for `Z̄` boundaries. | `FT/LatticeSurgeryMulti.lean` | `CodeDeformation.step_sound`, `protocol_sound`, `surfaceMerge_seam_prod_eq_ZZ` | M/L | — |
| U19 Hilbert-space Bravyi–Haah subroutine | BH §4 | For a triorthogonal `G` and inputs `ρ^{⊗n}` with `ρ` `A`-diagonal of error `p`, the accepted output of the subroutine is `ρ_out = Σ_x q_x |A_x⟩⟨A_x|` with `q_x` given by the enumerator of U9, as a Kraus-form identity generalizing `protocol132Kraus_mulVec_of_local`. | `Codes/Quantum/DistillationHilbert.lean` | `protocol132Kraus_mulVec_of_local`, U13, U9 | L | U9, U13 |
| U20 The 49-qubit triorthogonal code (**done**: triorthogonality and distance 5 in `Codes/Quantum/BH49.lean`; `W_49`, `1411` and the `p⁵` expansions in `Codes/Quantum/BH49Enumerator.lean`) | BH §App 49-to-1 | The printed `G` of the `[[49, 1, 5]]` code is triorthogonal, the code has distance 5, and its `X`-weight enumerator is `W_49` (sum `2^13`). The output error is `c p^5 + O(p^6)` with the printed `c`. | `Codes/Quantum/BH49.lean` | U3, `TriorthogonalMatrix`, `CSSCode` distance lemmas | M | U3 |

## 10. Summary counts

| Paper | done | restricted | open | excluded |
|---|---|---|---|---|
| Eastin–Knill | 6 | 2 | 0 | 1 |
| Bravyi–König | 9 | 1 | 7 | 1 |
| Bravyi–Kitaev | 13 | 4 | 3 | 2 |
| Bravyi–Haah | 10 | 0 | 1 | 2 |
| Gidney–Shutty–Jones | 0 | 0 | 4 | 5 |
| Horsman et al. | 9 | 2 | 0 | 5 |
| Litinski | 15 | 6 | 1 | 7 |
| **Total** | **62** | **15** | **16** | **23** |

The counts are of table rows in §1–§7. Errors and imprecisions recorded in §8: 27 rows.
