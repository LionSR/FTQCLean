# Coverage of Trivedi's course notes on quantum error correction and fault tolerance

**Status.** Ledger, item by item, for the formalization of R. Trivedi's lecture notes. Sources,
in `References/Trivedi/` (see `manifest.json` there):

* NAT3045 *Quantum error correction and fault tolerance* (Summer 2026),
  `NAT3045-2026/`: Preliminaries_Quantum_Information.pdf (11 pp.),
  Part_1_Error_correction_fundamentals.pdf (18 pp.), Part_2_Designing_error_correcting_codes.pdf
  (35 pp.), Part_3_Encoded_computation_and_Fault_tolerance.pdf (27 pp.);
* NAT7038 *High-rate codes* (Winter 2026), `NAT7038/`: Recap_of_Quantum_Error_Correction.pdf
  (9 pp.), Hypergraph_product_codes.pdf (7 pp.), Quantum_Tanner_codes.pdf (2 pp.).

Line numbers are those of the text extracted by `pdftotext -layout` (one line per printed line,
page headers included); labels are the notes' own. The NAT3045 notes of Summer 2025
(`NAT3045-2025/Notes_*.pdf`) are an earlier version of the same course: every numbered item of
them reappears, renumbered, in the 2026 notes, and they are covered through the 2026 rows. The
lecture slides, tutorials and practice exams are not covered. The errors
found in the notes are listed under "Errors in the notes", and the main exclusions under
"Excluded items".

Audit revision: `1d4971d` (2026-12-09). Names below were read at that revision; every **done**
row was checked against the Lean statement, not the name.

Status values: **done** (a Lean statement with no hypothesis absent from the source statement;
the declaration is named), **restricted** (a Lean statement with an extra hypothesis or for a
sub-case; the restriction is named), **open** (nothing), **excluded** (not a mathematical claim;
reason given). A row whose printed claim is false and whose Lean statement is the corrected one
is **done** with the correction named, when "Errors in the notes"
records it; a degenerate case (zero code, empty family) excluded by a
library convention is not a restriction.

Status count (recounted by script on 2026-12-30): 257 rows of the tables under
"Section-by-section status", one status per row; **done** 239, **restricted** 1, **open** 0,
**excluded** 17.

## Errors in the notes

| Place | Printed | Correct | Library | Note |
|---|---|---|---|---|
| Part 1, Thm 2.5 | degenerate iff the matrix `C` has full rank | degenerate iff `rank C < m` | `QCode.isDegenerate_iff_rank_lt` | — |
| Part 1, Prop 3.9 | Hamming code is `[2^r−1, 2^r−r−1, 3]` for all `r` | needs `r ≥ 2` | `binaryHammingCode_hasParams` | — |
| Part 1, Thm 4.3(a) | `−I ∉ S(C)` | fails for `C = 0` | `neg_one_mem_pauliStabilizer_iff` | — |
| Part 1, proof of Thm 4.12 | `|Z(S)| = 4·2^(2n+r)` | `4·2^(n+k)` | `card_normalizer` | — |
| Part 2, §3 | concatenated distance `> d₁d₂` | `≥ d₁d₂` | `StabCode.DistGE.concat` | — |
| Part 2, Thm 6.7 | check weight ≤ max of the classical weights | ≤ sum of a row and a column weight | `rowWeightLe_hgpHX` and its three companions | `docs/paper-gaps/trivedi_hgp_check_weight.tex` |
| Part 2, §6.4 | `n_Q = 2n(n−k)` | `n_Q = n² + (n−k)²` | `hgp_self_of_linearIndependent` | `docs/paper-gaps/trivedi_hgp_transpose_choice.tex` |
| Part 1, Thm 2.10 | any two codewords | normalized codewords (the proof uses unit norm) | `QCode.DistGE.regionMatrix_eq_of_card_le` | `docs/paper-gaps/trivedi_local_indistinguishability_normalization.tex` |
| Part 2, §2.3 | every syndrome has a preimage of weight `≤ d/2` | false in general; a decoder returning a word no heavier than the error suffices | `CSSCode.exists_toMatrix_mulVec_eq_of_two_mul_lt` | `docs/paper-gaps/trivedi_css_low_weight_preimage.tex` |
| Part 2, §4.1 | the classical toric codes have distance 4 | `min(4, L)` (only the upper bound is formalized) | `minDist_ofCheck_starCheck_le` | `docs/paper-gaps/trivedi_classical_toric_distance.tex` |
| Part 2, §5.6 | rotated code before boundary checks has `d = 2` | `d = 1` (a corner qubit lies in one face) | `distance_rotatedBulkCode` | `docs/paper-gaps/trivedi_rotated_bulk_distance.tex` |
| Part 2, Thm 6.7 | `k = k_A k_B + k_Aᵀ k_Bᵀ` | `k_A k_Bᵀ + k_Aᵀ k_B` | `numLogical_toCSS_product` | `docs/paper-gaps/trivedi_hgp_logical_count.tex` |
| Part 3, §2 | outcome `−1` of the `ZZ`-measurement protocol gives `R_θ|ψ⟩` | `e^{iθ} R_{−θ}|ψ⟩` | `zz_teleportation_one` | `docs/paper-gaps/trivedi_zz_teleportation_phase.tex` |
| Recap, (3.2) | `k/n > 1 − (log₂ Vol − 1)/n` | `k ≥ n − 1 − log₂ Vol` | `LinearCode.varshamov_clog` | `docs/paper-gaps/trivedi_varshamov_form.tex` |
| HGP notes, (2.6) | `C₁ ⊗ C₂` as the set of pure tensors | their span | `LinearCode.productCode` | `docs/paper-gaps/trivedi_product_code_span.tex` |
| HGP notes, §3.1 | `C_B = Cᵀ` with `k_Q = k²` | `C_B = Cᵀ` gives `k_Q = 0`; `k²` holds for `C_B = C` | `numLogical_hgp_transpose_eq_zero`, `hgp_self_of_linearIndependent` | `docs/paper-gaps/trivedi_hgp_transpose_choice.tex` |
| HGP notes, Lemma 3.1 proof | `H = [A Q]`, `P` of size `n × r` | after a column permutation; `P` is `n × (n−r)` | `add_hgpZDecoder_mem_C_Z` | `docs/paper-gaps/trivedi_hgp_decoder_matrices.tex` |
| Quantum Tanner notes, §1 | B-edges `((g,10),(gb,11))` | `((g,01),(gb,11))` | `LeftRightCayley.edgesB` | `docs/paper-gaps/trivedi_left_right_cayley_edges.tex` |
| Part 3, §1.3 | `(t+1)^L ≥ log T / log(p/p_th)`, `n^{(t+1)^L}` qubits | `(t+1)^L ≥ log(T p_th/ε) / log(p_th/p)`; `n^L` qubits per logical qubit, polylogarithmic overhead | `tvDist_le_of_pow_ge`†, `exists_level_tvDist_le_and_card_le`† | `docs/paper-gaps/trivedi_concatenation_levels.tex` |
| Preliminaries, Def 1.3 | `P_i P_j = δ_ij I`, "positive-definite" | `δ_ij P_i`, positive semidefinite | — | — |
| Preliminaries, Def 1.7 | fidelity as `min |⟨ψ_ρ|ψ_σ⟩|²` over purifications | `max`, unsquared (to agree with Thm 1.8) | — | — |

These are typos or slips with an evident correction; each is handled as a local fix in the
docstring of the declaration concerned. Where the formal statement differs from the printed one,
the note in `docs/paper-gaps/` records the deviation. A row without a note is either a slip in a
proof that no statement inherits, a printed claim whose formal statement follows Gottesman's
book (and carries the book's own erratum, if any), or a Preliminaries item that belongs in
QICLean. Part 3 §2.3, transversal `V` on codes of length `7 (mod 8)`, is recorded in
`docs/paper-gaps/trivedi_transversal_v.tex`.

## Excluded items

| Item | Reason |
|---|---|
| Part 1 §1.1–1.2 explicit recovery circuits `U`, `E_X`, `E_Z` with ancillas | The library states recovery by Kraus families; the circuit pictures carry no further statement. Reconsider when a circuit layer exists |
| Part 2 §5.5 topological rules (i)–(iv) | Stated informally in the notes, without a definition of the class of lattices they apply to |
| Part 2 §6.3 and Recap §4, random regular graphs have `λ₂ ≲ 2√(Δ−1)`; Recap Lemma 3.1, Ramanujan graphs exist | Quoted without proof; enters as a hypothesis |
| Part 3 remark, Clifford circuits of `O(n²/log n)` gates | Quoted without proof |

## Section-by-section status

Declarations are in `FTQCLean/` unless marked (QICLean), which means
`.lake/packages/QICLean/QICLean/`.

### Preliminaries, §1.1 States and measurements

| Item | Status | Library / reason |
|---|---|---|
| L21–36, mixed states as density matrices; motivation | **excluded** | Motivation; density matrices are the library's `Matrix.PosSemidef` with unit trace |
| Def 1.1 (L37), purification | **done** | `IsPurification`, `exists_purification` (QICLean `Channel/Distance/Fidelity.lean`) |
| Thm 1.2 (L49), Uhlmann: two purifications differ by a unitary on the environment | **done** | `partialTraceRight_eq_iff_exists_unitary`†, `isPurification_iff_exists_unitary`† (QICLean) |
| L62, every state has a purification with environment of the same dimension | **done** | `exists_purification` (QICLean) |
| Def 1.3 (L84), projective measurement | **done** | PVM (QICLean `Channel/POVM/PVM.lean`); the printed `P_iP_j = δ_ij I` is a typo for `δ_ij P_i` |
| Def 1.4 (L116), POVM | **done** | `POVM` (QICLean `Channel/POVM/Basic.lean`) |
| Thm 1.5 (L125), Naimark dilation | **done** | `exists_naimark_dilation`, `naimark_recovers_povm` (QICLean) |

### Preliminaries, §1.2 Distances between states

| Item | Status | Library / reason |
|---|---|---|
| Def 1.6 (L153), fidelity of pure states | **done** | `pureFidelity`† (QICLean) |
| Def 1.7 (L159), fidelity as an optimum over purifications | **done** | `isGreatest_norm_star_dotProduct_purification`† (QICLean); the printed `min` and square are slips for `max`, unsquared (see "Errors in the notes") |
| Thm 1.8 (L166), Uhlmann's formula `F = ‖√ρ√σ‖₁` | **done** | `isGreatest_norm_star_dotProduct_purification`†, `norm_star_dotProduct_le_rootFidelity`† (QICLean) |
| L171, Bhattacharyya coefficient as classical fidelity | **done** | `bhattacharyya`† (QICLean `Channel/POVM/FuchsCaves.lean`) |
| Thm 1.9 (L184), fidelity is the least Bhattacharyya overlap over POVMs | **done** | `isLeast_bhattacharyya_outcomeProb`†, `rootFidelity_le_bhattacharyya`†, `exists_bhattacharyya_eq_rootFidelity`† (QICLean) |
| L191–216, properties of the fidelity (symmetry, bounds, equality cases, unitary invariance, multiplicativity, pure-state form) | **done** | `rootFidelity_comm`†, `rootFidelity_le_one`†, `rootFidelity_eq_one_iff`†, `rootFidelity_eq_zero_iff`†, `rootFidelity_unitary_conj`†, `rootFidelity_kronecker`†, `rootFidelity_pure_left`† (QICLean) |
| L217, Hilbert–Schmidt fidelity | **excluded** | Named for comparison only; no claim is made about it |
| Def 1.10 (L231), total variation distance | **done** | `totalVariationDistance`† (QICLean) |
| L237–268, `d_TV` as the largest difference of event probabilities | **done** | `isGreatest_eventDifference_totalVariationDistance`† (QICLean) |
| Thm 1.11 (L272), classical Holevo–Helstrom | **done** | `isGreatest_classicalGuessSuccess`† (QICLean `Channel/POVM/Helstrom.lean`) |
| Def 1.12 (L324), trace distance as the largest `d_TV` of measurement statistics | **done** | `isGreatest_totalVariationDistance_outcomeProb`† (QICLean) |
| Thm 1.13 (L332), the optimum equals `½‖ρ − σ‖₁` | **done** | `isGreatest_totalVariationDistance_outcomeProb`†, `totalVariationDistance_outcomeProb_le`†, `helstromPVM`† (QICLean) |
| Example (a) (L371), pure states: `d_tr = √(1 − |⟨ϕ|ψ⟩|²)` | **done** | `traceDistance_vecMulVec_eq` (QICLean `Analysis/TraceNorm/PureStateTraceDistance.lean`) |
| Example (b) (L375), orthogonal supports give `d_tr = 1`, the maximum; and conversely | **done** | `Matrix.traceDistance_eq_one_of_mul_eq_zero`, `Matrix.mul_eq_zero_of_traceDistance_eq_one` (`Quantum/State/TraceDistanceExamples.lean`; orthogonal supports of positive semidefinite matrices as `ρσ = 0`), `Matrix.traceDistance_le_one` (QICLean) for the maximum |
| Example (c) (L377), qubits: `d_tr = ½‖r − s‖` for Bloch vectors | **done** | `MagicPolytope.traceDistance_bloch` (`Quantum/State/TraceDistanceExamples.lean`; for all real vectors, so the bound `‖r‖, ‖s‖ ≤ 1` is not needed), `MagicPolytope.sum_smul_sigma_mul_self` |
| L391, `1 − F ≤ d_tr ≤ √(1 − F²)` | **done** | `one_sub_rootFidelity_le_traceDistance`†, `traceDistance_le_sqrt_one_sub_rootFidelity_sq`† (QICLean) |
| Thm 1.14 (L404), quantum Holevo–Helstrom | **done** | `isGreatest_guessSuccess`†, `helstrom` (QICLean) |

### Preliminaries, §2 Channels

| Item | Status | Library / reason |
|---|---|---|
| Def 2.1 (L436), channel by Kraus operators | **done** | `KrausFamily`, `Kraus.IsTP` (QICLean) |
| L444–497, examples: Pauli, bit-flip, dephasing, depolarizing, amplitude damping, erasure channels | **done** | `pauliChannel`, `bitFlipChannel`, `dephasingChannel`, `depolarizingChannel`, `amplitudeDampingChannel`, `erasureChannel` and their trace-preservation lemmas (`Quantum/Channel/Noise.lean`, `ErrorModels.lean`) |
| L498, transpose is positive but not completely positive | **done** | `transposeLinearMapComplex_not_isCPMap` (QICLean `Channel/Choi/Jamiolkowski.lean`) |
| L498–527, completely positive maps have Kraus form | **done** | `exists_kraus_of_choiMatrix_eq_sum_vecMulVec` (QICLean) |
| L528, channels contract trace distance and increase fidelity | **done** | `traceDistance_map_le` (`Crypto/BB84Security.lean`), `rootFidelity_le_rootFidelity_map`† (QICLean) |
| Thm 2.2 (L541), Stinespring dilation | **done** | `IsTP.exists_unitary_dilation` (QICLean `Channel/Dilation/Stinespring.lean`) |
| Def 2.3 (L571), induced trace norm of a superoperator | **done** | `superopTraceNorm`† (QICLean `Channel/Distance/InducedTraceNorm.lean`) |
| L585–614, submultiplicativity, triangle inequality, reduction to unit dyads, channels have norm one | **done** | `superopTraceNorm_add_le`†, `superopTraceNorm_comp_le`†, `superopTraceNorm_le_iff_unit_dyads`†, `superopTraceNorm_le_one_of_isKrausCP`† (QICLean) |
| L615, positive maps attain the norm on states | **done** | `superopTraceNorm_eq_one_of_isPositiveMap`† (QICLean `PositiveInducedTraceNorm.lean`) |
| L620–646, the induced trace norm is not stable: transpose with identity has norm `≥ 2` | **done** | `two_le_superopTraceNorm_tensorMapIdLM_transpose`† (QICLean) |
| Def 2.4 (L647), diamond norm | **done** | `diamondNorm`, `superopTraceNorm_tensorMapIdLM_le_diamondNorm`† (QICLean `DiamondNorm.lean`) |
| L657, it suffices to take the ancilla of the same dimension and pure inputs | **done** | `diamondNorm_eq_iSup_pure`† (QICLean) |
| L664, the diamond norm tensorizes; triangle, composition, channels have norm one | **done** | `diamondNorm_superopKronecker`†, `diamondNorm_add_le`, `diamondNorm_comp_le`, `diamondNorm_le_one_of_isKrausCP`† (QICLean `DiamondNormTensor.lean`) |
| L690–727, errors of a circuit of noisy channels add up (telescoping) | **done** | `rectangularTraceNorm_list_prod_apply_sub_le_length_mul`† (QICLean `DiamondNorm.lean`) |
| §2.3 (L728), a code correcting a set of errors corrects its span | **done** | `QCode.corrects_span_iff`, `QCode.detects_span_iff` |

### Part 1, §1 Warm-up codes

| Item | Status | Library / reason |
|---|---|---|
| §1.1 (L14–51), three-qubit code: codewords, encoder | **done** | `BitFlip3.codeword`, `BitFlip3.encoderMatrix`, `BitFlip3.encoderMatrix_mulVec` (`Codes/Quantum/Small/Repetition.lean`) |
| L52–95, parity measurement and majority-vote recovery correct one bit flip | **done** | `BitFlip3.codeSpace_stab`, `BitFlip3.majorityDecoder`, `BitFlip3.isQECCWith_majorityDecoder`, `BitFlip3.corrects_bitFlipErrors` |
| L52 and figures, the recovery as an ancilla circuit without measurement | **excluded** | Circuit picture; the library states recovery by Kraus families, and the picture carries no further statement |
| L96, channels with Kraus operators in the span of the errors are corrected | **done** | `BitFlip3.corrects_span_bitFlipErrors` |
| L96–115, phase flips are not corrected | **done** | `BitFlip3.not_corrects_Z`, `BitFlip3.toMatrix_Z_mulVec_codeword` |
| L116, two bit flips are not corrected | **done** | `BitFlip3.not_corrects_X_mul_X`, `BitFlip3.not_corrects_insert_X_mul_X` |
| L133, encoding and recovery were assumed noiseless | **excluded** | Motivation for Part 3 |
| §1.2 (L138–245), Shor's code: logical states, their span is the stabilizer code | **done** | `Shor913.logicalState`, `Shor913.star_logicalState_dotProduct`, `Shor913.codeSpan_eq_codeSpace` (`Codes/Quantum/Small/ShorStates.lean`) |
| L246, Shor's code corrects every single-qubit error and the channels they span | **done** | `Shor913.corrects_siteErrors`, `Shor913.corrects_pauli_weight_le_one` |

### Part 1, §2 Knill–Laflamme conditions

| Item | Status | Library / reason |
|---|---|---|
| Def 2.1 (L256), error-correcting code with a recovery channel | **done** | `IsQECCWith`, `IsQECC` (`Quantum/Channel/Recovery/Correction.lean`) |
| L270, recovery by a unitary with an ancilla | **done** | `IsTP.exists_unitary_dilation` (QICLean) applied to the recovery channel; no separate statement is made |
| Thm 2.2 (L295), correcting a set corrects its span | **done** | `IsQECCWith.span` |
| L312, the error states keep their norms | **done** | `QCode.corrects_iff_forall_exists` |
| Thm 2.3 (L322), Knill–Laflamme conditions | **done** | `isQECC_iff_corrects` (an isometric encoder and a nonempty logical space, the notes' setting), `QCode.corrects_iff_forall_exists` |
| Def 2.4 (L367), degenerate code | **done** | `QCode.IsDegenerate` |
| Example (L369), the three-qubit code is nondegenerate | **done** | `BitFlip3.not_isDegenerate_bitFlipErrors`, `BitFlip3.not_isDegenerate_X` |
| Example after Def 2.4, Shor's code is degenerate (`Z₁` and `Z₂` act alike) | **done** | `Shor913.toMatrix_Z_mulVec_eq` |
| Thm 2.5 (L374), degeneracy in terms of the rank of the error matrix | **done** | `QCode.isDegenerate_iff_rank_lt`; the printed "full rank" is the reverse of the true condition (see "Errors in the notes") |
| Def 2.6 (L389), error detection | **done** | `QCode.detectable`, `QCode.Detects`, `QCode.mem_detectable_iff_forall_projMatrix_mulVec` |
| L392, the tempting condition `Π E Π = 0` is wrong | **excluded** | A warning about a definition, with no claim beyond Def 2.6 |
| Thm 2.7 (L405), detection condition `⟨ψ|E|ϕ⟩ = c_E⟨ψ|ϕ⟩` | **done** | `QCode.detectable`, `QCode.detects_span_iff` |
| L407, correcting `t` errors is detecting `2t` errors | **done** | `QCode.distGE_iff_corrects_siteErrors`, `QCode.DistGE.corrects` |
| Def 2.8 (L435), code distance | **done** | `QCode.DistGE`, `QCode.distance`, `QCode.le_distance_iff` |
| Def 2.9 (L441), `[[n, k, d]]` | **done** | `QCode.HasParams` |
| Example, Shor's code has distance 3 | **done** | `Shor913.distance_codeSpan` |
| Thm 2.10 (L449), local indistinguishability | **done** | `QCode.DistGE.regionMatrix_eq_of_card_le` for normalized codewords (Local fix, `docs/paper-gaps/trivedi_local_indistinguishability_normalization.tex`), `QCode.DistGE.expectation_eq` |

### Part 1, §3 Classical codes

| Item | Status | Library / reason |
|---|---|---|
| Def 3.1, classical code and correction of errors | **done** | `ClassicalCode`, `ClassicalCode.Corrects` (`Classical/Code.lean`) |
| Example, repetition code corrects one flip | **done** | `LinearCode.minDist_repetitionCode` with `ClassicalCode.correctsErrors_iff` |
| Def 3.2, distance | **done** | `ClassicalCode.minDist` |
| Remark, distance `d` detects `d − 1` and corrects `⌊(d−1)/2⌋` errors | **done** | `ClassicalCode.detectsErrors_iff`, `ClassicalCode.correctsErrors_iff` |
| Def 3.3 (L511), linear code | **done** | `LinearCode` (`Classical/Linear.lean`) |
| Examples (L512), which small codes are linear | **excluded** | Illustrations of the definition by inspection |
| Def 3.4 (L525), generator matrix | **done** | `LinearCode.ofGenerator`, `LinearCode.exists_generator`, `LinearCode.card_eq_finrank_of_ofGenerator_eq` |
| Def 3.5 (L559), parity-check matrix | **done** | `LinearCode.ofCheck`, `LinearCode.exists_check` |
| Example (L562), checks of the three-bit repetition code | **done** | `LinearCode.minDist_repetitionCode`, `LinearCode.ofGenerator_eq_ofCheck` instantiated; covered by the general statements |
| Thm 3.6 (L582), shapes of `G` and `H`, `H Gᵀ = 0`, `k = n − rank H` | **done** | `LinearCode.finrank_ofCheck_add_rank`, `LinearCode.ofGenerator_le_ofCheck_iff`, `LinearCode.ofGenerator_eq_ofCheck` |
| Thm 3.7 (L603), undetectable errors are codewords; distance is least weight | **done** | `LinearCode.natCast_le_minDist_iff`, `LinearCode.exists_hammingNorm_eq_minDist` |
| Thm 3.8 (L615), correction iff `e − f ∉ C`, iff distinct syndromes | **done** | `LinearCode.corrects_translations_iff`, `LinearCode.corrects_translations_ofCheck_iff` |
| Example (L630), the `2m`-bit code: `k = 2`, `d = m`, the errors it corrects | **done** | `DoubledRepetition.hasParams`, `DoubledRepetition.minDist_code`, `DoubledRepetition.correctsErrors_iff` (`Codes/Classical/DoubledRepetition.lean`) |
| §3.3.1 (L649), repetition code `[n, 1, n]`, rate `1/n → 0` | **done** | `LinearCode.minDist_repetitionCode`, `LinearCode.rate_repetitionCode`, `LinearCode.tendsto_rate_repetitionCode` |
| §3.3.2 (L668), the `r = 2` Hamming code is the repetition code | **done** | `CodeRelations.binaryHammingCode_two_eq_repetitionCode` |
| Prop 3.9 (L697), Hamming code `[2^r − 1, 2^r − r − 1, 3]` | **done** | `binaryHammingCode_hasParams` for `r ≥ 2`; at `r = 1` the code is zero, a degenerate case |
| L705, rate of the Hamming code tends to 1 | **done** | `LinearCode.rate_binaryHammingCode`, `LinearCode.tendsto_rate_binaryHammingCode` |
| L710, the Hamming code is optimal (perfect) | **done** | `isPerfect_binaryHammingCode` (`Codes/Bounds/ClassicalSaturation.lean`) |

### Part 1, §4 Stabilizer codes

| Item | Status | Library / reason |
|---|---|---|
| L716–751, syndromes of `X₁`, `Y₁`, `Z₁` on Shor's code | **done** | `Shor913.syndrome_X`, `Shor913.syndrome_Z`, `Shor913.syndrome_Y`, `StabCode.toMatrix_mulVec_toMatrix_mulVec_of_anticommute` |
| Def 4.1 (L762), Pauli group | **done** | `Pauli` |
| Def 4.2 (L768), stabilizer of a code | **done** | `QCode.pauliStabilizer`, `QCode.mem_pauliStabilizer` |
| Thm 4.3 (L773), `−I ∉ S(C)`, group, abelian | **done** | `QCode.neg_one_mem_pauliStabilizer_iff` (fails exactly for the zero code), `QCode.stabCode`, `StabCode.commute` |
| Def 4.4 (L786), code space of a stabilizer | **done** | `StabCode`, `StabCode.codeSpace` |
| Def 4.5 (L792), stabilizer code | **done** | `QCode.IsStabilizerCode`, `QCode.isStabilizerCode_iff` |
| Def 4.6 (L799), independent generators | **done** | `StabCode.isBasis_iff`, `StabCode.isIndependent_iff_forall_subsetProd_eq_one`, `StabCode.IsGeneratedBy.exists_subsetProd_eq` |
| Thm 4.7 (L809), `dim C(S) = 2^{n−r}` and the projector as a product | **done** | `StabCode.finrank_codeSpace`, `StabCode.IsGeneratedBy.projector_eq_prod` |
| Examples (L832): Shor (`r = 8`), five-qubit (`r = 4`), `[[4, 2, 2]]` (`r = 2`) | **done** | `Shor913.rank_code`, `Shor913.numLogical_code`, `FiveQubit513.numLogical_cyclic`, `Code422.rank_code`, `Code422.numLogical_code` (`Codes/Quantum/Small/CanonicalCodes.lean`) |
| L846, stabilizer states; GHZ | **done** | `StabCode.finrank_codeSpace_eq_one_iff`, `GHZ.stab_isBasis`, `GHZ.codeSpace_stab`, `GHZ.eq_smul_state_of_mem_codeSpace` |
| L851, a classical code as a `Z`-type stabilizer code | **done** | `CSSCode.mem_zType_toStabCode_iff_exists`, `CSSCode.rank_zType_toStabCode` |
| Def 4.8 (L859), centralizer `Z(S)` | **done** | `StabCode.normalizer`, `StabCode.mem_normalizer` |
| Thm 4.9 (L869), `N(S) = Z(S)` | **done** | `StabCode.normalizer_eq_normalizer` |
| Thm 4.10 (L892), detectable Paulis | **done** | `StabCode.toMatrix_mem_detectable_iff` |
| L900, distance formula `min wt(Z(S) \ S)` | **done** | `StabCode.distance_codeSpace` |
| Example (L918), `[[4, 2, 2]]` and five-qubit distances | **done** | `Code422.distance_code`, `FiveQubit513.distance_cyclic` |
| Thm 4.11 (L932), Pauli correction condition | **done** | `StabCode.corrects_codeSpace_iff`, `StabCode.correctsPaulis_iff_detectsPaulis` |
| L940, syndromes and their use | **done** | `StabCode.CorrectsPaulis.syndrome_eq_iff` |
| §4.3 (L965), logical operators of Shor's code | **done** | `Shor913.toMatrix_ofZ_one_mulVec_logicalState`, `Shor913.toMatrix_ofX_one_mulVec_logicalState` |
| Thm 4.12 (L974), `Z(S)/S ≅ P_k` | **done** | `StabCode.exists_logicalFrame`, `StabCode.LogicalFrame.quotientEquiv` (`Stabilizer/Logical.lean`) |
| L1000–1045, proof of Thm 4.12: count of `Z(S)` | **done** | `StabCode.card_normalizer` (`4 · 2^(n+k)`; the printed exponent `2n + r` is a slip) |
| L980, binary symplectic representation and the commutation form | **done** | `StabCode.mem_normalizer_iff_toSymp`, `Pauli.isIndependent_iff_forall_toSymp_subsetProd` |

### Part 2, §1 Codes from GF(4)

| Item | Status | Library / reason |
|---|---|---|
| L22–29, `Z₄` is not a field | **excluded** | Motivation |
| Def 1.1 (L30), GF(4) and the Pauli correspondence `I, X, Z, Y ↔ 0, 1, ω, ω²` | **done** | `GF4`, `GF4.ω_sq`, `GF4.add_self` (`ForMathlib/FiniteField/GF4.lean`), `Symp.gf4Equiv` (`Stabilizer/Qudit/GF4.lean`) |
| Def 1.2 (L48), linear and additive codes | **done** | `LinearCode GF4 ι` and `Submodule F2 (ι → GF4)` |
| L52, `{000, 111}` is additive and not linear | **done** | `QuantumHamming.additiveExample`, `QuantumHamming.not_isLinear_additiveExample` |
| Thm 1.3 (L80), correction over GF(4) | **done** | `LinearCode.corrects_translations_iff`, `LinearCode.corrects_translations_ofCheck_iff` (any field) |
| Thm 1.4 (L84), distance as least weight | **done** | `LinearCode.natCast_le_minDist_iff` (any field) |
| L88–118, GF(4) Hamming checks: no two columns proportional | **done** | `Matrix.IsHammingMatrix`, `HammingGF4.isHammingMatrix_checkMatrix` (`Codes/Classical/HammingGF4.lean`) |
| Def 1.5 (L132), conjugation, trace, trace-Hermitian form | **done** | `GF4.conj`, `GF4.tr`, `GF4.traceHerm` |
| Thm 1.6 (L140), symplectic form equals trace-Hermitian form | **done** | `Symp.wordForm_traceHerm_gf4Equiv` (on words, which contains the one-letter case) |
| Thm 1.7 (L145), Hermitian self-orthogonal linear code gives `[[n, n − 2k, d]]` | **done** | `StabCode.ofLinearGF4`, `StabCode.numLogical_ofLinearGF4_add`, `StabCode.distGE_ofLinearGF4_iff`, `LinearCode.traceHermDual_eq_hermitianDual` |
| Example (L204), the `[5, 3, 3]₄` code gives `[[5, 1, 3]]` | **done** | `FiveQubit513.numLogical_ofGF4`, `FiveQubit513.distance_ofGF4`, `CodeRelations.fiveQubitOfGF4_eq_gf4HammingCode`; the printed "distance is also 1" is a slip for 3 |
| Thm 1.8 (L221), quantum Hamming codes `[[(4^r−1)/3, (4^r−1)/3 − 2r, 3]]` | **done** | `QuantumHamming.exists_stabCode`, `Matrix.IsHammingMatrix.quantumHamming`, `Matrix.IsHammingMatrix.numLogical_quantumHamming_add`, `Matrix.IsHammingMatrix.distance_quantumHamming`, `Matrix.IsHammingMatrix.ofGenerator_le_hermitianDual` |

### Part 2, §2 CSS codes

| Item | Status | Library / reason |
|---|---|---|
| Def 2.1 (L289), CSS code | **done** | `StabCode.IsCSS`, `StabCode.isCSS_iff` |
| Thm 2.2 (L304), CSS code from `C_X^⊥ ⊆ C_Z` | **done** | `CSSCode`, `CSSCode.toStabCode`, `CSSCode.isCSS_toStabCode` |
| L330, the condition as `H_X H_Zᵀ = 0` | **done** | the field `CSSCode.orth` (`C_X ≤ C_Z^⊥`), and `StabCode.isCSS_iff` for the check-matrix form |
| Examples (L339): Shor's code and Steane's code are CSS; the five-qubit code is not | **done** | `CSSCode.isCSS_toStabCode` applied to `Shor913.css` and `Steane713.css`; `FiveQubit513.not_isCSS_cyclic` |
| Thm 2.3 (L405), CSS distance `min(d_X^⊥, d_Z^⊥)` | **done** | `CSSCode.distance_toStabCode` |
| §2.2, codewords as coset states in both bases | **done** | `CSSCode.cosetState`, `CSSCode.span_transversalH_cosetState_eq_codeSpace`, `CSSCode.star_transversalH_cosetState_dotProduct_eq_zero` |
| §2.3 (L453), correction of `X` and `Z` parts separately | **done** | `CSSCode.cssCorrection`, `CSSCode.exists_toMatrix_cssCorrection_mulVec_eq` |
| Thm 2.4 (L478), errors with `2|e_X| < d_Z^⊥`, `2|e_Z| < d_X^⊥` are corrected | **done** | `CSSCode.exists_toMatrix_mulVec_eq_of_two_mul_lt`, `CSSCode.toSymp_mul_mem_hat_of_two_mul_lt`; the printed low-weight preimage step is replaced (`docs/paper-gaps/trivedi_css_low_weight_preimage.tex`) |
| §2.4 (L517), logical Paulis of type `X` and type `Z` | **done** | `CSSCode.exists_logicalVectors`, `CSSCode.exists_cssLogicalFrame` |

### Part 2, §3 Concatenated codes

| Item | Status | Library / reason |
|---|---|---|
| Def 3.1 (L600), concatenation | **done** | `StabCode.concat` (`Stabilizer/Concatenation.lean`), `QCode` form in `Quantum/Code/Concatenation.lean` |
| L612, stabilizers of the concatenated code | **done** | `StabCode.concat` (its generators are the inner stabilizers and the encoded outer ones) |
| Example (L626), Shor's code as a concatenation of bit- and phase-flip codes | **done** | `ShorConcatenation.shor_eq_concat`, `ShorConcatenation.distance_phaseFlip`, `ShorConcatenation.distance_bitFlip` |
| L640, distance at least d₁d₂ | **done** | `StabCode.DistGE.concat`, `QCode.DistGE.concat` (the printed strict inequality is a slip) |
| L650–686, repeated concatenation: `n^L` qubits, distance `d^L`, informal threshold | **done** | `StabCode.DistGE.concat` iterated; the threshold argument is Part 3 §1.3 |

### Part 2, §4 Toric code

| Item | Status | Library / reason |
|---|---|---|
| Def 4.1 (L705), star and plaquette checks | **done** | `ToricLattice.starCheck`, `ToricLattice.plaquetteCheck` (`Codes/Quantum/Toric/Lattice.lean`) |
| L720, the classical codes `C_X`, `C_Z`: dimension and distance | **done** | `ToricLattice.finrank_ofCheck_starCheck`, `ToricLattice.minDist_ofCheck_starCheck` and the plaquette versions; the distance is `min(4, L)`, the printed 4 holding for `L ≥ 4` (`docs/paper-gaps/trivedi_classical_toric_distance.tex`) |
| L740, star and plaquette checks commute | **done** | `ToricLattice.starCheck_mul_plaquetteCheck_transpose` |
| Def 4.2 (L753), the toric code | **done** | `ToricLattice.toricLatticeCode`, `ToricLattice.toricLatticeCode_eq_reindex` |
| Thm 4.3 (L790), `[[2L², 2, L]]` | **done** | `ToricLattice.card_edge`, `ToricLattice.numLogical_toricLatticeCode`, `ToricLattice.distance_toricLatticeCode` |
| L800–827, codewords and logical operators as loops | **done** | `ToricLattice.xDistance_toricLatticeCode`, `ToricLattice.zDistance_toricLatticeCode` (logical operators enter through the distance proofs) |
| §4.2 (L828), matching decoder succeeds for errors of weight `< L/2` | **done** | `Toric.decodeMatching_corrects` (`Codes/Quantum/Toric/Matching.lean`): for a `Z` error with `2\|e\| < L`, the decoder that routes a minimum-cost perfect pairing of the violated vertices (`minimumMatching_spec`, `IsMinimumPairing`) returns `c` with `e + c` a `Z` stabilizer; the cost of a pair is the least weight of a chain joining it (`pairCost`, `pairCorrection_minimal`, `Codes/Quantum/Toric/PairDecoding.lean`). For every optimal matching, with graph distances: `Toric.decode_via_maxWeight` (`Codes/Quantum/Surface/BoundedMatching.lean`), from `MatchingDecoder.chainOf_minimum_of_isMaxWeight_complete`, with `Toric.pairCost_eq_pairDist`†. The `Z` case, as in the notes; `L ≥ 2`; the code is `Toric.toricCode`, of which `ToricLattice.toricLatticeCode` is the reindexing |

### Part 2, §5 Surface codes

| Item | Status | Library / reason |
|---|---|---|
| §5.1 Example 1 (L922), only smooth boundaries: no logical qubit | **done** | `smoothPlanarCode`, `numLogical_smoothPlanarCode` |
| §5.1 Example 2 (L939), smooth and rough boundaries: one logical qubit | **done** | `planarCode`, `card_qubits_planarCode`, `numLogical_planarCode` |
| §5.2 (L963), logical strings and distance `L` | **done** | `xDistance_planarCode`, `zDistance_planarCode`, `distance_planarCode`, `planarCode_square` |
| §5.3 (L1015), one hole adds one logical qubit | **done** | `numLogical_planarHoleCode`, `PlanarHole.RectHole.numLogical_planarRectHoleCode` |
| §5.3 (L1018–L1061), `m` holes give `k = m + 1` | **done** | `PlanarHole.RectHoles.numLogical_planarRectHolesCode` (holes of any sizes), `PlanarHole.RectHoles.counts_planarRectHolesCode` (the printed `n`, `m_x`, `m_z` and `k = m + 1` for `a_x × a_y` holes); no face in two holes, the reading of Fig. 5 recorded in `docs/paper-gaps/trivedi_separated_holes.tex` |
| §5.4 (L1063), distance of a code with a hole | **done** | `PlanarHole.distance_planarHoleCode_singleton`, `PlanarHole.RectHole.distance_planarRectHoleCode`, `PlanarHole.RectHole.logical_pair` |
| §5.5 (L1118–1195), topological rules (i)–(iv) | **excluded** | Stated informally, without a class of lattices to which they apply |
| §5.5 Examples (L1196), counts of logical qubits for lattices with holes and mixed boundaries | **restricted** | One rectangular hole (`PlanarHole.RectHole.numLogical_planarRectHoleCode`) and the two planar examples; the other pictured lattices are not formalized |
| §5.6 (L1321), rotated code `[[L², 1, L]]` | **done** | `Rotated.rotatedCode`, `Rotated.numLogical_rotatedCode`, `Rotated.distance_rotatedCode` |
| §5.6, before the boundary checks: `k = 2L − 1`, distance | **done** | `Rotated.numLogical_rotatedBulkCode`, `Rotated.distance_rotatedBulkCode` (`d = 1`; the printed `d = 2` is corrected in `docs/paper-gaps/trivedi_rotated_bulk_distance.tex`) |

### Part 2, §6 High-rate codes

| Item | Status | Library / reason |
|---|---|---|
| L1427–1448, quoted bound `k d² = O(n)` for local codes in two dimensions | **done** | `StabCode.IsLocal2D` and the Bravyi–Poulin–Terhal bound `k d² ≤ 5184 w⁴ n` (`Stabilizer/TopologicalCodes/BPT/Tradeoff.lean`, `Lattice.lean`), stabilizer codes with open boundary |
| Def 6.1 (L1453), chain complexes over `F₂` | **done** | `F2ChainComplex`, `F2Complex` (`Stabilizer/ProductCodes/Homological/ChainComplexGeneral.lean`, `ChainComplex.lean`) |
| L1480–1520, a CSS code is a complex of length 3 and conversely | **done** | `F2Complex.toCSS`, `F2Complex.ofCSS`, `F2Complex.toCSS_ofCSS`, `F2ChainComplex.toCSS` |
| Def 6.2 (L1521), cycles, boundaries, homology | **done** | `F2ChainComplex.cycles`, `F2ChainComplex.boundaries`, `F2ChainComplex.Homology`, `F2ChainComplex.boundaries_le_cycles` |
| L1550, `H₁` is the group of logical `Z` operators; `k = dim H₁` | **done** | `F2Complex.homologyEquivLogicalZ`, `F2Complex.finrank_homology` |
| Def 6.3 (L1566), dual complex | **done** | `F2ChainComplex.dual`, `F2ChainComplex.dualDualIso` |
| Def 6.4 (L1586), cohomology; logical `X` operators | **done** | `F2ChainComplex.Cohomology`, `F2Complex.cohomologyEquivLogicalX`, `F2Complex.finrank_cohomology` |
| Def 6.5 (L1614), product complex | **done** | `F2Complex.product`, `F2Complex.card_qubits_product`, `F2Complex.toCSS_product` |
| Example (L1655), the toric code is a hypergraph product of cycles | **done** | `ToricLattice.toricLatticeCode_eq_reindex` |
| Thm 6.6 (L1681), Künneth formula for the product of two 1D complexes | **done** | `F2Complex.homologyProductEquiv`, `F2Complex.cohomologyProductEquiv` |
| Thm 6.7 (L1888), parameters of the hypergraph product | **done** | `F2Complex.numLogical_toCSS_product` (corrected `k`, `docs/paper-gaps/trivedi_hgp_logical_count.tex`), `CSSCode.min_minDist_le_distance_hgp`, `rowWeightLe_hgpHX` (corrected weight, `docs/paper-gaps/trivedi_hgp_check_weight.tex`) |
| Def 6.8 (L2014), Tanner code | **done** | `LinearCode.tannerCode`, `LinearCode.tannerCheck` |
| L2030, rate `≥ 2 r_B − 1` | **done** | `LinearCode.card_edgeSet_le_finrank_tannerCode_add`, `LinearCode.mul_card_le_two_mul_finrank_tannerCode_add` |
| L2050, spectral expanders and facts on the spectrum | **done** | `SimpleGraph.IsSpectralExpander`, `SimpleGraph.IsSpectralExpander.isSpectralBound`† |
| Thm 6.9 (L2068), expander mixing lemma | **done** | `SimpleGraph.IsSpectralExpander.card_adj_within_le`, `SimpleGraph.IsSpectralExpander.card_adj_within_le_sharp` |
| Thm 6.10 (L2134), distance of the Tanner code | **done** | `LinearCode.le_hammingNorm_of_mem_tannerCode`, `SimpleGraph.IsSpectralExpander.le_card_edgeFinset_of_degree` |
| L2200, random regular graphs are near-Ramanujan; Ramanujan graphs exist | **excluded** | Quoted without proof; enters as a hypothesis |
| L2210, good classical LDPC codes exist | **done** | `LinearCode.exists_good_tannerCode` (from a family of spectral expanders, the quoted fact above) |
| §6.4 (L2231), the final quantum code `[[n² + (n−k)², k², ≥ d]]` with bounded weights | **done** | `CSSCode.hgp_self_of_linearIndependent`, `CSSCode.exists_hgp_tannerCode` (`n_Q` corrected, `docs/paper-gaps/trivedi_hgp_transpose_choice.tex`) |

### Part 3, §1 Fault-tolerance conditions and the threshold theorem

| Item | Status | Library / reason |
|---|---|---|
| §1.1 (L9), circuits, locations and their four types | **done** | `FT.Gadget`, the location types of `FT/Threshold/Noise/NoisyCircuit.lean` |
| L19, independent stochastic noise as a sum over fault paths | **done** | `faultWeight`, `sum_faultWeight` (`FT/Noise/Models/LocalStochastic.lean`) |
| L30, adversarial (local stochastic) noise `∑_{F' ⊇ F} P(F') ≤ p^{|F|}` | **done** | `IsLocalStochastic` |
| L19 and L30, independent noise is local stochastic | **done** | `isLocalStochastic_faultWeight` |
| §1.2 (L50), the encoded circuit: codes, gadgets, error correction after each step | **done** | `FT.CodeReg`, `FT.Gadget`, `FT.CodeReg.pi`, `FT.Gadget.pi` |
| L62, the projector `P_r` and the ideal decoder | **done** | `FT.CodeReg`, `FT.decodeOut`, `StabCode.Frame.codeReg`, `StabCode.Frame.decodeOut_toMatrix_mulVec_encoderMatrix` |
| L75, fault-tolerant gate: conditions (1) and (2) | **done** | `FT.IsFTGate` |
| L80, fault-tolerant preparation | **done** | `FT.IsFTPrep` |
| L83, fault-tolerant measurement | **done** | `FT.IsFTMeas` |
| L86, fault-tolerant error correction (EC-A), (EC-B) | **done** | `FT.IsFTEC`, `FT.IsFTEC.pi` |
| L100, it suffices to check Pauli faults | **done** | `FT.Gadget.prop_ofLocCircuit_of_pauli` |
| §1.3 (L132), rectangles, extended rectangles, good and bad | **done** | `FT.exRec`, `FT.truncBad` |
| L170, a correct rectangle commutes with the ideal decoder | **done** | `LevelReduction` (`FT/Threshold/Reduction/LevelReduction.lean`), `FT.EncReal.toEff` |
| L176 and Example (L183), a good exRec contains a correct rectangle | **done** | `FT.IsFTGate.rec_correct`, `FT.IsFTPrep.rec_correct`, `FT.IsFTMeas.rec_correct` |
| L200–300, level reduction: the encoded circuit simulates the circuit with rate `A p^{t+1}` | **done** | `FT.LevelReduction.ofExRec`, `FT.levelReduces_ofExRec`, `FT.EncodedChain.levelReduces`; for `t = 1` on chains of transversal gates `FT.distThree_levelReduces`, `Steane713.levelReduces` |
| L300–400, the threshold: concatenation drives the error rate to zero below `p_th` | **done** | `thresholdRate`, `tvDist_le_of_pow_ge`† |
| L400–503, number of levels and overhead | **done** | `exists_level_tvDist_le_and_card_le`† (corrected count, `docs/paper-gaps/trivedi_concatenation_levels.tex`) |
| L420, the threshold theorem for every circuit at every level | **done** | Unconditional Hilbert-space concatenated threshold with `O(T polylog(T/ε))` overhead for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) and every adaptive circuit of instruments (all levels, adversarial CP noise with shared environment): `HilbertMB.StabKit.threshold_stabCode_instrument`, `HilbertMB.StabKit.threshold_regs_stabCode_instrument`, `HilbertMB.StabKit.threshold_tower_regs_instrument` (`FT/Generic/Stabilizer/Adaptive.lean`), plus the Hamiltonian non-Markovian version `HilbertMB.StabKit.threshold_hamiltonian_instrument` (`FT/Generic/Stabilizer/AdaptInstr.lean`). Earlier Pauli-frame Steane (`FTQCLean.Tower.Steane.steane_toleratesRate`) and constant-overhead Gallager HGP (`SingleShotCSSFamily.exists_threshold_of_cliffordTCircuit`, `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit` in `FT/ConstantOverhead/HGP/CliffordT/ThresholdUniversal.lean`) routes also exist. |

### Part 3, §2 Designing fault-tolerant gadgets

| Item | Status | Library / reason |
|---|---|---|
| Def 2.1 (L507), Clifford group | **done** | `Clifford` (`Clifford/Matrix/Group.lean`) |
| L509 (1), Paulis and phases are Clifford | **done** | `Clifford.ofPauli`, `Universality.phase_mem_clifford` |
| L509 (2)–(4), `H`, `S`, `CNOT` and their conjugation tables | **done** | `Clifford.hadamard_mul_toMatrix`, `Clifford.phaseGate_mul_toMatrix`, `Clifford.cnot_mul_toMatrix`, `CliffordGate.toMatrix_mul_toMatrix` (`Clifford/Matrix/Gates.lean`) |
| Thm 2.2 (L533), `C_n` is generated by phases, `H`, `S`, `CNOT` | **done** | `Clifford.closure_hsCnotPhase_eq_top` (`Clifford/Matrix/UnitaryGeneration.lean`, with `S = diag(1, i)` as `Qubit.sPhaseGate`); modulo phases `PauliAut.closure_gateSet` |
| Thm 2.3 (L538), every phase-fixing automorphism of the Pauli group is conjugation by a Clifford unitary, unique up to a phase | **done** | `Clifford.conjAut_surjective`, `Clifford.mem_ker_conjAut`, `Clifford.quotientEquivPauliAut` |
| L576 (1), Clifford circuits of `O(n²)` gates | **done** | `CliffordCircuit.exists_isHSCNOT_length_le_sq` |
| L576 (1), `O(n²/log n)` gates suffice | **excluded** | Quoted without proof |
| L583 (2), the encoder of a stabilizer code is Clifford | **done** | `StabFrame.IsValid.exists_encoder`, `StabFrame.IsValid.exists_encoderCircuit` |
| L598, symplectic matrix of a Clifford unitary, `MᵀΩM = Ω` | **done** | `Clifford.toSymplectic`, `Clifford.toSymplectic_surjective`, `Clifford.mem_ker_toSymplectic` |
| L620–686, universality: Clifford and `T` approximate every unitary | **done** | `cliffordT_dense_specialUnitaryGroup`, `exists_cliffordT_approx_unitary_upToPhase` (`FT/Synthesis/Universality/CliffordT.lean`) |
| L660, Solovay–Kitaev: approximation with polylogarithmic length | **done** | `solovayKitaev_cliffordT`, `solovayKitaev_cliffordT_unitary` (`FT/Synthesis/SolovayKitaev/Theorem.lean`) |
| L640–686, magic-state teleportation of `R_θ` by a `ZZ` measurement | **done** | `FT.Magic.zz_teleportation_zero`, `FT.Magic.zz_teleportation_one` (outcome `−1` corrected, `docs/paper-gaps/trivedi_zz_teleportation_phase.tex`) |
| §2.1 Def (L688), transversal operations; they do not spread errors within a block | **done** | `FT.IsTransversalGate`, `FT.IsTransversalGate.isFTGate` |
| L700–760, transversal `CNOT` on CSS codes | **done** | transversal `CNOT` lemmas of `FT/Transversal/HadamardMeasurement.lean`, `Codes/Quantum/Transversal/Cliffords.lean` |
| L760–800, transversal measurement of a CSS code and classical post-processing | **done** | `CSSCode.cosetState_apply_ne_zero_iff`, `CSSCode.dotProduct_eq_of_cosetState_apply_ne_zero`, `FT.isFTMeas_transversalMeasGadget` |
| L800–840, transversal `H` on self-dual codes with `k = 1`; `eᵀe = 1` | **done** | `CSSCode.IsSelfDual.dotProduct_self_eq_one`, `CSSCode.IsSelfDual.transversalH_xbar`, `CSSCode.IsSelfDual.transversalH_zbar` |
| L840, on `[[4, 2, 2]]`, `H^{⊗4}` is the logical swap after logical `H ⊗ H` | **done** | `Code422.transversalH_logicalX`, `Code422.transversalH_logicalZ` |
| L850, transversal `S` on doubly even codes; Steane code has every Clifford transversally | **done** | `Codes/Quantum/Transversal/SteaneClifford.lean`, `Codes/Quantum/Transversal/Cliffords.lean` |
| §2.2 (L866), one-ancilla Pauli measurement and its failure | **done** | `FT.oneAncilla_measurement`, `FT.ancillaBranch_measure` |
| L900–960, cat-state measurement and its stabilizers | **done** | `FT.catState`, `FT.eq_smul_catState_of_forall`, `FT.catMeasurement` |
| L960–1000, effect of `X`, `Y`, `Z` errors on the cat state | **done** | `FT.catMeasurement_X_error`, `FT.catMeasurement_Y_error`, `FT.catMeasurement_Z_error` |
| L1000–1020, verification of the cat state | **done** | `FT.toMatrix_Z_mulVec_catState_eq`, `FT.CatCheck.catStab_isFTPrepPost` (`FT/Gadget/PostselectedCat.lean`) |
| L1020–1060, a faulty syndrome on the five-qubit code; repeated measurement | **done** | `FiveQubit513.syndrome_X_three`, `FiveQubit513.eq_X_three_of_syndrome`, `FiveQubit513.weight_Y_two_mul_X_three` |
| L1060–1107, Shor error correction is fault tolerant | **done** | `PauliFrame.AncCircuit.shorGadget_isFTEC`, `PauliFrame.AncCircuit.exists_shorGadget_isFTEC` |
| §2.3 (L1108), fault-tolerant preparation with postselection | **done** | `FT.IsFTPrepPost`, `FT.IsFTPrep.isFTPrepPost`, `FT.IsFTPrepPost.rec_correct`, `StabCode.Frame.exists_prepStab` |
| L1120, the magic state `|M⟩` and `V = e^{−iπ/4} S X` | **done** | `FT.Magic.magicM`, `FT.Magic.vGate`, `FT.Magic.vGate_mulVec_magicM`, `FT.Magic.half_one_add_vGate` |
| L1130–1153, transversal `V` on doubly even codes and on the Steane code | **done** | `FT.Magic.transversal_vGate_encodeOne_of_mod_eight_eq_one`, `FT.Magic.transversal_vBarGate_encodeOne_of_mod_eight_eq_seven`, `FT.Magic.steane_transversal_vGate` (Local fix, `docs/paper-gaps/trivedi_transversal_v.tex`) |
| §2.4 (L1154), Steane error correction for CSS codes | **done** | `Gadget.steaneEC_X_fault_tolerance`, `Gadget.steaneEC_X_syndrome_extraction` and the `Z` versions (`FT/Gadget/ECGadgets.lean`, section `SteaneEC`) |

### NAT7038 Recap of quantum error correction

| Item | Status | Library / reason |
|---|---|---|
| Def 1.1 (L14), linear code | **done** | `LinearCode` |
| Example (L17), which small codes are linear | **excluded** | Illustration by inspection |
| Def 1.2 (L23), parity checks | **done** | `LinearCode.ofCheck` |
| Example (L30), checks of `{0000, 1111}` | **excluded** | Illustration; the general statements apply |
| L44, a classical code as a `Z`-type stabilizer code | **done** | `CSSCode.mem_zType_toStabCode_iff_exists` |
| Thm 1.3 (L54), `k = n − rank H`, distance as least weight | **done** | `LinearCode.finrank_ofCheck_add_rank`, `LinearCode.natCast_le_minDist_iff` |
| Def 2.1 (L80), Tanner code | **done** | `LinearCode.tannerCode`, `LinearCode.incidenceEquiv` |
| L88, linearity, checks and rate | **done** | `LinearCode.tannerCheck`, `LinearCode.ofCheck_tannerCheck`, `LinearCode.card_edgeSet_le_finrank_tannerCode_add` |
| L109–132, spectral expanders, facts (a)–(c) | **done** | `SimpleGraph.IsSpectralExpander`, `SimpleGraph.IsSpectralExpander.isSpectralBound`†, `Matrix.IsSpectralBound` |
| Lemma 2.2 (L133), expander mixing lemma | **done** | `SimpleGraph.IsSpectralExpander.card_adj_within_le_sharp`, `Matrix.IsSpectralBound.sum_within_le_sharp` |
| L182, subgraphs of large minimum degree have many vertices | **done** | `SimpleGraph.IsSpectralExpander.le_card_edgeFinset_of_degree` |
| Lemma 2.3 (L198), distance of the Tanner code | **done** | `LinearCode.le_hammingNorm_of_mem_tannerCode`, `LinearCode.mul_card_le_two_mul_finrank_tannerCode_add` |
| Lemma 3.1 (L278), Ramanujan families exist | **excluded** | Quoted without proof; enters as a hypothesis |
| Lemma 3.2 (L284), Hamming bound (3.1) | **done** | `ClassicalCode.hamming_bound` |
| Lemma 3.2, Gilbert–Varshamov bound (3.2) | **done** | `LinearCode.varshamov`, `LinearCode.varshamov_clog` (corrected form, `docs/paper-gaps/trivedi_varshamov_form.tex`) |
| (3.6) (L350), `(1/n) log₂ vol(εn, n) = H(ε) + o(1)` | **done** | `hammingBallCard_le_exp_qaryEntropy`, `exp_qaryEntropy_le_succ_mul_hammingBallCard` (two-sided, with explicit error terms) |
| (3.7), asymptotic Hamming bound | **done** | `ClassicalCode.hamming_bound_entropy` |
| (3.8), asymptotic GV bound for linear codes | **done** | `LinearCode.exists_finrank_eq_minDist_ge_of_entropy` (any finite field), `LinearCode.exists_finrank_eq_minDist_ge_of_binEntropy` (binary) (`Classical/Bounds/VarshamovEntropy.lean`), in finite form without the `o(1)`; Local fix: the range `d ≤ n / 2` (the notes apply it on `(0, 1)`, false above `1/2`), `docs/paper-gaps/trivedi_gv_entropy_form.tex` |
| L360–367, existence of good LDPC codes | **done** | `LinearCode.exists_good_tannerCode` |
| §4 (L368), practical strategy by random sampling | **excluded** | Heuristic, with numerical claims |
| §5 (L411), bit-flip decoder | **done** | `LinearCode.Recommends`, `LinearCode.bitFlipStep` |
| L437, cost per step | **excluded** | Running-time remark |
| Thm 5.1 (L450), parallel decoding corrects a constant fraction | **done** | `LinearCode.hammingDist_bitFlipStep_le`, `LinearCode.hammingDist_bitFlipStep_iterate_le`, `LinearCode.bitFlipStep_iterate_eq` |
| L531, numerical performance | **excluded** | Simulation |

### NAT7038 Hypergraph product codes

| Item | Status | Library / reason |
|---|---|---|
| Def 1.1 (L11), CSS code from two classical codes; (1.2) `k`; (1.3) distance | **done** | `CSSCode`, `CSSCode.distance_toStabCode`, `CSSCode.finrank_logicalZ` |
| Def 2.1 (L52), Tanner graph of a code | **done** | `tannerGraph` (`Stabilizer/ProductCodes/HGP/TannerGraph.lean`) |
| L60–131, product graph and the qubits `n₁n₂ + r₁r₂` | **done** | `hgpQubit`, `CSSCode.hgp` |
| L132 and Lemma 2.2 (L140), `H_X`, `H_Z` of the product and their supports | **done** | `hgpHX_ne_zero_iff_adj`, `hgpHZ_ne_zero_iff_adj` |
| L163, `H_X H_Zᵀ = 0` | **done** | `CSSCode.hgp` (the orthogonality field) |
| (2.5), transpose code `kᵀ = r − n + k` | **done** | `finrank_ofCheck_transpose_add` |
| (2.6), product code `C₁ ⊗ C₂` | **done** | `LinearCode.productCode`, `LinearCode.productCode_eq_span`†, `LinearCode.finrank_productCode` (span of the pure tensors, `docs/paper-gaps/trivedi_product_code_span.tex`) |
| (2.7)–(2.8), `C_X`, `C_Z` through product codes | **done** | `LinearCode.productCode_ofCheck`†, `hgpHX_eq_transpose_productCheck`, `hgpHZ_eq_transpose_productCheck` |
| L230, toric code as a hypergraph product | **done** | `ToricLattice.toricLatticeCode_eq_reindex` |
| Prop 2.3 (L242), number of encoded qubits | **done** | `F2Complex.numLogical_toCSS_product` (corrected, `docs/paper-gaps/trivedi_hgp_logical_count.tex`) |
| Prop 2.4 (L272), `d ≥ min(d₁, d₂, d₁ᵀ, d₂ᵀ)` | **done** | `CSSCode.min_minDist_le_distance_hgp` |
| §3.1 (L385), parameters of quantum expander codes | **done** | `CSSCode.hgp_self_of_linearIndependent`, `CSSCode.numLogical_hgp_transpose_eq_zero` (`docs/paper-gaps/trivedi_hgp_transpose_choice.tex`) |
| Lemma 3.1 (L415), a classical decoder gives a decoder of the product | **done** | `CSSCode.add_hgpZDecoder_mem_C_Z`, `CSSCode.add_hgpXDecoder_mem_C_X`, `CSSCode.exists_hgp_decoders`, `CSSCode.exists_hgpCorrection` (`docs/paper-gaps/trivedi_hgp_decoder_matrices.tex`) |
| L470, the decoder of the quantum expander code | **done** | `CSSCode.exists_hgp_tannerCode_correction`, `CSSCode.exists_hgp_tannerCode_bitFlipCorrection` |

### NAT7038 Quantum Tanner codes

| Item | Status | Library / reason |
|---|---|---|
| §1 (L13), Cayley graphs | **done** | `SimpleGraph.mulCayley_adj_of_inv_mem` |
| L30–60, left–right Cayley complex, its faces, `|Q(v)| = Δ²` | **done** | `LeftRightCayley.face`, `LeftRightCayley.face_injective`, `LeftRightCayley.edgesA`, `LeftRightCayley.edgesB` (corrected edge, `docs/paper-gaps/trivedi_left_right_cayley_edges.tex`), `LeftRightCayley.card_facesAt` |
| L60–75, the code from local tensor codes on `Q(v)` | **done** | `QuantumTanner.code`, `QuantumTanner.checkX`, `QuantumTanner.checkZ`, `QuantumTanner.card_qubits` |
| Thm 1.1 (L76), it is a CSS code | **done** | `QuantumTanner.checkX_le_dual_checkZ`, `QuantumTanner.commute_ofX_place_ofZ_place` |
| §2.1 (L103), rate (2.2) | **done** | `QuantumTanner.card_le_numLogical_add`, `QuantumTanner.rate_bound` |
| §2.2 (L123) and §3 (L127), distance and decoders | **excluded** | "To be written" in the notes |

## Open and restricted rows

| Row | State |
|---|---|
| Part 2 §5.5 Examples | only one hole and the two planar examples |
