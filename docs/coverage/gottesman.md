# Coverage of Gottesman's book on quantum error correction and fault tolerance

**Status.** Ledger, item by item, for the formalization of D. Gottesman, *Surviving as a Quantum
Computer in a Classical World*, draft of 31 March 2026 (`References/Gottesman/QECCbook-2026.pdf`,
377 pages). The developed text is Chapters 1–15 and 17; Chapters 16 and 18–21 are section titles
only in this draft.

Line numbers Lnnn are those of the text extracted by `pdftotext -layout` (one line per printed
line, page headers included); anchors for unnumbered rows point at the section heading or the
first line of the claim and are approximate to within a few lines. Labels are the book's own;
the book's counters skip some numbers (there is no Definition 2.4, 3.8, 4.7, 8.8 or Algorithm
9.1 in the draft), and those are not rows. Mentions of a numbered result outside its statement
(for example the restatement of Theorem 10.4 at L13613) are not rows.

Audit date: 2026-12-09, working tree of that day (the commit was not recorded). Every **done**
row of a theorem, proposition, lemma, corollary or claim was checked against the Lean signature,
not the name or docstring. Definition rows were checked for the existence and shape of the
definition only. A row marked "not audited" was not opened and its status is provisional; on the
same date most such rows were opened against the module summaries and the cited declarations, and
the last four (L12095, L14262, L16083, Lemma 15.6) were then read against the book and the Lean
signatures, so that no row now carries the caveat.

Status values: **done** (a Lean statement with no hypothesis absent from the book's statement and
the same conclusion, or a stronger one; the declaration is named), **restricted** (a Lean
statement with an extra hypothesis, a weaker conclusion, or for a sub-case; the restriction is
named; also used, with "not audited", for content the library has but this audit did not open),
**open** (nothing, or only preliminaries), **excluded** (not a mathematical claim, or a section
that is only a title; reason given). A row whose printed claim is false and whose Lean statement is
the corrected one is **done** with the correction named; these corrections are listed at the end
and, except Prop 15.3, recorded in `docs/paper-gaps/gottesman_errata.tex`. A
degenerate case (zero code, `K = 1`, `k = 0`) excluded by a library convention is not a
restriction.

Status count (recounted by script on 2026-12-30): 320 rows of the tables under
"Chapter-by-chapter status", one status per row; **done** 296, **restricted** 6, **open** 0,
**excluded** 18. The count splits rows on unescaped `|` only: nine rows contain escaped `\|`
(Prop 3.9, L3867–3944, Cor 6.5, Thm 10.4, L11291–11394, Prop 13.4, L12095–12237, Thm 14.6,
Lemma 15.6), which a naive split misreads.

## Chapter-by-chapter status

Declarations are in `FTQCLean/` unless marked (QICLean), which means
`.lake/packages/QICLean/QICLean/`.

### Chapter 1. Quantum errors

| Item | Status | Library / reason |
|---|---|---|
| Def 1.1 (L253), quantum channel | **done** | `KrausFamily`, `KrausFamily.IsTP` (`Quantum/Channel/KrausFamily.lean`); channels are given by finite Kraus families |
| L276–337, unitary channels and Pauli errors | **excluded** | Examples introducing notation; the Pauli matrices are `Pauli` |
| Def 1.2 (L341), dephasing channel | **done** | `dephasingChannel` (`Quantum/Channel/Noise.lean`) |
| Def 1.3 (L478), depolarizing channel | **done** | `depolarizingChannel` (`Quantum/Channel/Noise.lean`) |
| Def 1.4 (L527), Pauli channel | **done** | `pauliChannel`, `bitFlipChannel` (`Quantum/Channel/Noise.lean`, `ErrorModels.lean`) |
| Def 1.5 (L547), amplitude damping | **done** | `amplitudeDampingChannel` (`Quantum/Channel/Noise.lean`) |
| L586–627, photon loss channels | **done** | `erasureChannel`, `isTP_erasureChannel` (`Quantum/Channel/Noise.lean`): with `α = Fin 2` the three Kraus operators of eq. (1.27), qubit in, qutrit `Option (Fin 2)` out (printed factors corrected in the 2026 draft, as here); the multi-photon case is outside the book's scope |
| Def 1.6 (L618), qubit erasure error | **done** | `erasureChannel` (`Quantum/Channel/Noise.lean`), `erasureOp` (`Quantum/Code/Erasure.lean`) |
| Def 1.7 (L643), multi-qubit Pauli channel | **done** | `multiQubitPauliChannel` (`Quantum/Channel/Twirling.lean`) |
| Def 1.8 (L659), independent channel | **done** | `ManyBody.prodFamily` |
| Def 1.9 (L687), weight-`t` operator, `t`-qubit error map | **done** | `KrausFamily.IsSiteErrors` (`Quantum/Channel/Noise.lean`), `ManyBody.weightAtMostOperators`† |
| Def 1.10 (L711), `t`-qubit erasure | **done** | `KrausFamily.IsErasures` (`Quantum/Channel/Noise.lean`) |
| Thm 1.1 (L730), independent channel close to a `t`-qubit error map | **done** | `theorem_1_1` (`Quantum/Channel/Diamond/IndependentNoiseBook.lean`): the printed statement, constants `5` and `(4e+2)ε`, hypotheses `‖ℰᵢ − ℐ‖_◇ < ε ≤ (t+1)/(n−t−1)` (read in `ℝ`) and `ε ≤ 1/3`; stronger `theorem_1_1_of_succ_le`† (only `t + 1 ≤ n`, any `ε`). The qubit set is nonempty (with `n = 0` the printed claim fails for negative `ε`; a degenerate case). The construction of the book's proof, `exists_siteErrors_approx_of_card_le`† and `exists_siteErrors_approx_choose_of_card_le`† (`IndependentNoise.lean`), has weaker constants; the module records gaps in the book's proof (eqs. (1.60), (1.63), (1.65)) |
| Lemma 1.2 (L762), binomial tail bounds (a), (b) | **done** | `binomial_tail_le` (`ForMathlib/Combinatorics/BinomialTail.lean`), `sum_choose_mul_pow_le` (`Quantum/Channel/Diamond/DiamondBounds.lean`); `0 < t < n` not needed |
| Lemma 1.3 (L826), Kraus form of a channel near the identity | **done** | `lemma_1_3`, sharper `exists_kraus_near_id` (`Quantum/Channel/Diamond/IndependentNoise.lean`) |
| §1.4 (L1077), errors during computation | **excluded** | Preview of Chapter 10; the location model is the rows of §10.1 |

### Chapter 2. Basics of quantum error correction

| Item | Status | Library / reason |
|---|---|---|
| Thm 2.1 (L1154), no-cloning | **done** | `no_cloning`, `no_cloning_linear` (`Quantum/Channel/Capacity/NoCloning.lean`) |
| §2.2 (L1193–1271), the 3-qubit bit-flip code corrects one bit flip and no phase flip | **done** | `BitFlip3.corrects_bitFlipErrors`, `BitFlip3.not_corrects_Z` (`Codes/Quantum/Small/Repetition.lean`) |
| §2.2.3 (L1272), the 3-qubit phase-flip code | **done** | `PhaseFlip3.corrects_phaseFlipErrors` on `PhaseFlip3.codewordSpan`, the `H^⊗3` image of the bit-flip code, with `PhaseFlip3.toMatrix_phaseFlipError_eq` (`Codes/Quantum/Small/PhaseFlip3.lean`); stabilizer form `PhaseFlip3.code`, `PhaseFlip3.correctsPaulis_singleZ` (`Stabilizer/Concatenation/Decoding.lean`) |
| §2.3 (L1313), the 9-qubit code corrects every single-qubit error | **done** | `ShorStates.corrects_siteErrors`, `ShorStates.corrects_pauli_weight_le_one` (`Codes/Quantum/Small/ShorStates.lean`) |
| §2.4.1 (L1372), continuous phase rotation, discretized | **done** | `coeff_rot`, `twirl_single_rot` (`Quantum/Channel/ErrorModels.lean`, eqs. (2.20)–(2.21)); `AncillaMeas.extract_rot` (eq. (2.22)), `AncillaMeas.syndrome_measurement_rot` (eqs. (2.23)–(2.24)) (`Stabilizer/Hilbert/AncillaMeasurement.lean`) for any stabilizer code with nonzero syndrome of `Z_i`, which the nine-qubit code has by distance 3; `FiveQubit513.syndrome_measurement_rot` |
| Def 2.1 (L1417), QECC `(U, ℰ)` | **done** | `IsQECCWith`, `IsQECC` (`Quantum/Channel/Recovery/Correction.lean`) |
| Prop 2.2 (L1447), constants independent of the codeword | **done** | `isQECCWith_iff_forall_exists_scalar`, `IsQECCWith.exists_map_map_eq_smul` |
| Prop 2.3 (L1491), encoders with the same image | **done** | `isQECC_congr_range` (`Quantum/Channel/Recovery/Correction.lean`) |
| Thm 2.4 (L1538), linearity of correction | **done** | `IsQECCWith.span`, `isQECCWith_span_iff`, `QCode.corrects_span_iff` |
| Cor 2.5 (L1563), Paulis of weight `≤ t` suffice | **done** | `IsQECCWith.of_subset_span`, `QCode.corrects_siteErrors_iff_pauli` (`Stabilizer/Hilbert/PauliBridge.lean`) |
| Thm 2.6 (L1602), a `t`-error-correcting code corrects small independent noise | **done** | `diamondNorm_logical_sub_id_le` (`Quantum/Channel/Diamond/IndependentNoise.lean`), for sites of any dimension. Correction: non-strict `≤` in hypothesis and conclusion; the printed strict bound (2.44) fails for `t ≥ n`, where both sides are `0` |
| L1675–1693, sufficient conditions (nondegenerate orthogonal coding) | **done** | `QCode.corrects_iff_of_orthonormal` (`Quantum/Code/Conditions.lean`), the conditions on an orthonormal basis |
| Thm 2.7 (L1699), QECC conditions | **done** | `isQECC_iff_corrects` (`Quantum/Channel/Recovery/CodeRecovery.lean`) |
| Def 2.2 (L1745), degenerate code | **done** | `QCode.IsDegenerate` (`Quantum/Code/Bounds.lean`) |
| Def 2.3 (L1763), distance | **done** | `QCode.DistGE`, `QCode.distance` (`Quantum/Code/Distance.lean`) |
| Cor 2.8 (L1772), distance `d` corrects `⌊(d−1)/2⌋` | **done** | `QCode.distGE_iff_corrects_siteErrors` (with the converse) |
| Def 2.5 (L1803), degenerate code of distance `2t+1` | **done** | `QCode.IsDegenerateFor` (`Quantum/Code/Bounds.lean`) |
| Def 2.6 (L1817), error-detecting code | **done** | `QCode.Detects` (`Quantum/Code/Basic.lean`) |
| Thm 2.9 (L1827), detection conditions | **done** | `QCode.mem_detectable_iff_projMatrix`, `QCode.mem_detectable_iff_forall_projMatrix_mulVec` (`Quantum/Code/Conditions.lean`) |
| Def 2.7 (L1856), detectable errors | **done** | `QCode.detectable` (`Quantum/Code/Basic.lean`) |
| Thm 2.10 (L1866), `d − 1` erasures | **done** | `QCode.distGE_succ_iff_corrects_erasureErrors` (`Quantum/Code/Erasure.lean`) |
| Prop 2.11 (L1885), equivalent forms of the conditions | **done** | `QCode.corrects_iff_diag`, `corrects_iff_self_diag`, `corrects_iff_conjTranspose_mul_self` (`Quantum/Code/Conditions.lean`) |
| Prop 2.12 (L1941), erasures on `S` corrected iff `ρ_S` is independent of the codeword | **done** | `QCode.corrects_erasureErrorsOn_iff_reducedOn`, `QCode.corrects_erasureErrorsOn_iff_detects` (`Quantum/Code/ErasureFamily.lean`), for an arbitrary family of erased sets; one set at a time `QCode.corrects_erasureOp_iff`, `QCode.detects_supportedOperators_iff_reducedOn` (`Quantum/Code/Erasure.lean`) |
| Def 2.8 (L2018), equivalent codes | **done** | `QCode.IsEquivalent` (`Quantum/Code/Equivalence.lean`), any local dimension |
| Prop 2.13 (L2023), equivalence preserves `k` and `d` | **done** | `IsEquivalent.finrank_eq`, `IsEquivalent.distance_eq` (`Quantum/Code/Equivalence.lean`) |
| §2.6 (L1969), what makes a good QECC | **excluded** | Discussion of rates and goals |

### Chapter 3. Stabilizer codes

| Item | Status | Library / reason |
|---|---|---|
| §3.1 (L2051–2134), syndrome measurement and stabilizer of the 9-qubit code | **done** | `ShorStates.codeSpan_eq_codeSpace`, `ShorStates.distance_codeSpan` (`Codes/Quantum/Small/ShorStates.lean`) |
| Def 3.1 (L2140), Pauli group | **done** | `Pauli`, `GenPauli` (`Pauli/Qubit.lean`, `Pauli/Basic.lean`) |
| Def 3.2 (L2171), Pauli group modulo phases | **done** | `Pauli.toSymp`, `StabCode.hat` |
| Def 3.3 (L2196), stabilizer `S(T)` | **done** | `QCode.pauliStabilizer` (`Stabilizer/Hilbert/CodeSpace.lean`) |
| Prop 3.1 (L2203), `S(T)` is an Abelian group without `−I` | **done** | `QCode.neg_one_mem_pauliStabilizer_iff`, `QCode.stabCode` (a `StabCode` is a subgroup without `−1`, hence Abelian) |
| Def 3.4 (L2226), code space `𝒯(S)` | **done** | `StabCode`, `StabCode.codeSpace` |
| Def 3.5 (L2241), stabilizer code | **done** | `QCode.IsStabilizerCode`, `QCode.isStabilizerCode_iff` |
| Prop 3.2 (L2246), `S = S(𝒯(S))` | **done** | `StabCode.pauliStabilizer_codeSpace` |
| L2288–2326, projector onto the code space | **done** | `StabCode.projector_eq_projMatrix`, `IsGeneratedBy.projector_eq_prod` |
| Prop 3.3 (L2331), `dim 𝒯(S) = 2^{n−r}` | **done** | `StabCode.finrank_codeSpace`, `finrank_codeSpace_mul_card` |
| Def 3.6 (L2366), stabilizer state | **done** | `StabCode.finrank_codeSpace_eq_one_iff` |
| Def 3.7 (L2392), normalizer | **done** | `StabCode.normalizer` (`Stabilizer/Normalizer.lean`) |
| Thm 3.4 (L2416), undetectable errors and distance | **done** | `StabCode.toMatrix_mem_detectable_iff`, `StabCode.distance_codeSpace` (`Stabilizer/Hilbert/Detection.lean`) |
| Thm 3.5 (L2470), correctable Pauli sets | **done** | `StabCode.corrects_codeSpace_iff` (`Stabilizer/Hilbert/Detection.lean`) |
| Prop 3.6 (L2501), degenerate for `ℰ` iff `E₁†E₂ ∈ S` | **done** | `StabCode.isDegenerate_codeSpace_iff` (`Stabilizer/Hilbert/Detection.lean`), for an arbitrary set of Pauli errors; correction (in the docstring): `E₁`, `E₂` of different classes and `E₁†E₂ ∈ S` up to phase. Weight-`t` form `StabCode.isDegenerateFor_codeSpace_iff` |
| Def 3.9 (L2508), degenerate stabilizer code | **done** | `StabCode.IsDegenerate` (`Stabilizer/Distance.lean`) |
| Def 3.10 (L2525), error syndrome | **done** | `syndrome`, `syndromeHom` (`Stabilizer/Syndrome.lean`) |
| Prop 3.7 (L2544), properties of `c` and `σ` | **done** | `syndrome_mul`, `Pauli.commute_iff` |
| Prop 3.8 (L2551), same syndrome iff same coset of `N(S)` | **done** | `IsGeneratedBy.syndrome_eq_iff` |
| Prop 3.9 (L2568), `\|N(S)\| = 4 · 2^{n+k}` | **done** | `StabCode.card_normalizer` |
| Prop 3.10 (L2573), same coset of `S` iff same action | **done** | `StabCode.forall_mulVec_eq_iff` (`Stabilizer/Hilbert/Sectors.lean`), for all Paulis, not only the normalizer |
| Thm 3.11 (L2586), `N(S)/S ≅ P_k` | **done** | `LogicalFrame.quotientEquiv` (`Stabilizer/Logical.lean`); the isomorphism depends on a chosen logical frame (book remark corrected in the module) |
| Thm 3.12 (L2602), syndromes of correctable errors | **done** | `CorrectsPaulis.syndrome_eq_iff`, `syndrome_injOn_of_not_isDegenerateFor` (`Stabilizer/Distance.lean`). Correction: the first sentence is false for the nondegenerate five-qubit code with the set `{I, M}`; the Lean statement is what the proof gives (erratum in the docstring) |
| Prop 3.13 (L2692), syndrome probabilities (a)–(c) | **done** | `synProb`, `synSuccProb` (definitions are (3.22), (3.23)), `sum_synProb`, `succProb_eq_sum_synSuccProb` (`Stabilizer/Decoding/MLDecoding.lean`) |
| L2679–2736, maximum-likelihood decoding is optimal | **done** | `succProb_le_of_isMaxLikelihood` (`Stabilizer/Decoding/MLDecoding.lean`) |
| Def 3.11 (L2752), binary symplectic representation | **done** | `Pauli.toSymp`, `toSympHom` |
| Def 3.12 (L2765), symplectic form | **done** | `Symp.form` (`Symplectic/Basic.lean`) |
| Prop 3.14 (L2768), `v_P ⊙ v_Q = c(P, Q)` | **done** | `Pauli.commute_iff`, `commute_iff_isIsotropic` (`Pauli/Qubit.lean`, `Pauli/Image.lean`) |
| Def 3.13 (L2815), symplectic dual | **done** | `Symp.dual` |
| Def 3.14 (L2823), independent Paulis | **done** | `Pauli.IsIndependent` (`Pauli/Independent.lean`) |
| Lemma 3.15 (L2835), prescribed commutation values | **done** | `exists_forall_form_eq`, `card_forall_form_eq` (`Pauli/Independent.lean`), for every prime field |
| Prop 3.16 (L2848), every syndrome occurs | **done** | `IsBasis.exists_syndrome_eq`, `syndrome_surjective_iff` |

### Chapter 4. Classical error correction

| Item | Status | Library / reason |
|---|---|---|
| Def 4.1 (L2929), classical code | **done** | `ClassicalCode`, `ClassicalCode.Corrects` (`Classical/Code.lean`) |
| Def 4.2 (L3007), distance | **done** | `ClassicalCode.minDist`, `HasParams` |
| Prop 4.1 (L3019), detection, correction, erasures from the distance | **done** | `detectsErrors_iff`, `correctsErrors_iff`, `correctsErasures_iff` (`Classical/Code.lean`), with converses |
| Def 4.3 (L3039), linear code | **done** | `LinearCode` |
| Def 4.4 (L3046), generator matrix | **done** | `LinearCode.ofGenerator`, `exists_generator` |
| Prop 4.2 (L3050), the code is the row space of `G` | **done** | `LinearCode.mem_ofGenerator` |
| Def 4.5 (L3057), parity-check matrix | **done** | `LinearCode.ofCheck`, `exists_check` |
| Thm 4.3 (L3065), shapes of `G` and `H` | **done** | `card_eq_finrank_of_ofGenerator_eq`, `card_add_finrank_of_ofCheck_eq` (`Classical/Linear.lean`) |
| Def 4.6 (L3081), syndrome | **done** | `IsSyndromeDecoder` (`Classical/Decoding.lean`); the syndrome is `H *ᵥ e` |
| Thm 4.4 (L3089), syndromes distinguish correctable errors | **done** | `LinearCode.corrects_translations_iff` with `exists_isSyndromeDecoder_iff` |
| Prop 4.5 (L3110), distance is the least weight | **done** | `LinearCode.natCast_le_minDist_iff`, `exists_hammingNorm_eq_minDist` |
| Thm 4.6 (L3124), `C` corrects `ℰ` iff `e + f ∉ C` | **done** | `LinearCode.corrects_translations_iff` (any field) |
| Def 4.8 (L3168), Hamming code | **done** | `binaryHammingCode`, `binaryHammingCode_hasParams` (`Classical/HammingCode.lean`) |
| Def 4.9 (L3203), `ℛ(1, m)` | **done** | `reedMuller` (`Classical/ReedMuller/Basic.lean`) |
| Thm 4.7 (L3216), `ℛ(1, m)` is `[2^m, m+1, 2^{m−1}]` | **done** | `finrank_reedMuller_one`, `two_mul_hammingNorm_of_mem_reedMuller_one` |
| Def 4.10 (L3235), `ℛ(r, m)` | **done** | `reedMuller` |
| Thm 4.8 (L3264), parameters of `ℛ(r, m)` | **done** | `reedMuller_hasParams`, `minDist_reedMuller` (`Classical/ReedMuller/Distance.lean`) |
| Claim 4.9 (L3297), the induction step | **done** | `two_mul_le_minDist_reedMuller_succ` |
| Def 4.11 (L3331), dual code | **done** | `LinearCode.dual` (`Classical/Dual.lean`) |
| Thm 4.10 (L3357), punctured `ℛ(1, m)` is the dual Hamming code | **done** | `restrict_span_coord_eq_dual_binaryHammingCode` |
| Thm 4.11 (L3374), `ℛ(r, m)^⊥ = ℛ(m − r − 1, m)` | **done** | `dual_reedMuller` |
| Cor 4.12 (L3396), self-dual and weakly self-dual Reed–Muller codes | **done** | `isSelfDual_reedMuller`, `isWeaklySelfDual_reedMuller` |
| Def 4.12 (L3414), linear code over `GF(q)` | **done** | `LinearCode` over a field |
| Thm 4.13 (L3431), non-binary correction criterion | **done** | `LinearCode.corrects_translations_iff` |
| Thm 4.14 (L3459), `q`-ary Hamming codes | **done** | `exists_hasParams_hamming` (`Classical/HammingCode.lean`); `r ≥ 2` (for `r = 1` the code is zero) |
| Def 4.13 (L3486), Reed–Solomon code | **done** | `reedSolomon` (`Classical/Algebraic/ReedSolomon.lean`) |
| Thm 4.15 (L3499), Reed–Solomon parameters | **done** | `reedSolomon_hasParams`, `isMDS_reedSolomon`; `1 ≤ k` (the zero code otherwise) |
| Thm 4.16 (L3529), Hamming bound | **done** | `ClassicalCode.hamming_bound`, `hamming_bound_entropy` (`Classical/Bounds/HammingAndGilbertVarshamov.lean`) |
| Lemma 4.17 (L3568), entropy form of binomials | **done** | `choose_le_exp_binEntropy`, `exp_binEntropy_le_succ_mul_choose` (`ForMathlib/Combinatorics/BinomialEntropy.lean`), with explicit error terms |
| Def 4.14 (L3596), perfect code | **done** | `IsPerfect` (`Classical/Bounds/HammingAndGilbertVarshamov.lean`) |
| Thm 4.18 (L3607), Gilbert–Varshamov bound | **done** | `ClassicalCode.gilbert_varshamov`, `gilbert_varshamov_entropy`; linear form `LinearCode.gilbert_varshamov` |
| Thm 4.19 (L3669), Singleton bound | **done** | `ClassicalCode.singleton_bound`, `LinearCode.singleton_bound` (`Classical/Bounds/Singleton.lean`) |
| Def 4.15 (L3678), MDS code | **done** | `IsMDS` |
| Thm 4.20 (L3694), the dual of an MDS code is MDS | **done** | `IsMDS.dual`, `IsMDS.minDist_dual` (`Classical/Bounds/Singleton.lean`) |

### Chapter 5. Quantum codes from classical codes

| Item | Status | Library / reason |
|---|---|---|
| Def 5.1 (L3736), CSS code | **done** | `CSSCode` (`Stabilizer/CSS.lean`) |
| Thm 5.1 (L3790), CSS construction `[[n, k₁ + k₂ − n, ≥ min(d₁, d₂)]]` | **done** | `CSSCode.ofDualLe`, `numLogical_ofDualLe`, `min_minDist_le_distance_ofDualLe` |
| L3867–3944, codewords of a CSS code in the two bases | **done** | `CSSCode.cosetState`, `cosetState_eq_iff`, `star_cosetState_dotProduct_eq_zero`, `star_cosetState_dotProduct_self`, `span_cosetState_eq_codeSpace` (`Stabilizer/CSS.lean`, eqs. (5.6)–(5.7)); `CSSCode.sum_neg_one_pow_dotProduct`, `transversalH_mulVec_cosetState`, `transversalH_mulVec_cosetState_eq_sum` (`FT/Transversal/LogicalClifford.lean`, eqs. (5.8)–(5.13)); eq. (5.5) `CSSCode.projector_xStabPart_ofDualLe` (and `projector_xStabPart`, `projector_zStabPart`), `Π = Π₁Π₂` `CSSCode.projector_toStabCode_eq_mul`, `Π₁\|y⟩ = [y ∈ C₁]\|y⟩` `projector_zStabPart_mulVec_single`, `Π₂\|u⟩ ∝ \|u + C₂⊥⟩` `projector_xStabPart_mulVec_single`, the count `2^{k₁+k₂−n}` of linearly independent coset states `ncard_cosetState_image_ofDualLe`, `linearIndepOn_cosetState` (`FT/Gadget/CSSCodewordProjectors.lean`) |
| L3945–3981, error correction for a CSS code by two classical decoders | **done** | `CSSCode.classicalRecovery_syndrome`, `toSymp_classicalRecovery_eq`, `exists_classicalRecovery_mulVec_eq_smul`, `toSymp_classicalRecovery_minWeightDecoder` (`Stabilizer/Decoding/MLDecoding.lean`); Figure 5.1: `AncillaMeas.synFilter_unit`, `cnotList_mulVec_joint_of_mem_syndromeSpace`; the Hadamard rotation `PauliAut.transversalH_ofZ` |
| Thm 5.2 (L4060), weakly self-dual additive `GF(4)` code gives a stabilizer code | **done** | `StabCode.ofAdditiveGF4`, `numLogical_ofAdditiveGF4_add`, `distGE_ofAdditiveGF4_iff` (`Stabilizer/Qudit/GF4.lean`) |
| Prop 5.3 (L4077), Hermitian dual = trace-Hermitian dual | **done** | `traceHermDual_eq_hermitianDual` (`Stabilizer/Qudit/GF4.lean`) |
| Thm 5.4 (L4103), quantum Hamming codes `[[n, n − 2r, 3]]` from `GF(4)` | **done** | `hasParams_code` (`Stabilizer/Qudit/PrimePower.lean`); `r ≥ 2` (degenerate otherwise) |

### Chapter 6. The Clifford group

| Item | Status | Library / reason |
|---|---|---|
| Def 6.1 (L4202), Clifford group | **done** | `Clifford` (`Clifford/Matrix/Group.lean`) |
| Def 6.2 (L4222), Clifford group modulo phases | **done** | `PauliAut` (`Clifford/PauliAut.lean`), quotients in `Clifford/Matrix/Quotient.lean` |
| Thm 6.1 (L4334), same conjugation action gives equality up to phase | **done** | `Matrix.exists_smul_eq_of_forall_conj_eq` (any spanning set) |
| Proc 6.1 (L4389), the unitary of a homomorphism of `P_n` | **done** | `exists_unitary_of_hom` (`Clifford/Matrix/Quotient.lean`); the normalization `M(iI) = iI` is explicit (without it no unitary exists) |
| Prop 6.2 (L4509), `UPU† = ±P` for all `P` gives a Pauli up to phase | **done** | `exists_smul_toMatrix_of_conj_eq_or_neg` |
| Thm 6.3 (L4540), `C_n / (P_n · phases) ≅ Sp(2n, Z₂)` | **done** | `Clifford.quotientEquivSymplectic`, `toSymplectic_surjective` |
| Proc 6.2 (L4579), tableau update | **done** | `runCircuit`, `tableau_mul_xImg` (`Clifford/TableauSim.lean`, `Clifford/Tableau.lean`) |
| Proc 6.3 (L4632), stabilizer update | **done** | `StabFrame.map`, `map_codeSpace` |
| Prop 6.4 (L4731), half the stabilizer commutes with `P` | **done** | `two_mul_card_commute` (`Clifford/Frame.lean`) |
| Cor 6.5 (L4747), `\|T′\| = \|T\|` | **done** | `card_measureSubgroup` |
| Thm 6.6 (L4763), stabilizer after a Pauli measurement | **done** | `IsValid.stabilizer_measure`, `IsValid.measured` |
| Proc 6.4 (L4800), measurement simulation | **done** | `measStep`, `randUpdate`, `detProduct` (`Clifford/TableauSim.lean`) |
| Thm 6.7 (L4883), Gottesman–Knill | **done** | `gottesman_knill` (`Clifford/TableauSim.lean`): adaptive circuits, cost `6 n² m` |
| Thm 6.8 (L4938), `H`, `S`, CNOT and phases generate `C_n` | **done** | `exists_smul_mem_closure_gateSet` (`Clifford/Matrix/Generation.lean`) |
| Proc 6.5 (L5092), synthesis of a Clifford circuit | **done** | `Realizes`, `exists_eq_length_le` (`Clifford/Synthesis.lean`) |
| Proc 6.6 (L5180), standard encoding circuit | **done** | `stdEncoder`, `length_stdEncoder` (`Clifford/StandardEncoder.lean`) |
| L5296–5326, encoding with specified logical Paulis | **done** | Option 1: `StabFrame.IsValid.exists_encoderCircuit` (`Clifford/Synthesis.lean`); option 2: `StdEncoder.exists_optionTwo`, `StdEncoder.exists_optionTwo_encoder` (`Clifford/LogicalEncoder.lean`); eqs. (6.100)–(6.102): `cyclicLogicalX_eq_neg`, `correctedEncoder_apply`, `toMatrix_encoder_logicalX_mulVec` (`Codes/Quantum/Small/FiveQubitFacts.lean`) |
| Thm 6.9 (L5332), the Clifford group plus any gate is dense | **done** | `Clifford.dense_specialUnitaryGroup`, `Clifford.specialUnitaryGroup_subset_closure` (`Clifford/Matrix/Universality.lean`), for every number of qubits `n` (closing maximality of `C_n` among groups finite modulo phases via `UniversalityInfinite.cliffordMaximal` in `Clifford/Maximal.lean`, Nebe–Rains–Sloane); monoid/register-block form `QCode.exists_mem_submonoid_norm_sub_lt` (`FT/Gadget/TeleportedClifford/AnyUUniversal.lean`) |

### Chapter 7. Bounds on quantum codes

| Item | Status | Library / reason |
|---|---|---|
| Thm 7.1 (L5381), quantum Gilbert–Varshamov bound | **done** | `StabCode.exists_distGE_of_gilbertVarshamov` (`Stabilizer/Bounds/Counting.lean`) |
| L5388, asymptotic form (7.2) | **done** | `StabCode.exists_distGE_of_qaryEntropy` (`Stabilizer/Bounds/GilbertVarshamovEntropy.lean`): `k log 2 + n · qaryEntropy 4 (d/n) ≤ n log 2` gives a stabilizer with `k` encoded qubits and distance at least `d`, for every `n` (no error term), with no hypothesis on `d` (`Real.log_two_le_qaryEntropy_four`) |
| Thm 7.2 (L5464), quantum Hamming bound (nondegenerate) | **done** | `QCode.hamming_bound` (`Quantum/Code/Bounds.lean`), every `((n, K, 2t+1))_q` code; qudit and stabilizer versions |
| Thm 7.3 (L5535), quantum Singleton bound | **done** | `QCode.singleton_bound`, `singleton_bound_pow` (`Quantum/Code/Enumerators/Singleton.lean`); `K ≥ 2` (false for `K = 1`) |
| Lemma 7.4 (L5548), `((n, q, d))_q` forces `n ≥ 2(d − 1) + 1` | **done** | `two_mul_add_one_le_card_of_distGE` |
| Def 7.1 (L5669), weight enumerator `A` | **done** | `QCode.weightCoeff`, `weightEnumerator` (`Quantum/Code/Enumerators/WeightEnumerator.lean`) |
| Prop 7.5 (L5685), `A` of a stabilizer code | **done** | `weightCoeff_codeSpace` (`Quantum/Code/Enumerators/LinearProgramming.lean`) |
| Def 7.2 (L5739), dual enumerator `B` | **done** | `QCode.dualWeightCoeff` |
| Prop 7.6 (L5755), `B` of a stabilizer code | **done** | `dualWeightCoeff_codeSpace` |
| Thm 7.7 (L5811), `A₀ = B₀ = 1`, `B_j ≥ A_j ≥ 0`, distance iff `A_j = B_j` for `j < d` | **done** | `weightCoeff_zero`, `dualWeightCoeff_zero`, `weightCoeff_le_dualWeightCoeff`, `weightCoeff_nonneg`, `distGE_iff_weightCoeff_eq_dualWeightCoeff` |
| Def 7.3 (L5908), pure code | **done** | `QCode.IsPure` |
| Thm 7.8 (L5928), quantum MacWilliams identity | **done** | `QCode.macWilliams`, `macWilliams_enumerator` |
| Def 7.4 (L6147), shadow enumerator | **done** | `QCode.shadowCoeff`, `shadowEnumerator` |
| Thm 7.9 (L6162), shadow positivity and identity | **done** | `QCode.shadowCoeff_nonneg`, `QCode.shadow_macWilliams` |
| L6255, there is no `((3, 2, 2))` code | **done** | `not_hasParams_three_two_two` (`Quantum/Code/Enumerators/LinearProgramming.lean`) |

### Chapter 8. Qudit codes

| Item | Status | Library / reason |
|---|---|---|
| Def 8.1 (L6398), qudit Pauli group, prime `p` | **done** | `QuditPauli` (`Pauli/Qudit.lean`) |
| Prop 8.1 (L6487), `c(P, Q) = v_P ⊙ v_Q` | **done** | `QuditPauli.commute_iff`, `QuditStabCode.commute_iff_isIsotropic` |
| Def 8.2 (L6508), the `GF(p²)` form | **done** | `Symp.frobStar`, `altProd` (`Pauli/GaloisQudit.lean`) |
| Thm 8.2 (L6522), commutation through the `GF(p²)` form | **done** | `commute_iff_frobStar_eq_zero` |
| Def 8.3 (L6558), Paulis over `GF(q)` | **done** | `FieldPauli`, `EvenFieldPauli` |
| Thm 8.3 (L6657), commutation through the trace form | **done** | `commute_iff_traceStar_eq_zero` |
| L6664–6693, other dimensions | **done** | `ModularPauli`, `ModularPauli.toMatrix_injective`, `ModularPauli.exists_scalar_mul_ofSymp_pow_eq_one`, `ModularPauli.equivPauli`, `ModularPauli.niceErrorBasis` (`Pauli/ModularQudit.lean`, `ZMod (2 * d)` phases for every `d`); unified `FullQuditPauli` (`Pauli/QuditFull.lean`); prime-power tensor nice error basis `NiceErrorBasis.primeFactorBasis`, `NiceErrorBasis.exists_of_primeFactorization` (`Pauli/NiceErrorBasisProd.lean`); coprime CRT group isomorphism and Kronecker matrix equivalence `QuditPauli.coprimeEquiv`, `QuditPauli.crtMatrixEquiv`, `QuditPauli.toMatrix_reindex_crtEquiv` (`Pauli/CoprimeQudit.lean`); `orderOf_X_heisenbergWeyl_nine`, `pow_three_eq_one_galoisField_nine` (`Pauli/DualBasis.lean`). Book erratum (`Pauli/ModularQudit.lean`): adjoining `i` gives order-`d` matrices only for `d ≡ 2 mod 4` (`ModularPauli.bookGroup_eq_range_of_mod_four_eq_two`), while for `4 ∣ d` no scalar multiple of `X Z` in `ModularPauli.bookGroup` has order `d` (`ModularPauli.bookGroup_eq_range_of_four_dvd`, `ModularPauli.pow_ne_one_of_four_dvd`) |
| Def 8.4 (L6698), nice error basis | **done** | `NiceErrorBasis` (`Pauli/GaloisQudit.lean`) |
| Prop 8.4 (L6709), the indices form a group | **done** | `NiceErrorBasis.instGroupIndexGroup` |
| Def 8.5 (L6729), index group | **done** | `NiceErrorBasis.IndexGroup` |
| Def 8.6 (L6750), `GF(q)` stabilizer | **done** | `FieldStabCode`, `EvenFieldStabCode` (`Stabilizer/Qudit/PrimePower.lean`, `EvenField.lean`) |
| Def 8.7 (L6775), true `GF(q)` stabilizer | **done** | `FieldStabCode.IsTrue`, `EvenFieldStabCode.IsTrue` |
| Prop 8.5 (L6787), `S(Q)` is a `GF(q)` stabilizer; `S(𝒯(S)) = S` | **done** | `QCode.fieldStabCode`, `FieldStabCode.fieldPauliStabilizer_codeSpace` |
| Thm 8.6 (L6793), `GF(p)` stabilizer codes: dimension, undetectable errors, distance | **done** | `QuditStabCode.finrank_codeSpace`, `toMatrix_mem_detectable_iff`, `distance_codeSpace` (`Stabilizer/Qudit/Prime.lean`); prime powers in `PrimePower.lean`, `EvenField.lean` |
| L6833–6920, the distance-2 code and the 5-qudit code | **done** | Eqs. (8.55)–(8.62): `QuditDistTwo.code`, `numLogical_code`, `distance_eq_two`, `form_single_M₁`, `form_single_M₂`; `FieldDistTwo.isTrue_code`, `numLogicalF_code`, `distance_eq_two`, `numLogical_toQudit_code`, `distGE_two_toQudit`; `FieldStabCode.distance_fiveRegister`, `EvenFieldStabCode.distance_fiveRegister`; non-perfectness `FiveQudit513.card_weight_lt_two_lt_card_syndromes` (`Stabilizer/Qudit/CodeFamilies.lean`); the failure (8.59) in `Stabilizer/Qudit/GaloisReduction.lean`; uniqueness of the 5-qubit code up to local unitaries `FiveQubit513.exists_localUnitary_eq_cyclic`, `FiveQubit513.exists_localUnitary_eq`, `FiveQubit513.isEquivalent_codeSpace_cyclic` (`Codes/Quantum/Small/FiveQubitUnique.lean`); Table 8.1 and inequivalent 5-qudit codes for `q ≥ 4` (`FieldStabCode.not_locallyEquivalent_hatF_polynomialFive_fiveRegister` in `Stabilizer/Qudit/FiveQuditTable.lean`, `FieldStabCode.not_locallyEquivalent_polynomialFive_fiveRegister`, `EvenFieldStabCode.not_locallyEquivalent_polynomialFive_fiveRegister` in `Stabilizer/Qudit/PrimePowerCodesExtra.lean`). Book erratum (`Stabilizer/Qudit/FiveQutritUnique.lean`): for `p = 3` the 5-qutrit stabilizer code is in fact unique up to permutations and single-qutrit Cliffords (`QuditStabCode.exists_localMap_hat_eq_of_five_one_three`) |
| Thm 8.7 (L6964), qudit CSS codes | **done** | `hasParams_codeSpace_ofCSS` (`PrimePower.lean`, `EvenField.lean`) |
| Def 8.9 (L7005), polynomial codes | **done** | `polynomialCode` (`PrimePower.lean`) |
| Thm 8.8 (L7025), polynomial code parameters | **done** | `hasParams_codeSpace_polynomialCode`, `distance_polynomialCode`; `1 ≤ k₂` (degenerate otherwise) |
| Def 8.10 (L7118), qudit Clifford group | **done** | `BookClifford` (`Clifford/QuditGenerationAll.lean`) |
| Thm 8.9 (L7181), `ℱ`, `B`, SUM and phases generate `C_n(p)` | **done** | `BookClifford.closure_gateSet`, every prime `p` |

### Chapter 9. Concatenated codes, convolutional codes, information theory

| Item | Status | Library / reason |
|---|---|---|
| Def 9.1 (L7253), concatenated code | **done** | `QCode.concat`, `concatEncoder` (`Quantum/Code/Concatenation.lean`); `StabCode.concat` |
| Prop 9.1 (L7295), distance `≥ d₁ d₂` | **done** | `QCode.DistGE.concat`, `HasParams.concat` |
| Def 9.2 (L7327), iterated concatenation | **done** | `concatPower`, `distGE_range_concatPower` |
| Proc 9.1 (L7338), stabilizer of a concatenated stabilizer code | **done** | `StabCode.concat`, `IsGeneratedBy.concat` (`Stabilizer/Concatenation.lean`); the `[[25, 1, 9]]` instance `distance_code25` |
| L7401–7451, decoding concatenated codes | **done** | `LevelDecoding.levelDecode`, `fails_of_levelDecode_ne_zero`, `prob_fails_succ_le`, `prob_levelDecode_ne_zero_le`, `tendsto_prob_levelDecode_ne_zero` (eqs. (9.1)–(9.3) as upper bounds), `StabCode.Frame.prob_levelDecode_blockDecoder_le` (`Stabilizer/Concatenation/Decoding.lean`); the 125-qubit example: `FiveQubit513.levelResidual_physicalError`, `FiveQubit513.correctsPaulis_code125` (`Stabilizer/Concatenation/FiveQubit.lean`), with the fully recursive decoder |
| Def 9.3 (L7485), quantum convolutional code | **done** | `Convolutional.General.Encoder`, `Encoder.code` (`Stabilizer/Convolutional/General.lean`); `QConvCode` |
| Prop 9.2 (L7650), commutation of shifted Paulis | **done** | `polyForm_eq_zero_iff` (`Stabilizer/Convolutional.lean`) |
| Alg 9.2 (L7706), quantum Viterbi algorithm | **done** | Most-likely error: `QConvCode.viterbiDecodeML`, `viterbiDecodeML_spec`, `viterbiDecodeML_isMostLikely_given_syndrome` (`Stabilizer/Convolutional/MostLikely.lean`), weights `p_P` per time step multiplied along the path; lowest-weight variant `QConvCode.viterbiDecode`, `viterbiDecode_spec` (`Stabilizer/Convolutional/Decoding.lean`) |
| Prop 9.3 (L7744), bounded distance of convolutional codes | **done** | `Convolutional.General.Encoder.distance_code_lt_of_pos` (`Stabilizer/Convolutional/DistanceAll.lean`) proves the exact printed bound `d(Q_j) < r ⌈(3t + r)/s⌉` for every `j ≥ 2`, combining `Encoder.distance_code_le` (`j ≥ ⌊2(t − r)/s⌋ + 2`, `Stabilizer/Convolutional/General.lean`) and `Encoder.distance_code_le_tail` (`d(Q_{j+2}) ≤ (j + 1) r + (t − r)`). Book erratum: `Q_1` is an arbitrary block code (`Convolutional.General.exists_encoder_code_zero_eq`) and the bound fails at `j = 1` (`Convolutional.General.exists_encoder_distance_code_zero`) |
| Def 9.4 (L7797), catastrophic decoder | **done** | `Decoder.IsCatastrophic`, `QConvCode.IsCatastrophic`; `not_isCatastrophic` shows that no code is catastrophic in the literal sense |
| Def 9.5 (L7856), coherent information | **done** | `coherentInfo` (`Quantum/Code/CoherentInfo.lean`) |
| Def 9.6 (L7871), coherent information of a channel | **done** | `channelCoherentInfo` |
| Thm 9.4 (L7903), quantum data processing | **done** | `channelCoherentInfo_le_coherentInfo`, `channelCoherentInfo_comp_le` |
| Thm 9.5 (L7939), recovery iff `I_c = S(ρ_L)` | **done** | `KrausFamily.exists_recovery_iff_coherentInfo`; reference at least as large as `L`, as in the book |

### Chapter 10. The basic framework of fault tolerance

| Item | Status | Library / reason |
|---|---|---|
| Def 10.1 (L8054), locations of a circuit | **done** | `LocKind`, `CircuitLayout` (`FT/Noise/Location`) |
| Def 10.2 (L8096), independent error model, fault paths | **done** | `NoisyCircuit`, `faultWeight`, `map_mixture_eq_sum_faultWeight` (`FT/Noise/Location`, `FT/Noise/Models/LocalStochastic.lean`) |
| Def 10.3 (L8139), basic model | **done** | `basicFaultWeight` (`FT/Noise/Models/BasicModel.lean`) |
| L8165–8193, error propagation through gates | **excluded** | Exposition; the propagation rules are the Pauli-automorphism lemmas of `Clifford/` |
| L8194–8266, example transversal gate; starting and ending encoded | **excluded** | Exposition of the rows of Chapter 11 and §10.2 |
| Def 10.4 (L8280), gadget for a location | **done** | `LocGadget` |
| Def 10.5 (L8318), fault-tolerant protocol | **done** | `QCode.FTProtocol` (`FT/Gadget/StabilizerCode/Protocol.lean`), `PauliFrame.FTProtocol` |
| Def 10.6 (L8346), fault-tolerant simulation `FT(C)` | **done** | `CircuitLayout` with the gadget layouts of `FT/NearestNeighbor/Routed/Placed.lean` |
| Def 10.7 (L8390), `r`-filter | **done** | `QCode.filterSpace`, `filterProj` (`FT/Gadget/StabilizerCode/Gadgets.lean`) |
| Def 10.8 (L8413), ideal decoder | **done** | `QCode.IdealDecoder`, existence theorem at L618 of the same file |
| Def 10.9 (L8428), noisy gate gadget with `s` faults | **done** | `LocGadget.IsFaultFamily`, `LocGadget.eval` |
| Def 10.10 (L8453), gate error propagation property (GPP) | **done** | `IdealDecoder.IsFTGate` (first field), `Gadget.MapsErrorSpace` (`FT/Gadget/Hilbert/Lift.lean`) |
| Def 10.11 (L8488), gate correctness property (GCP) | **done** | `IdealDecoder.IsFTGate` (second field), `DecodeCorrectWith` |
| Def 10.12 (L8525), noisy preparation gadget with `s` faults | **done** | `LocGadget` with state-valued output |
| Def 10.13 (L8542), preparation error propagation property (PPP) | **done** | `IdealDecoder.IsFTPrep`, `PrepGadget.IsPPP` |
| Def 10.14 (L8548), preparation correctness property (PCP) | **done** | `IdealDecoder.IsFTPrep`, `PrepGadget.IsPCP` |
| Def 10.15 (L8559), measurement correctness property (MCP) | **done** | `IdealDecoder.IsFTMeas`, `Gadget.IsMCPH` |
| Def 10.16 (L8576), FTEC gadget | **done** | `IdealDecoder.IsFTEC`, `ECGadget.IsFTEC` |
| Def 10.17 (L8586), EC recovery property (ECRP) | **done** | `IsFTEC` (first field); Hilbert form in `FT/Gadget/Hilbert/Lift.lean` L246 |
| Def 10.18 (L8601), EC correctness property (ECCP) | **done** | `IsFTEC` (second field) |
| Thm 10.1 (L8631), linearity in the fault | **done** | `LocGadget.eval_update_linearComb` (`FT/Gadget/Hilbert/Lift.lean`), `Satisfies.of_span` |
| Cor 10.2 (L8639), Pauli faults suffice | **done** | `LocGadget.isFTGate_of_forall_pauli` and analogues for the other gadget types (`FT/Gadget/StabilizerCode/Gadgets.lean`) |
| Thm 10.3 (L8653), persistent environment | **done** | `PersistentEnv.SeqGadget.envBlock_mem_of_forall_pauli` (`FT/Gadget/PersistentEnvironment.lean`). Correction: eqs. (10.28) and (10.31) are false as printed; counterexample and corrected argument in the file |
| Thm 10.4 (L8775), threshold theorem for the basic model | **done** | Unconditional in Hilbert space by concatenation for every stabilizer code with `k ≥ 1` (via `StabCode.exists_subcode_one`) and `d ≥ 2t + 1` (`t ≥ 1`), universal adaptive circuits of arbitrary instruments/channels/measurements with classical feed-forward, noisy initial preparations, wait locations on every idle physical qubit (`InTimeSteps`), adversarial block-local or shared-environment CP faults for strict `p < p_T`, and `O(T polylog(T/ε))` location overhead (`polyBound`): `HilbertMB.StabKit.threshold_stabCode_instrument`, `HilbertMB.StabKit.threshold_kit_instrument`, `HilbertMB.StabKit.threshold_regs_stabCode_instrument`, `HilbertMB.StabKit.threshold_tower_regs_instrument` (`FT/Generic/Stabilizer/Adaptive.lean`), discharging both `docs/paper-gaps/gottesman_hilbert_tower_scope.tex` and `docs/paper-gaps/gottesman_threshold_universal.tex`. Earlier restricted routes also remain in the library: constant-overhead Clifford+T circuits under Pauli local stochastic noise (`SingleShotCSSFamily.exists_threshold_of_cliffordTCircuit`, `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit`, `FT/ConstantOverhead/HGP/CliffordT/ThresholdUniversal.lean`), Steane Clifford tower (`steane_toleratesRate`, `FT/Tower/Codes/Steane/Threshold.lean`, `p < 1/183921`), and the earlier `QSpec` Hilbert memory tower (`HilbertMB.MemTower.toleratesRate_towerSpec_ec`†, `HilbertMB.MemTower.exists_level_towerSpec_overhead`, `FT/ExRec/Hilbert/Memory/Threshold.lean`, `FT/ExRec/Hilbert/Memory/Overhead.lean`; `\|0⟩`/`\|+⟩` prep & Pauli feed-forward) |
| §10.4 (L8834–9003), ways of computing the threshold and overhead | **excluded** | Methods and heuristics; the threshold value and overhead are rows of §14.7 |

### Chapter 11. Transversal gates

| Item | Status | Library / reason |
|---|---|---|
| Def 11.1 (L9010), transversal operation | **done** | `transversalOp` (`FT/Gadget/StabilizerCode/MultiBlock.lean`) |
| Prop 11.1 (L9035), transversal gate gadgets satisfy GPP and GCP | **done** | `transversal_isFTBlockGate`, every code |
| Prop 11.2 (L9110), products of transversal gate gadgets | **done** | `transversalOp_mul`, `IdealDecoder.IsFTGate.comp` |
| L9139–9154, transversal Paulis | **done** | `StabCode.mapAut_inner_eq_iff`, `LogicalFrame.autLogical_inner` (`FT/Transversal/LogicalClifford.lean`); the same coset gives the same logical Pauli `logicalHom_eq_one_iff` (`Stabilizer/Logical.lean`), `2^{n−k}` representatives `StabCode.card_eq`; the IYYIX example `FiveQubit513.frameIYYIX_toSymp_add_logicalX_mem_hat` (`FT/Gadget/PauliFrameTracking.lean`) |
| Thm 11.3 (L9172), a Clifford circuit preserves the code iff it normalizes `S` | **done** | `map_codeSpace_eq_iff` (`FT/Transversal/LogicalClifford.lean`) |
| Cor 11.4 (L9181), checking on generators | **done** | `Clifford.map_codeSpace_eq_iff_of_isGeneratedBy`, `StabCode.mapAut_eq_iff_of_isGeneratedBy` (`FT/Transversal/LogicalCliffordGenerators.lean`), for any generating family |
| L9227–9263, determining the encoded gate of a Clifford gadget | **done** | `LogicalFrame.autLogical`, `toHom_autLogical_inv_mul_mem`, `exists_clifford_mul_encoderMatrix` (`FT/Transversal/LogicalClifford.lean`); eqs. (11.10)–(11.17) `Code422.autLogical_transversalH`, a logical Clifford that is not transversal `Code422.not_exists_sitewise_autLogical_hadamard` (`Codes/Quantum/Transversal/Cliffords.lean`) |
| L9264–9313, transversal gates of the 7-qubit code are Clifford | **done** | `piKron_mem_clifford_of_map_codeSpace`, `mapAut_code_eq` (`Codes/Quantum/Transversal/SteaneClifford.lean`) |
| Thm 11.5 (L9331), transversal CNOT iff CSS; it acts as logical CNOTs | **done** | `mapAut_transversalCNOT_blockPower_iff`, `map_codeSpace_transversalCNOT_iff` (`FT/Gadget/PermutationCat/Gadgets.lean`), logical action in `FT/Transversal/CSSGates.lean` |
| Thm 11.6 (L9359), transversal measurement of a CSS code is fault tolerant | **done** | `CSSCode.transversalZ_isFTMeas` (`FT/Gadget/StabilizerCode/Protocol.lean`), `transversalZ_hilbert_isMCPH` (`FT/Gadget/Hilbert/Gadgets.lean`) |
| L9463–9535, codes with transversal `π/8` gates | **done** | Eq. (11.38) for any CSS code with `C₂⊥ = C_X` of weights `≡ 0 mod 8` and `wt(u·v) ≡ 0 mod 4`: `CSSCode.transversalT_mulVec_cosetState_of_four_dvd` (the weight computation before it: `CSSCode.hammingNorm_add_mod_eight_iff`); valid gadget for every such pair (`∀ u ∈ C₁`): `CSSCode.map_codeSpace_transversalT_of_four_dvd`; logical diagonal gate on one encoded qubit `R_{π/8}^{⊗n} E = e^{i(wt u − n)π/8} E R_{wt u·π/8}`: `CSSCode.transversalT_mul_encoderOne` (encoder `CSSCode.encoderOne`, isometry and range lemmas); all-ones representative: `CSSCode.map_codeSpace_transversalT_of_dual_le_sup_one`, `CSSCode.transversalT_mul_encoderOne_one`, and logical `R_{−π/8}` for `n ≡ 15 mod 16` `CSSCode.transversalT_mul_encoderOne_one_of_mod_sixteen_eq_fifteen` (`FT/Transversal/PiEighth.lean`). 15-qubit code: `QRM15.transversalT_mul_encoder` (`Codes/Quantum/Distillation/Hilbert.lean`), `QRM15.map_codeSpace_transversalT`; 3D colour codes: `ColorComplex3D.transversalT_mul_encoderOne_one`, `ColorComplex3D.map_codeSpace_transversalT_of_odd` |
| L9536–9591, transversal gates plus permutations | **done** | `StabCode.LogicalFrame.permLogical`, `Code422.permLogical_swap`, eqs. (11.39)–(11.40) `SwapCircuit.card_propagate_noFault`, `SwapCircuit.card_propagate_le` (`FT/Gadget/PermutationCat/Gadgets.lean`); transversal–permutation–transversal `PauliAut.transversalCNOT_perm_X_mul_X`, `weight_blockSlice_transversalCNOT_perm`. Figure 11.2 as printed (SWAPs on the wires (ancilla, 1), (1, 2), (ancilla, 2)) exchanges the data and one faulty gate damages at most one data qubit: `SwapCircuit.netPerm_figure11_2`, `figure11_2_faultTolerant`, `card_data_figure11_2_le` (`FT/NearestNeighbor/SafeSwap/Figure.lean`), and for Pauli errors on any wires `SafeSwap.safeSwap_single_fault` (`FT/Noise/Architecture.lean`). |
| Thm 11.7 (L9598), Eastin–Knill | **done** | `EastinKnill.finite_logicalQuotient`, `not_dense_logicalAction` (`FT/Transversal/Limits/EastinKnill.lean`); `K ≥ 2` (degenerate otherwise); finiteness modulo phases is stronger than discreteness |

### Chapter 12. Fault-tolerant error correction and measurement

| Item | Status | Library / reason |
|---|---|---|
| L9695–9772, non-fault-tolerant measurement of Paulis | **done** | `AncillaMeas.pauliMeasCircuit_mulVec`, `ancBranch_pauliMeasCircuit`, `pauliMeasCircuit_mulVec_of_mem`; Figure 12.1b `faultyPauliMeasCircuit_mulVec`, `faultyPauliMeasCircuit_ofX_six` (`Stabilizer/Hilbert/AncillaMeasurement.lean`) |
| L9841–9920, construction and verification of cat states | **done** | `PauliFrame.catDetect_decodes`, `verifiedCat` (`FT/Gadget/Cat/CatPreparation.lean`) |
| Thm 12.1 (L9971), repeated cat-state measurement satisfies the MCP | **done** | `catRepeatedMeas_isMCP`; `catRepeatedMeas_hilbert_isMCPH` (`FT/Gadget/Hilbert/CatMeasurement.lean`), arbitrary faults |
| Lemma 12.2 (L10007), single cat-state measurement | **done** | `catMeasCircuit_hilbert` |
| Thm 12.3 (L10322), Shor EC satisfies ECRP and ECCP | **done** | `shorEC_isFTEC` (`FT/Gadget/FTErrorCorrection.lean`, `(t+1)²` rounds), `shorCircuit_hilbert_isFTECH` (`FT/Gadget/Hilbert/ShorEC.lean`) |
| Claim 12.4 (L10334), one round of syndrome extraction | **done** | `roundTraj_spec`, `stepGadget_realizes` |
| Thm 12.5 (L10674), Steane EC and measurement | **done** | `steaneEC_isFTEC`, `steaneMeas_isNDMCP`, `steaneCircuit_hilbert_isFTECH` (`FT/Gadget/Hilbert/ECCircuits.lean`), `exists_steaneMeasCircuit_hilbert`; the ancilla preparation is a hypothesis satisfying PPP and PCP, as in the book |
| L10582–10672, whether Steane EC must be repeated | **excluded** | Discussion |
| Thm 12.6 (L10956), Knill EC and measurement | **done** | `knillEC_isFTEC`, `knillMeas_isMCP`, `knillCircuit_hilbert_isFTECH` (`FT/Gadget/Hilbert/KnillCircuit.lean`), `knillMeasCircuit_hilbert_isMCPH` |
| L11047–11116, comparison of Shor, Steane and Knill EC | **excluded** | Resource comparison, no claim proved in the text |
| L11117–11190, the Pauli frame | **done** | In Hilbert space, for adaptive stabilizer circuits: `StabCircuit.branchOp_track_mul`, `prob_track`, `reinterp_injective`, `track_eq_correction`; the example `FiveQubit513.flip_frameIYYIX_logicalZ`, `measProj_logicalZ_mul_frameIYYIX` (`FT/Gadget/PauliFrameTracking.lean`) |

### Chapter 13. Fault-tolerant gates and universality

| Item | Status | Library / reason |
|---|---|---|
| Thm 13.1 (L11216), preparation by Shor EC satisfies PPP and PCP | **done** | `shorPrep_isPPP`, `shorPrep_isPCP` (`FT/Gadget/FTPreparation.lean`); `exists_shorCircuit_hilbert_isPrep` (`FT/Gadget/Hilbert/ShorEC.lean`) |
| L11291–11394, preparation of CSS codewords and of the ancillas of Steane and Knill EC | **done** | Full Hilbert-space circuits under arbitrary CP faults for every CSS code and every `t` (`FT/Gadget/Hilbert/VerifiedPrep.lean`): Figure 13.1 comparisons `PauliFrame.AncCircuit.phaseStep_realizes`, `PauliFrame.AncCircuit.bitGadget_realizes`; Figure 13.2 two-level verification `PauliFrame.AncCircuit.twoLevelCircuit_hilbert_isPrep`, `PauliFrame.AncCircuit.twoLevelCircuit_zero_ideal_hilbert_isPrep`; Figure 13.3 verification `PauliFrame.AncCircuit.fig133Circuit_hilbert_isPrep`, `PauliFrame.AncCircuit.fig133Circuit_zero_hilbert_isPrep`, `PauliFrame.AncCircuit.steane_fig133Circuit_hilbert_isPrep`; §13.1.3 CSS Bell pair and Knill EC with it `PauliFrame.AncCircuit.bellCircuit_realizes`, `PauliFrame.AncCircuit.knillCircuit_cssBell_hilbert_isFTECH`, `PauliFrame.AncCircuit.knillCircuit_cssBell_ideal_hilbert_isFTECH`. Also in the Pauli-frame model (`FT/Gadget/VerifiedCSSPrep.lean`, `FT/Knill/Postselection.lean`) and for the compiled Steane `\|0̄⟩` tower (`FT/ExRec/Hilbert/Steane/VerifiedPrep.lean`, `FT/ExRec/Hilbert/Memory/Compile.lean`, `FT/ExRec/Hilbert/Steane/FTEC.lean`) |
| Protocol 13.1 (L11430), gate teleportation | **done** | `gate_teleportation`, `hierarchy_gate_teleportation` (`FT/Gadget/Teleportation/HierarchyTeleportation.lean`) |
| Def 13.1 (L11473), Clifford hierarchy | **done** | `Clifford.hierarchy` (`Clifford/HierarchyLevels.lean`), `teleportCorr_mem_hierarchy` |
| Thm 13.2 (L11551), fault-tolerant Clifford gadget for every stabilizer code | **done** | Full Hilbert-space fault-tolerant Clifford gadgets for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`): `HilbertMB.StabKit.stabTable_isFT` (`FT/Generic/Stabilizer/KitStab.lean`), `HilbertMB.StabKit.stabRegTable_isFT` (`FT/Generic/Stabilizer/Reg.lean`), `HilbertMB.StabKit.laneTable_isFT` (`FT/Generic/Stabilizer/Lane.lean`), and the teleported gadgets of `FT/Gadget/PreparedAncillaProtocol.lean`, alongside the Pauli-frame form `cliffordGadget_isFTGate` (`FT/Gadget/FTProtocol.lean`) |
| Thm 13.3 (L11587), a fault-tolerant protocol for every stabilizer code | **done** | Full Hilbert-space universal fault-tolerant protocol for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`): `HilbertMB.StabKit.stabTable_isFTF`, `HilbertMB.StabKit.stabTable_fragLocal`, `HilbertMB.StabKit.stabTable_inTimeSteps` (`FT/Generic/Stabilizer/KitStab.lean`), `HilbertMB.StabKit.stabRegTable_isFTF` (`FT/Generic/Stabilizer/Reg.lean`), `HilbertMB.StabKit.laneTable_isFTF` (`FT/Generic/Stabilizer/Lane.lean`), and `QCode.isUniversal_cliffordBlocks` (`FT/Gadget/TeleportedClifford/AnyUUniversal.lean`), alongside `PauliFrame.exists_ftProtocol` (`FT/Gadget/FTProtocol.lean`) |
| L11603–11643, compressed and one-bit teleportation | **done** | Figure 13.6a `oneBit_teleportation_plus`, 13.6b `oneBit_teleportation_zero`, Figure 13.7 for every diagonal gate `compressed_teleportation` (`FT/Gadget/Teleportation/HierarchyTeleportation.lean`) |
| Prop 13.4 (L11656), `U\|ψ⟩` is the unique joint eigenstate of `U M U†` | **done** | `conjFixedSpace_eq_map`, `exists_eq_smul_of_mem_conjFixedSpace`, `Clifford.conj_mem_hierarchy_of_mem_clifford` (`FT/Gadget/Teleportation/HierarchyTeleportation.lean`) |
| Lemma 13.5 (L11703), Clifford-eigenstate preparation by measurement | **done** | Full Hilbert-space proof in `FT/Gadget/CliffordMeasurement/Statement.lean` and `FT/Gadget/TeleportedClifford/ShorLemma.lean`: `Magic133Det.lemma135_postselected_of_stabCode` (post-selected clause for every stabilizer code and commuting Clifford operators of any finite order, no gadget hypothesis), `StabProtocol.Multi.Magic133.Det.StateBranch.isFTPrep` (deterministic clause for every stabilizer code and third-level Clifford-hierarchy gate `V`, no gadget hypothesis), and `CtrlGadget.lemma135_postselected_of_isFTCtrl`, `CtrlGadget.lemma135_deterministic_of_isFTCtrl` (arbitrary code with `CtrlGadget.IsFTCtrl`, discharged for transversal gates by `Staircase.isFTCtrl`). Corrections recorded in the modules: finiteness of the Clifford group (`FT/Gadget/CliffordMeasurement/CatMeasurement.lean`) and cat-controlled non-transversal gadgets (`FT/Gadget/CliffordMeasurement/Statement.lean`) |
| Protocol 13.2 (L11883), 15-to-1 distillation by transversal `R_{π/8}` | **done** | `protocol132Kraus`, `protocol132_output`, `trace_protocol132_output`, `protocol132_output_error` (`Codes/Quantum/Distillation/Hilbert.lean`) |
| Protocol 13.3 (L11895), distillation by syndrome measurement | **done** | `protocol133Kraus`, `protocol133_output` (`Codes/Quantum/Distillation/Hilbert.lean`); eq. (13.25) holds up to the normalization `2^{−5}` (recorded in the module) |
| Protocol 13.4 (L11952), encoded distillation | **done** | Full Hilbert-space proof for every stabilizer code with one logical qubit and every `t`: `Distill134.Stab.Branch.isFTPrep`, `Distill134.Stab.exists_branch` (`FT/Magic/Distillation/StabilizerCodes.lean`), CSS specialization (`FT/Magic/Distillation/CSSCodes.lean`), and step-8 iterated distillation trees `Distill134.Tree.isFTPrep`, `Distill134.Tree.isFTPrep_of_badLeaves_lt`, `Distill134.two_rounds_isFTPrep` (`FT/Magic/Distillation/IteratedRounds.lean`), alongside the Pauli-frame form `protocol134` (`FT/Magic/Distillation/EncodedDistillation.lean`) |
| Thm 13.6 (L12015), twirling to the diagonal | **done** | `IsSpectralFamily.twirlList_eq_pinch` (`Codes/Quantum/Distillation/MagicTwirl.lean`), for any commuting unitaries of finite order, not only Clifford ones |
| Protocol 13.5 (L12113), 5-to-1 distillation of the face state | **done** | `protocol135Output`, `protocol135Output_eq`, `err5_eq_binomial` (`Codes/Quantum/Distillation.lean`) |
| L12095–12237, other distillation procedures | **done** | §13.5.3 around Protocol 13.5: `R` and its eigenvalues (13.31)–(13.32) `MagicTwirl.rGate_eq_book`, `rGate_eq_spectral`, `rGate_conj_sigmaX`, `rGate_conj_sigmaZ`, `rGate_conj_sigmaY`; (13.33) `faceState`, `projRPlus`; (13.34)–(13.37) `FaceDistillation.trace_piKron_faceState_mul_toMatrix`, `projector_cyclic`, `hsign_stabElt`, `trace_piKron_faceState_mul_projector`, `trace_perfect_mul_projector`; (13.41) in density-matrix form `decode_faceState` (`Codes/Quantum/Distillation/MagicTwirl.lean`, `Distillation.lean`); (13.42) and the remark after it, for every set `K` of wrong inputs, `trace_signedFace_mul_projector`, `trace_signedFace_mul_projector_eq_zero_iff` (zero iff `\|K\| ∈ {1, 4}`, `Codes/Quantum/Distillation/FaceErrors.lean`); the `O(p²)` output `tendsto_err5_div_sq`; (13.38)–(13.40) on the Hilbert space (`Codes/Quantum/Distillation/FaceErrors.lean`): `transversalR_mul_toMatrix` and `rConj_stabElt` (transversal `R` permutes the sixteen stabilizers, signs included), `piKron_rGate_mul_projector` (`R^{⊗5} Π₅ = Π₅ R^{⊗5}`), `piKron_rGate_mul_projector_mul_projRPlus`, `piKron_rGate_mul_projector_mul_projRMinus` (`R^{⊗5} Π₅ |R±⟩^{⊗5} = e^{∓iπ/3} Π₅ |R±⟩^{⊗5}`, written for `Π₅ (|R±⟩⟨R±|)^{⊗5}`), `projector_mul_piKron_faceState_ne_zero` (both are non-zero), and the logical action with `φ = 0`, `piKron_rGate_mul_encoderMatrix`, `decode_piKron_rGate` (decoding `R^{⊗5}` gives `R`, phase included); the book's statements hold as printed |

### Chapter 14. The threshold theorem

| Item | Status | Library / reason |
|---|---|---|
| Def 14.1 (L12262), adversarial local stochastic noise | **done** | `AdvNoise` (`FT/Threshold/Noise/NoisyCircuit.lean`), `IsLocalStochastic` |
| L12299–12345, what the adversarial model includes | **excluded** | Discussion |
| Def 14.2 (L12352), extended rectangle | **done** | `GateGadget.exRec`, `StripExRec` (`FT/ExRec/Generic.lean`, `FT/ExRec/BadRectangles.lean`) |
| Def 14.3 (L12406), truncated exRec | **done** | `truncExRec` |
| Def 14.4 (L12419), good and bad exRecs | **done** | `StripExRec.bad`, `countBad` |
| Def 14.5 (L12460), correct rectangle | **done** | `ExRecCorrect` and the preparation and measurement forms (`FT/ExRec/Generic.lean`); Hilbert `RectCorrect` |
| Def 14.6 (L12503), correct truncated rectangle | **done** | `TruncCorrect` |
| Thm 14.1 (L12558), good exRecs are correct | **done** | Full Hilbert-space Theorem 14.1 for any block code, any `t ≥ 1`, and arbitrary adaptive multi-block instruments: `HilbertStrip.CMCircuit.DecWitness.correctAt_of_blockCode` (`FT/Generic/Compiled/DecGadget.lean`), `HilbertMB.SegLevel.correctAt_of`, `HilbertMB.SegLevel.correctAt`, `HilbertMB.SegLevel.decSim_correctBy` (`FT/Generic/Compiled/CompileRect.lean`); earlier one-block (`exRec_rectCorrect_of_good`, `FT/ExRec/Hilbert/Correct.lean`), prep/meas (`FT/ExRec/Hilbert/PrepMeasExRec.lean`), Steane `QSpec` (`HilbertMB.MemTower.QSpec.rectsOK`, `FT/ExRec/Hilbert/Memory/Threshold.lean`), and Pauli-frame forms also remain |
| Def 14.7 (L12612), benign and malignant sets | **done** | `Malignant`, `Benign` (`FT/ExRec/Generic.lean`) |
| Thm 14.2 (L12656), simulation with only good exRecs | **done** | Full Hilbert-space all-good simulation for arbitrary multi-block adaptive circuits and any block code: `HilbertStrip.CMCircuit.DecWitness.exists_view` (`FT/Generic/Compiled/DecSim.lean`, with `Bd = ∅`, supplied by `HilbertMB.SegLevel.decSim_correctBy` in `FT/Generic/Compiled/CompileRect.lean`), alongside earlier Pauli-frame and unitary-`\*-decoder` forms (`FT/ExRec/Simulation.lean`, `FT/ExRec/Hilbert/PerBlockCode.lean`) |
| Def 14.8 (L12824), correct for \*-decoding | **done** | `starCorrect` (`FT/Threshold/Reduction/StarCorrect.lean`), `starDec` |
| Prop 14.3 (L12878), correct implies correct for \*-decoding | **done** | `Gadget.exists_starIsometry_of_correct`, `Gadget.correct_of_starIsometry` (gate rectangles), `Gadget.prep_exists_starIsometry_of_correct` (eqs. (14.3), (14.22)), `Gadget.sum_norm_decodeKraus_eq` (measurements, eq. (14.20)) (`FT/ExRec/StarCorrectOfCorrect.lean`); multi-block rectangles through `HilbertExRec.exists_starIsometry_of_partialTraceRight_eq` (`FT/ExRec/StarPurification.lean`); Pauli-frame model `starDec_fst` |
| Cor 14.4 (L12905), good implies correct for \*-decoding | **done** | `exRec_exists_starIsometry_of_good` (`FT/ExRec/StarPurification.lean`), Hilbert space, one-block gate exRecs, with the book's hypotheses |
| L12930–12993, probability that an exRec is bad | **done** | Eqs. (14.28), (14.30) for any family of sets `IsLocalStochastic.sum_le_sum_of_exists_subset`, eq. (14.29) `IsLocalStochastic.sum_card_inter_le` (`FT/Noise/Models/LocalStochastic.lean`), eq. (14.31) the uniform-rate case; multi-exRec `DagExRec.Wiring.sum_superset_bad_le`, `sum_superset_bad_le_choose`; eq. (14.32) `IsLocalStochastic.sum_mal_le_truncated` (`FT/Threshold/ThresholdValue.lean`), with post-selection `PostSelect.Layout.sum_bad_le_choose`, `sum_malignant_le` (`FT/Gadget/MalignantCounts.lean`) |
| L13059–13303, counts for the 7-qubit code | **done** | `pair_counts`, `piEightExRec_total` (`FT/Gadget/MalignantCounts.lean`); correction: 280 locations, not the printed 282, for the checked magic state |
| Proc 14.1 (L13325), level reduction | **done** | Full Hilbert-space level reduction for arbitrary multi-block adaptive circuits, any block code, and any `t ≥ 1`: `HilbertMB.DecSim.malLevelReduction`, `HilbertMB.DecSim.exists_disjoint_witness_minMal` (`FT/Generic/Compiled/DecSim.lean`), `HilbertMB.SegProtocol.toleratesRate` (`FT/Generic/Compiled/CompileProtocol.lean`), alongside earlier Pauli-frame (`FT/Tower/Gadgets/Reduction.lean`) and Steane `QSpec` (`FT/ExRec/Hilbert/Memory/Threshold.lean`) forms |
| Lemma 14.5 (L13369), level-reduced circuit simulates the noisy one | **done** | Full Hilbert-space level-reduced simulation for arbitrary multi-block adaptive circuits and any block code: `HilbertStrip.CMCircuit.DecWitness.exists_view`, `HilbertMB.DecSim.malLevelReduction` (`FT/Generic/Compiled/DecSim.lean`), wired into protocols in `FT/Generic/Compiled/CompileProtocol.lean` |
| Thm 14.6 (L13419), level reduction | **done** | Full Hilbert-space eq. (14.42) with minimal malignant sets for any block code and `t ≥ 1`: `HilbertMB.DecSim.malLevelReduction`, `HilbertMB.DecSim.malLevelReduction_enumerator` (`FT/Generic/Compiled/DecSim.lean`), `HilbertMB.Kit.exists_advNoise_zero_towerF` (`FT/Generic/Kit/UnivTower.lean`), alongside earlier Pauli-frame and Steane `QSpec` forms |
| L13506–13523, why adversarial errors | **excluded** | Discussion |
| Def 14.9 (L13604), concatenated simulation | **done** | `tower`, `towerQ` |
| Thm 14.7 (L13723), threshold for concatenated protocols | **done** | Unconditional Hilbert-space Theorem 14.7 (eq. (14.61)) for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) and arbitrary adaptive circuits of instruments: `HilbertMB.toleratesRate_decTower_minMal`, `HilbertMB.statDist_le_decTower_minMal` (`FT/Generic/Compiled/DecTower.lean`), `HilbertMB.Kit.toleratesRate` (`FT/Generic/Kit/Protocol.lean`), `HilbertMB.StabKit.toleratesRate_stabCode` (`FT/Generic/Stabilizer/KitStab.lean`), `HilbertMB.StabKit.threshold_stabCode_instrument`, `HilbertMB.StabKit.threshold_regs_stabCode_instrument`, `HilbertMB.StabKit.threshold_tower_regs_instrument` (`FT/Generic/Stabilizer/Adaptive.lean`), `HilbertMB.StabKit.threshold_hamiltonian_instrument` (`FT/Generic/Stabilizer/AdaptInstr.lean`), alongside the conditional `MalignantEnumerator.toleratesRate_of_lt_fixedThreshold` (`FT/Threshold/EnumeratorFixedPoint.lean`). Book remark corrected (the fixed point lies in `(0, 1]`) |
| L13744–13788, significance of the threshold theorem | **excluded** | Discussion |
| Def 14.10 (L13797), threshold of a family of protocols | **done** | `ProtocolFamily.threshold`, `codeThreshold` (`FT/Threshold/ThresholdValue.lean`) |
| L13789–13871, numerical value of the threshold | **restricted** | Eqs. (14.62)–(14.63): `Steane7Threshold.cnotBound_le`, `cnotBound_lt_self`, `lt_of_cnotBound_eq`, `threshold_gt` (`p_T > 3.6 × 10⁻⁶`); Table 14.1 `table_14_1_maxLength`, `table_14_1_overhead`, `statDist_le_of_le_maxLength`, with the rectangle size corrected to `490` (`rectangle_totals`, `table_14_1_overhead_corrected`) (`FT/Threshold/ThresholdValue.lean`). Post-selected `C4` scheme: `PostSelC4.Compile.threshold` (`FT/Threshold/PostSelC4/Accuracy.lean`) for `5001 ε ≤ 1` under locally correlated noise, acceptance at least `(1 − ε)^L` and conditional distance at most `3\|C\|(2169ε/(1−ε))^(2^(k+1))/1859`; the printed derivation fails at level 2 and the quoted value `1.04 × 10⁻³` is open (`docs/paper-gaps/postselection_c4_counts.tex`). Not derived: the value `p_T = 2.7 × 10⁻⁵` from malignant-pair counting, which Table 14.1 takes as input; the numerical and simulation values quoted from other work are not claims |
| L13872–13900, polylogarithmic overhead | **restricted** | Unconditional `O(T polylog(T/ε))` location overhead (`polyBound`) with wait locations on every idle physical qubit (`InTimeSteps`) is proved for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) and arbitrary adaptive circuits of instruments under both adversarial CP noise (`HilbertMB.StabKit.threshold_stabCode_instrument`, `FT/Generic/Stabilizer/Adaptive.lean`) and Hamiltonian non-Markovian noise (`HilbertMB.StabKit.threshold_hamiltonian_instrument`, `FT/Generic/Stabilizer/AdaptInstr.lean`), discharging `docs/paper-gaps/gottesman_hilbert_tower_scope.tex`; earlier restricted forms also exist for the classical repetition tower (`FT/Tower/BitCircuit/Threshold.lean`), Clifford towers (`CircuitLayout.exists_level_statDist_le_and_overheads_le`), and `QSpec` (`HilbertMB.MemTower.exists_level_towerSpec_overhead`). Remaining restriction: the book's specific 7-qubit figures (`B = 492` for the `π/8` rectangle, `p_T = 2.7·10⁻⁵`, Table 14.1) are not derived from malignant-pair counting |
| L13901–14026, threshold surfaces and pseudothresholds | **done** | `ToleratesProfile`, `thresholdRegion`, `InsideThresholdSurface`, `toleratesProfile_of_insideThresholdSurface`, `not_insideThresholdSurface_of_le`; eq. (14.64) `Steane7Surface.cnot_exRec_bad_le`, `gate_exRec_bad_le`, `insideThresholdSurface_of_le`; eqs. (14.65)–(14.68) `Steane7Surface.not_inside_pseudothreshold`, with the level-2 values of (14.67)–(14.68) corrected (`level_two_bounds`, `level_two_numerators`) (`FT/Threshold/ThresholdSurface.lean`) |

### Chapter 15. Other assumptions

| Item | Status | Library / reason |
|---|---|---|
| L14028–14118, different universal gate sets | **excluded** | Survey |
| Thm 15.1 (L14121), Solovay–Kitaev | **restricted** | Existence and length, every `D`, with the book's hypotheses (inverse-closed, dense; finiteness not needed): `solovayKitaev_specialUnitary` (`FT/Synthesis/SolovayKitaev/SpecialUnitary.lean`), length `≤ K log^κ(1/ε)`, `κ = log(4D−3)/log(3/2)`, for `0 < ε ≤ 1/2`, the balanced commutators supplied by `hasCommProducts_specialUnitary`; `D = 2`: `solovayKitaev_su2`, `solovayKitaev_cliffordT` (`FT/Synthesis/SolovayKitaev/Theorem.lean`). Restriction, running-time clause only: `solovayKitaev_specialUnitary_runningTime` (`FT/Synthesis/SolovayKitaev/RunningTime.lean`, `D ≥ 2`) bounds the charged operations of the instrumented recursion `skRun` by `K log^{κ'}(1/ε)`, `κ' = log(2D−1)/log(3/2)`, in a cost model with exact matrix arithmetic at unit cost and two oracles of constant cost whose existence is asserted (lookup in the initial net, decomposition into balanced commutators); no machine model |
| Thm 15.2 (L14140), `O(log 1/δ)` Clifford+`T` synthesis in `polylog(1/δ)` time | **restricted** | Clause (i) is proved without hypothesis: `CliffordTExact.cliffordTLogApprox` (`FT/Synthesis/Statement.lean`), from `CliffordTExact.exists_normEquationHyp` (`FT/Synthesis/Kloosterman/CircleMethod.lean`), the solvability of the norm equation by the circle method with Kloosterman sums over `ℤ[√2]` (no Weil bound); route in `docs/paper-gaps/thm15_2_clause_i.tex`. Consequences without hypothesis: `CliffordTExact.exists_register_approx_log` (`FT/Synthesis/MultiQubit.lean`), `CompilingEmbedded.exists_single_compile_log`, `CompilingEmbedded.exists_cliffordT_register_approx_log`, `CDist.compiled_distilled_log`. Also proved: exact synthesis of exact points, length `≤ 216k + 353` (`exists_su2Word_of_hasDenom`), the equivalence of logarithmic exact nets with the norm-equation statement (`exists_normEquationHyp_iff`), and the lower bound `IsNet.log_inv_le` (`FT/Synthesis/SolovayKitaev/LowerBound.lean`). Restricted for clause (ii) only: the classical `polylog(1/δ)` running time is open (known algorithms need a density hypothesis even with a factoring oracle); `cliffordT_synthesis_runningTime` (`FT/Synthesis/RunningTime.lean`) is an operation count in an oracle model under a search hypothesis, with a book erratum marker |
| Prop 15.3 (L14180), nearest-neighbour circuits | **done** | `NearestNeighbor.length_compile_le`, `locations_compile_le` (`FT/Noise/Architecture.lean`): on a line, `O(nT)`, better than the printed `O(n³T)` |
| L14262–14355, architecture of a local fault-tolerant computer; effect on the threshold | **restricted** | Unconditional Hilbert-space thresholds for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) with neighbour interactions on two parallel lines (`HilbertMB.StabKit.threshold_twoLines_size`, `HilbertMB.StabKit.threshold_adversarial_twoLines_size`, `HilbertMB.StabKit.threshold_hamiltonian_twoLines_size`, `FT/Generic/Locality/TwoLinesSize.lean`) and on the 2D square grid (`HilbertMB.StabKit.threshold_grid_adaptive`, `HilbertMB.StabKit.threshold_grid_adaptive_general`, `FT/Generic/Locality/GridSize.lean`), single-line 1D `[[25, 1, 5]]` Hilbert-space thresholds for CSS, universal, raw-magic-state (`K = 64002`), and in-line-distilled Clifford+`T` words under coherent non-Markovian, Kraus, and eq. (15.31) diamond-norm noise at explicit closed-form `q ≤ 1 / (4 · 10⁵⁴) = 2.5 × 10⁻⁵⁵` (`250,000×`) and `ε₀ ≤ 1 / (64 · 10¹⁰⁸) = 1.5625 × 10⁻¹¹⁰` (`6.25 × 10¹⁰×`) (`BS5Line.exists_level_statDist_line_exact`, `exists_level_statDist_diam_memLine_exact`, `BS5Tower.exists_level_wrongProbU_exact`, `BS5Fac.threshold_word_coherent_exact`, `threshold_word_diamond_exact`, `threshold_word_statDist_exact`, `FT/NearestNeighbor/Line/ExactThreshold.lean`), plus kernel-checked 7-qubit CSS numerical bounds exceeding §15.2.3's cited figures (`AGP.Grid.grid_threshold_ge` `≥ 1.22 × 10⁻⁵`, `AGP.Grid.grid_quiet_threshold_ge` `≥ 1.87 × 10⁻⁵`, `AGP.Grid.lines_threshold_ge` `≥ 1.5 × 10⁻⁶`, `AGP.Grid.lines_quiet_threshold_ge` `≥ 5.7 × 10⁻⁶`, `FT/Threshold/AGP/Grid/Threshold.lean`); triangles, routes, self-similar layouts, and 1D distance-5 spread gadgets in `FT/Noise/Architecture.lean`, `LocalArchitecture.lean`, `SelfSimilarLayout.lean`, and `SpreadGadgets.lean` (`LineSpread.toleratesRate_lineTower`). The same four values hold for universal computation: circuits of `H`, `S`, `T`, `CNOT` with intermediate measurements and outcome-controlled gates, placed and routed (`AGP.Grid.univ_grid_threshold_ge`, `univ_grid_quiet_threshold_ge`, `univ_lines_threshold_ge`, `univ_lines_quiet_threshold_ge`, `FT/Threshold/AGP/Grid/UnivThreshold.lean`), and every circuit of instruments of Def 10.1 up to any `ε > 0` (`AGP.Grid.threshold_instrument`, `FT/Threshold/AGP/Grid/Instrument.lean`); every level is a circuit on the grid in time steps (`AGP.Grid.univFamily_onGridInTime`, `AGP.Grid.instrF_onGridInTime`, `FT/Threshold/AGP/Grid/WordNoisy.lean`). For codes with one logical qubit the two-line theorem holds for circuits of instruments with size factor `n³ T` (`HilbertMB.StabKit.threshold_twoLines_size_instrument`, `FT/Generic/Cuts/TwoLinesInstr.lean`, through the reset dilation `CRec.dilR`, `FT/Universal/Adaptive/InstrumentReuse.lean`). Restriction: the numerical 7-qubit placed values are proved for adversarial local stochastic Pauli noise, not yet for the noise of Def 14.1 (`docs/paper-gaps/local_threshold_values.tex`), and the 1D universal threshold uses the `[[25, 1, 5]]` Bacon–Shor code with deterministic-outcome `statDist` |
| L14356–14644, replacing measurement and classical processing by quantum circuits | **restricted** | §15.3.1: unconditional Hilbert-space measurement-free universal threshold for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) and arbitrary adaptive circuits (`HilbertMB.StabKit.threshold_gateSet_stabCode`, `HilbertMB.StabKit.threshold_gateSet_stabCode_of_pos`, `HilbertMB.StabKit.threshold_adaptive_stabCode`, `HilbertMB.StabKit.threshold_adaptive_stabCode_of_pos`, `FT/MeasurementFree/General/Stabilizer/Threshold.lean`), alongside the classical repetition-code fault tolerance (`FT/MeasurementFree/Classical*.lean`) and Steane Figure 15.5 gadgets (`FT/MeasurementFree/SteaneEC.lean`, `LevelReduction.lean`). §15.3.2: no feedback in the Steane tower `tower_run_v_congr`, level-by-level magic-state encoding `accumulated_le` (`FT/Tower/Scheduling/DelayedMeasurement.lean`), and universal Clifford+`T` / finite-gate-set slow-measurement thresholds along arbitrary parallel schedules with delay `d` (independent of `d` and the schedule) under both adversarial local stochastic CP noise and independent coherent noise, at explicit closed-form `p ≤ QHam.pCPPrepExact > 1 / (128 · 10²⁴)` and `q ≤ QHam.qUnivExact > 1 / (8 · 10¹²)` (`SlowMeas.threshold_magic_cp_exact`, `threshold_magic_unoise_exact`, `slow_word_threshold_cp_exact`, `slow_word_threshold_unoise_exact`, `slow_word_threshold_parallel_exact`, `slow_gateSet_threshold_cp_exact`, `FT/Magic/Schedule/SlowMeasurementCPThreshold.lean` & `FT/Hamiltonian/Coherent/InjectExactThreshold.lean`). Restriction: §15.3.2 slow measurements are proved on the concatenated Steane tower rather than for arbitrary stabilizer codes, and waiting EC during raw magic-state injection is not stated |
| Thm 15.4 (L14730), without fresh ancillas the state becomes maximally mixed | **done** | `sum_norm_diag_evolve_sub_le` (`FT/Limits/NoiseThreshold/UpperBounds.lean`), `log_sub_entropy_evolve_le`, `relEntropy_maxMixed_evolve_le` (`FT/Noise/FreshAncillas/EntropyFresh.lean`), Hilbert–Schmidt form in `FT/Noise/FreshAncillas/FreshAncilla.lean`; extension to all depolarizing-class Pauli channels (including three-nonzero-weight channels via Berta's entropic uncertainty relation) in `PauliThreeWeightDecay.deficit_pauliEvolve_le` and `PauliThreeWeightDecay.storage_time_lt_log_div_of_blochContractive` (`FT/Noise/DephasingStorage/PauliThreeWeightDecay.lean`) |
| L14789–14863, other error models (non-unital noise, cooling) | **done** | Every non-unital qubit channel contracts to a unique non-maximally-mixed fixed point `IsPosTP.isContraction`, `nonUnital_relax` (`FT/Noise/FreshAncillas/NonUnitalQubit.lean`); algorithmic cooling `NonUnital.marg0_compress`, `tendsto_iterate_coolBias`; dephasing `NonUnital.dephasing_no_reset` (`FT/Noise/FreshAncillas/NonUnitalCooling.lean`); the threshold claims as a reduction to the fresh-ancilla threshold, `WaitingAncillas.diamondNorm_sem_wait_sub_target_le`, `waitError_le`, `sem_stored_eq`, `numPreps_le_length`† (`FT/Noise/FreshAncillas/WaitingAncillas.lean`) |
| L14864–14989, parallelism, synchronization, pipelining | **done** | §15.5.1 `Parallelism.exists_late_qubit`, `no_fault_prob_small`, `tendsto_atMostFaults` (no threshold without parallelism), `reduced_rates_of_less_parallelism` (`FT/Noise/Architecture.lean`); §15.5.2 `LocalFrame.Sync.refinement`, `exists_reduce_rate_le`, `accuracy_padded`, `accuracy_padded_gates`, `exists_idle_gt` (`FT/Noise/Architecture/Synchronization.lean`); §15.5.3 `Pipelining.le_card_inProgress`, `steane_overlap`, `AncillaFactory.card_inFlight` |
| L14990–15079, leakage detection and leakage recovery | **done** | Leakage-reduction units `Leakage.IsLRU.map_eq`, `IsLRU.map_mixture`, reset, swap and teleportation LRUs, decay to amplitude damping, `Leakage.isLocalStochastic_leakageWindows` (`FT/Noise/Models/NoiseModels.lean`, Part 2); detection by relaxation (`FT/Noise/FreshAncillas/NonUnitalCooling.lean`) |
| L15080–15320, biased errors and bias-preserving gates | **done** | Eq. (15.13) and no bias-preserving unitary path to `CNOT` `BiasedNoise.exists_not_isDiag_midGateError_cnot` (`FT/Noise/Models/NoiseModels.lean`); Figure 15.9 and eqs. (15.14)–(15.29) `cnotFrame1_eq`, `cnotFrame2_eq`, `cnotFrame4_eq` (`FT/Noise/BiasedNoise/BiasGadgets.lean`); the phase-code gadgets (`FT/Noise/BiasedNoise/PhaseCodeGadgets.lean`) and their fault tolerance and threshold surface for every `t` (`FT/Noise/BiasedNoise/PhaseCodeThreshold.lean`); the threshold of the biased scheme: every circuit of `H`, `S`, `T` and `CNOT` tolerates adversarial local stochastic Pauli noise at rates 3.51×10⁻³ / 3.51×10⁻⁷ with bias 10⁴ `BiasedDirect.univFamily_toleratesOn`, `BiasedDirect.thresholdOn_univFamily_ge` (`FT/Threshold/BiasedDirect/UniversalThreshold.lean`), CSS circuits at 3.6×10⁻³ `BiasedDirect.thresholdOn_directFamily_ge` (`FT/Threshold/BiasedDirect/DirectThreshold.lean`); distillation tolerates 5.8 % on raw states, and at 1/15 a local stochastic noise rejects every 15-to-1 attempt `BS5Fac.exists_isLocalStochastic_syn` (`FT/NearestNeighbor/LineMagic/FactoryObstruction.lean`). These are for Pauli faults only (`docs/paper-gaps/biased_noise_scheme.tex`) |
| L15335–15426, correlated errors | **done** | Pair events local stochastic with rate `√P`, the exercise bound, and failure when every pair may fail (`FT/Noise/Models/NoiseModels.lean`, Part 1; `IsLocalStochastic.pathWeight_pairs`, `PowerLaw.pairRate_le`); the power-law Hamiltonian version `FT/Hamiltonian/NonMarkovian/PowerLawThreshold.lean`, concrete Steane Clifford AKP threshold `FT/Tower/Coherent/Clifford/AKP.lean`, and pruned exact-coefficient `> 1,970×` sharper AKP noise-strength threshold `QCohAKP.exists_level_wrongProbQ_akp_strength_pruned` (`FT/Tower/Coherent/DDAndAKPExact.lean`) |
| L15427–15523, coherent errors | **done** | Eqs. (15.31)–(15.32) and random over-rotations as stochastic errors (`FT/Hamiltonian/NonMarkovian.lean`, Part 2); purification (15.33) (`Quantum/Channel/Diamond/StinespringContinuity.lean`); end-to-end coherent-noise threshold in Hilbert space for every multi-block fault-tolerant quantum `Kit` (`t ≥ 1`) in `FT/Generic/CoherentNoise/Tower.lean`, `FT/Generic/CoherentNoise/Threshold.lean`, `FT/Generic/CoherentNoise/BookRate.lean`, and exact-coefficient `FT/Generic/CoherentNoise/SharpRate.lean` (`HilbertMB.Kit.exists_level_statDist_exact`, `HilbertMB.Kit.exists_level_statDist_mixed_exact`, `HilbertMB.Kit.exists_level_statDist_unitary_exact`, and `HilbertMB.SteaneKit.steane_exists_level_statDist_exact` at `p ≤ 1 / 515685`, `> 29.2×` above eq. (15.66)'s `1 / 15060227`), concrete Steane Clifford/CSS/universal coherent towers with exact coefficients and overlapping malignant pairs (`QCoh.exists_level_polylog_statDist_clifford_refined` / `QCoh.exists_level_polylog_statDist_chan_refined` / `QCoh.exists_level_statDist_ampDamp_le_refined` (`1,221×` in `γ`) / `QCohU.threshold_gateSet_polylog_encRaw_refined` at `≤ 1 / 300000` (`34.95×`) in `FT/Hamiltonian/Coherent/UnitaryExactThreshold.lean`, `QCoh.Pruned.exists_level_wrongProbQ_pruned` `≤ 1 / 236200` + `QCohDD.exists_level_wrongProbQ_dd_of_strength_pruned` (`S ≤ 1 / 688`, `6.65×`), `QCoh.SemMal.exists_level_wrongProbQ_sem` `≤ 1 / 211600`), explicit closed-form universal injected-magic-state coherent, over-rotation, late-magic, adversarial CP, and slow-measurement thresholds at `q ≤ QHam.qUnivExact > 1 / (8 · 10¹²)` and `p ≤ QHam.pCPExact > 1 / (64 · 10²⁴)` (`QCohU.threshold_gateSet_inject_overhead_exact`, `LateMagic.threshold_word_rot_inject_late_exact`, `QHam.threshold_gateSet_cpNoisyPrep_exact`, `SlowMeas.slow_gateSet_threshold_cp_exact` in `FT/Hamiltonian/Coherent/InjectExactThreshold.lean`), universal gate-set coherent thresholds with noisy preparations for arbitrary stabilizer codes (`HilbertMB.StabKit.threshold_prep_gateSet`, `threshold_prep_shared_gateSet`, `FT/Generic/Stabilizer/PrepHam.lean`), and exact-coefficient coherent repetition-code bit towers (`CoherentTower.exists_level_wrongProb_three_exact` `< 1 / 521`, `CoherentTower.exists_level_wrongProb_seven_exact` `≤ 1 / 350`, `FT/ExRec/MalignantPairsOverlapping.lean`) |
| Def 15.1 (L15508), fault-path operators of composed fault paths | **done** | Multi-block quantum concatenated circuits: `HilbertMB.Kit.badTow` (`FT/Generic/CoherentNoise/Tower.lean`, untruncated bad sets repairing the false truncated eq. (15.72) of `NonMarkovianLevel.badness_not_local`); truncated bad sets for bit circuits `BitTower.tbadSet`, `BitTower.tcbad` (`FT/Tower/Coherent/Truncated.lean`), with confinement (`exists_confined_tbadSet`†), ideal outcome when empty (`outcome_eq_of_tcbad_eq_empty`), and inclusion in untruncated `BitTower.cbad` (`tbadSet_subset_ubadSet`†, `tcbad_subset_cbad`†) |
| Def 15.2 (L15537), non-Markovian error model | **done** | `HamNoise.HamModel` (`FT/Hamiltonian/Model/NoiseModel.lean`) for an arbitrary complete complex Hilbert space bath `H` with integrable (`HamModel.IsRegular`) bounded Hamiltonian coupling terms and bath dynamics (`FT/Hamiltonian/Model/BathDynamics.lean`); finite-dimensional bath precursor `NonMarkovianModel.Model` (`FT/Hamiltonian/NonMarkovian/Model.lean`) |
| Thm 15.5 (L15566), non-Markovian threshold | **done** | Unconditional for every stabilizer code with `k = 1` (or subcode of any `k ≥ 1` via `StabCode.exists_subcode_one`) and `d ≥ 2t + 1` (`t ≥ 1`), arbitrary adaptive circuits of instruments with classical feed-forward, arbitrary complete complex Hilbert space bath `H`, integrable Hamiltonian coupling terms, arbitrary mixed bath states, and `O(T polylog(T/ε))` location overhead: `HilbertMB.StabKit.threshold_hamiltonian_instrument` (`FT/Generic/Stabilizer/AdaptInstr.lean`) and `HilbertMB.StabKit.threshold_hamiltonian_prep_gateSet` / `threshold_hamiltonian_prep_shared_gateSet` (`FT/Generic/Stabilizer/PrepHam.lean`); exact-coefficient multi-block quantum `Kit` & continuous-time Hamiltonian thresholds (`HilbertMB.Kit.exists_level_statDist_of_hamModel_exact`, `HilbertMB.SteaneKit.steane_exists_level_statDist_of_hamModel_exact` at `m η ≤ 1 / 515685`, `FT/Generic/CoherentNoise/SharpRate.lean`), scheduled Clifford (`QHam.cohWExact < 10¹²`, `139.6×` sharper, pure + mixed bath) and universal injected-magic-state (`QHam.qUnivExact > 1 / (8 · 10¹²)`, `> 7.78 × 10¹²×` above `1 / (6720 a b)`) Hamiltonian thresholds (`QHam.exists_level_statDist_clifford_of_isFaultFamily_refined`, `exists_uniformTowerReduction_univ_ham_mixed_exact`, `exists_level_statDist_gateSet_of_isFFFaultFamily_exact`, `FT/Hamiltonian/MagicTower/ExactRates.lean`), explicit closed-form universal coherent, late-magic, adversarial CP, and slow-measurement thresholds (`FT/Hamiltonian/Coherent/InjectExactThreshold.lean`), exact-coefficient nearest-neighbour Hamiltonian thresholds (`HilbertMB.SteaneKit.threshold_hamiltonian_layout_exact` `> 252×` sharper in `FT/NearestNeighbor/TwoLines/HamiltonianExact.lean`; universal Clifford+`T` safe-SWAP `HilbertMB.MemTower.FProg.threshold_hamiltonian_layers_safeSwap_exact` `> 125×` sharper in `FT/NearestNeighbor/SafeSwap/ExactThreshold.lean`), exact-coefficient 1D line `[[25, 1, 5]]` universal/distilled thresholds (`BS5Line.exists_level_norm_sum_cbadLine_le_exact`, `BS5Line.exists_level_statDist_line_exact`, `BS5Fac.threshold_word_coherent_exact` at `q ≤ 2.5 × 10⁻⁵⁵` (`250,000×`), `BS5Fac.threshold_word_diamond_exact` / `threshold_word_statDist_exact` at `ε₀ ≤ 1.5625 × 10⁻¹¹⁰` (`6.25 × 10¹⁰×`), `FT/NearestNeighbor/Line/LineAmplitudeExact.lean` & `FT/NearestNeighbor/Line/ExactThreshold.lean`), and exact-coefficient Clifford/CSS/universal coherent towers (`QCoh.exists_level_polylog_statDist_clifford_refined` / `QEnt.exists_level_polylog_statDist_ff_ent_refined` / `QDistill.exists_distill_ff_le_refined` / `QCohU.threshold_gateSet_polylog_encRaw_refined` `≤ 1 / 300000`, `QCoh.Pruned.exists_level_polylog_pruned` `≤ 1 / 236200`, `QCoh.SemMal.exists_level_polylog_sem` `≤ 1 / 211600`) |
| Lemma 15.6 (L15573), fault-path expansion | **done** | Arbitrary complete complex Hilbert space bath `H` and integrable (`HamModel.IsRegular`) Hamiltonian terms: `HamNoise.HamModel.sum_W`, `HamNoise.HamModel.IsRegular.isLocallyBounded_W`, `HamNoise.HamModel.IsRegular.norm_W_le`, `HamNoise.HamModel.W_eq_limitW` (`FT/Hamiltonian/Model/Paths.lean`) and `HamNoise.HamModel.IsRegular.isFaultFamily` (`FT/Hamiltonian/Model/Runs.lean`), matching the discrete-time limit `Model.tendsto_faultPathExpansion`† (`FT/Hamiltonian/NonMarkovian/Limit.lean`) with operator-norm bound `∏_{L ∈ Ω} m_L η` |
| Lemma 15.7 (L15755), level reduction for non-Markovian noise | **done** | Multi-block fault-tolerant quantum protocols (`K : Kit`, `t ≥ 1`) at one level and every concatenation level: both the **exact printed eq. (15.66) rate `C(A, t + 1) (2 e p)^{t + 1}`** (`HilbertMB.Kit.isLocallyBounded_badTow_bookRate`, `SteaneKit.steane_bookThreshold_gt` `> 1 / 15060227`, `FT/Generic/CoherentNoise/BookRate.lean`) and the **exact leading-coefficient rate `C(A, t + 1) (κ p)^{t + 1} (1 + κ p)^{2 A}`** (`HilbertMB.Kit.isLocallyBounded_bad_exact`, `HilbertMB.Kit.isSpanFamily_oneLevel_exact`, `HilbertMB.Kit.isLocallyBounded_badTow_exact`, `HilbertMB.Kit.isSpanFamily_tower_exact`, `HilbertMB.SteaneKit.steane_exactThreshold_gt` `> 1 / 515685`, `HilbertMB.SteaneKit.steane_exactThreshold_gt_mul_bookThreshold` `> 29.2×` above eq. (15.66), `FT/Generic/CoherentNoise/SharpRate.lean`), scheduled Clifford (`QHam.isLocallyBounded_pushW_refined`, `QHam.exists_uniformTowerReduction_mixed_refined`) and universal injected-magic-state (`QHam.isLocallyBounded_jpushW_exact`, `QHam.exists_uniformTowerReduction_univ_exact`, `FT/Hamiltonian/MagicTower/ExactRates.lean`) uniform tower reductions, 1D line noisy-encoder level reduction with explicit `K = 64002` (`BS5Inj.isLocallyBounded_sum_cbadJ_exact`, `FT/NearestNeighbor/Line/ExactThreshold.lean`), fragile-site exact leading coefficients (`DagExRec.Wiring.hasRepW_subset_badFrag_exact`, `FT/Tower/Coherent/ExactFrag.lean`), and overlapping malignant-pair level reduction (`DagExRec.Wiring.isLocallyBounded_badCrit_of_witness`, `AGPLemma10.isLocallyBounded_push_malSet`, `FT/ExRec/MalignantPairsOverlapping.lean`). Correction: eq. (15.72) fails with truncation (`NonMarkovianLevel.badness_not_local`) |
| Claim 15.8 (L15866), inclusion–exclusion for `V_{C,Ξ}` | **done** | `AmplitudeRep.sum_inter_eq_alternating`, `AmplitudeRep.sum_inter_eq_sum_powerset_sdiff` (`FT/Hamiltonian/NonMarkovian/InclusionExclusion.lean`): identity (15.74) for weights in any additive group; the bound it feeds is `AmplitudeRep.hasRep_indicator`, `AmplitudeRep.norm_sum_smul_le` |
| L16083–16189, effect of coherent errors on the threshold | **done** | Eq. (15.105) `NonMarkovianThreshold.nmThreshold_one`; the sign average as a stochastic error `Coherent.average_rotation`, with a random axis `Coherent.sum_average_rotation`, and "any Pauli channel" `Coherent.exists_average_rotation_eq` (`FT/Noise/Models/CoherentPauliMixture.lean`); eqs. (15.106)–(15.108) `NonMarkovianThreshold.two_sin_sq_lt_of_abs_lt`; Pauli twirling to a Pauli channel `Coherent.twirl_rotation` (`FT/Hamiltonian/NonMarkovian.lean`). The ratios of the two bounds are arithmetic on the displayed formulas, and the rest of the section is heuristic; the restriction of Theorem 15.5 itself is in its row |
| L16190–16286, error models not covered | **excluded** | Discussion of open problems |

### Chapter 16. Other topics in fault tolerance

| Item | Status | Library / reason |
|---|---|---|
| §16.1–16.4 (L16287–16290) | **excluded** | Section titles only in the 2026 draft; the library has independent material (`FT/Gadget/AncillaFactory.lean`, `FT/Hamiltonian/NonMarkovian/PowerLawThreshold.lean`, `FT/Limits/NoiseThreshold/UpperBounds.lean`) |

### Chapter 17. Topological codes

| Item | Status | Library / reason |
|---|---|---|
| L16360–16419, the toric code `[[2L², 2, L]]` | **done** | `ToricLattice.toricLatticeCode`, `numLogical_toricLatticeCode`, `distance_toricLatticeCode` (`Codes/Quantum/Toric/Lattice.lean`) |
| Prop 17.1 (L16425), products of plaquettes are closed loops | **done** | `Toric.mem_dual_xStabilizers_iff` with the CSS condition (`Codes/Quantum/Toric/Geometry.lean`) |
| Prop 17.2 (L16443), closed loops are in the normalizer | **done** | `Toric.mem_dual_xStabilizers_iff`, `homologous_loops` |
| Def 17.1 (L16469), cycle | **done** | `Toric.boundary` (`boundary e = 0`), `ToricLattice` |
| Def 17.2 (L16524), surface code of a cellulated surface | **done** | `Codes/Quantum/Surface/ClosedCodes.lean` (rotation systems), `Codes/Quantum/Surface/BoundedCodes.lean` |
| L16544–16701, defects in the toric code | **done** | `mulVec_stabilizer_sign`, `faceBoundary_dotProduct`, `starChain_dotProduct`, braiding `braiding_primal_around_dual`, `braiding_dual_around_primal`, `braiding_same_type` (`Codes/Quantum/Toric/Defects.lean`) |
| L16702–16801, surface codes with boundaries and holes | **done** | Number of logical qubits and the distance formula for holes of any size and type (`Codes/Quantum/Surface/BoundedCodes.lean`); planar patches (`Planar.lean`, `PlanarBoundaries.lean`, `PlanarHoles.lean`); Figure 17.12 and its distance 3 (`SurfaceHoles.le_zDistance_holeCode`, `le_xDistance_holeCode`, `Codes/Quantum/Surface/Holes.lean`) |
| L16814–16918, decoding as a matching problem | **done** | Generic graph with open vertices (rough boundaries): chains to pairings `MatchingDecoder.exists_matching_le`; pairings to chains `relBd_chainOf`, `hammingNorm_chainOf_le` (`Binary/Matching/Decoder.lean`); reduction to maximum-weight matching on the corrected boundary graph `chainOf_pullPairing_minimum`, through Edmonds' algorithm `chainOf_blossom_minimum`, without boundaries `chainOf_minimum_of_isMaxWeight_complete` (`Binary/Matching/DecoderReduction.lean`); 100% computable `Costed` end-to-end polynomial-time boundary matching decoder `BoundaryMatching.decodeFullC`, `decodeFullC_spec`, `decodeFullC_cost_le` (`Binary/Matching/BoundaryRun.lean`); surface codes with boundaries correct `2|e| < d` for `Z` and `X` errors (`BoundedSurface.Cellulation.matching_corrects`†, `_X`, `Codes/Quantum/Surface/BoundedMatching.lean`) with computable `O(L⁶)` full RAM cost `BoundedSurface.Cellulation.runDecoderFullC`, `runDecoderFullC_spec`, `runDecoderFullC_cost_le_L6` (`Codes/Quantum/MatchingRunSteps.lean`); torus `Toric.decode_via_maxWeight` (`C > 2L²`; the toric distance is the graph distance, `Toric.pairCost_eq_pairDist`†) and computable `O(L⁶)` `Toric.decodeFullC` / `decodeFullC_spec`. Corrected (false-source): the printed boundary graph (virtual node joined only to its own defect, L16897–16910) fails, `printedBoundaryGraph_fails`; `docs/paper-gaps/gottesman_boundary_matching.tex`. Unreachable pairs cost `|E|+1`, so with open vertices the constant must exceed `m(|E|+1)` rather than the largest distance; without open vertices it need only exceed every distance between defects |
| Def 17.3 (L16922), graph | **done** | `Finset (Sym2 V)` edge sets (`Binary/Matching/Blossom/EdmondsMatching.lean`) |
| Def 17.4 (L16974), planted tree | **done** | `PlantedTree` (`Binary/Matching/Blossom/EdmondsMatching.lean`) |
| Def 17.5 (L17004), augmenting path | **done** | `Binary/Matching/Blossom/Structure.lean` |
| Subroutine 17.1 (L17018), reverse augmenting path | **done** | `Binary/Matching/Blossom/Algorithm.lean`, part of `Blossom.algorithm_correct` |
| Def 17.6 (L17039), blossom | **done** | `Binary/Matching/Blossom/Structure.lean` |
| Subroutine 17.2 (L17048), collapse blossom | **done** | `Binary/Matching/Blossom/Algorithm.lean`, part of `Blossom.algorithm_correct` |
| Subroutine 17.3 (L17095), expand blossom | **done** | `Binary/Matching/Blossom/Algorithm.lean`, part of `Blossom.algorithm_correct` |
| Subroutine 17.4 (L17135), weight adjustment | **done** | `Binary/Matching/Blossom/Algorithm.lean`, part of `Blossom.algorithm_correct` |
| Subroutine 17.5 (L17156), grow tree | **done** | `Binary/Matching/Blossom/Algorithm.lean`, part of `Blossom.algorithm_correct` |
| Alg 17.6 (L17174), Edmonds' algorithm | **done** | `Blossom.algorithm_correct` (`Binary/Matching/Blossom/Termination.lean`): termination, reachability of a terminal state, maximum weight with a dual certificate; `Edmonds.isMaxWeight_of_slack` |
| L17213–17348, robust syndrome decoding | **done** | Spacetime matching of repeated toric measurements (`ToricSpacetime*.lean`), the time boundaries and the crossing failure (`TimeBoundary.detector_eq_chainBoundary`, `Codes/Quantum/Toric/TimeBoundary.lean`), the likelihood weights of eqs. (17.11)–(17.13) (`Codes/Quantum/Toric/Defects.lean`) |
| L17358–17600, transversal gates, creation and measurement of logical qubits, lattice surgery | **done** | Transversal Hadamard with the diagonal shift (`Codes/Quantum/Toric/Defects.lean`, §17.3.1); preparation by measuring the checks `CSSPrep.translate_of_mem`, torus specializations, `Toric.prepare_zero_any_pairing` (`Codes/Quantum/Surface/Preparation.lean`); destructive measurement, with the printed classical distance `4` corrected to at most `3` (a weight-3 boundary check) (`minDist_cycleCode_le_three`, `Codes/Quantum/Surface/ClassicalDistance.lean`); merge and split (`FT/Surface/LatticeSurgery/`, `Codes/Quantum/Surface/Seam/`) |
| Protocol 17.7 (L17812), magic states by patch growth | **done** | `LatticeSurgery.protocol_17_7`, `grow_by_merge` (`FT/Surface/LatticeSurgery/XX.lean`) for steps 2 and 4, Protocol 13.3 for step 3 |
| L17829–17885, threshold with surface codes | **done** | Unconditional threshold in the form of Theorem 10.4 for words over `{H, T, T†, CNOT}` under §17.3.5's phenomenological local stochastic noise model, with every lattice-surgery gadget and both `T`/`Y` distillation factories constructed explicitly (removing the external factory-slot hypothesis of the earlier `FT/Surface/Factory.lean`) and distance and factory level `O(log(N/ε))`: `SurfaceComputation.Src.surface_threshold_words_had` (`FT/Surface/Universal/HadThreshold.lean`; realizes Hadamard via three teleported `|Y⟩` gates as a choice left open by the book); single-pass streaming adaptive Clifford+`T` computation with readout and reset in `LatticeSurgery.Seam.Parallel.Register.Factory.Prepared.Streaming.compiled_threshold` |

### Chapters 18–21 and appendices

| Item | Status | Library / reason |
|---|---|---|
| Chapter 18 (L17886–17891), other methods of error control | **excluded** | Section titles only; the library has subsystem codes (`Stabilizer/CodeFamilies/Subsystem.lean`) and entanglement distillation independently |
| Chapter 19, channel capacity | **excluded** | Titles only; `Quantum/Channel/Capacity/NoCloningCapacity.lean`, `Stabilizer/Bounds/HashingBound.lean` exist independently |
| Chapter 20, graph states | **excluded** | Titles only; `Stabilizer/Measurement/GraphState.lean` exists independently |
| Chapter 21 (L17924–17926), cryptography | **excluded** | Titles only; `Crypto/SecretSharing.lean`, `Crypto/MultipartyComputation.lean` exist independently |

## Per-chapter summary

| Chapter | Rows | done | restricted | open | excluded |
|---|---|---|---|---|---|
| 1 | 16 | 14 | 0 | 0 | 2 |
| 2 | 26 | 25 | 0 | 0 | 1 |
| 3 | 32 | 32 | 0 | 0 | 0 |
| 4 | 34 | 34 | 0 | 0 | 0 |
| 5 | 7 | 7 | 0 | 0 | 0 |
| 6 | 18 | 18 | 0 | 0 | 0 |
| 7 | 15 | 15 | 0 | 0 | 0 |
| 8 | 20 | 20 | 0 | 0 | 0 |
| 9 | 14 | 14 | 0 | 0 | 0 |
| 10 | 25 | 22 | 0 | 0 | 3 |
| 11 | 13 | 13 | 0 | 0 | 0 |
| 12 | 11 | 9 | 0 | 0 | 2 |
| 13 | 15 | 15 | 0 | 0 | 0 |
| 14 | 26 | 21 | 2 | 0 | 3 |
| 15 | 21 | 15 | 4 | 0 | 2 |
| 16 | 1 | 0 | 0 | 0 | 1 |
| 17 | 22 | 22 | 0 | 0 | 0 |
| 18–21 | 4 | 0 | 0 | 0 | 4 |
| Total | 320 | 296 | 6 | 0 | 18 |

## Open and restricted rows

The rows below are those with a known restriction, other than section rows whose restriction is
named in the table above.

| Row | State |
|---|---|
| Thm 15.1 | every `D`; running time only as an operation count with two oracles |
| Thm 15.2 | conditional on `NormEquationHyp`; no running time |

## Book errata corrected in Lean without a paper-gap note

The following rows are **done** or **restricted** against a corrected statement whose only record
was originally a module or declaration docstring: Thm 2.6 (strict inequality), Thm 3.11 (frame dependence),
Thm 3.12 (first sentence), §8.1.3 (`4 ∣ d` phase group in `Pauli/ModularQudit.lean`), §8.2.2 (`p = 3`
uniqueness of the 5-qutrit stabilizer code in `Stabilizer/Qudit/FiveQutritUnique.lean`), Prop 9.3 (`j = 1`
counterexample, proved for all `j ≥ 2` in `Stabilizer/Convolutional/DistanceAll.lean`), Def 9.4 (literal
catastrophic codes), Thm 10.3 (eqs. (10.28), (10.31)), Protocol 13.3 (normalization of (13.25)),
Lemma 13.5 (finiteness of the Clifford group and cat-controlled non-transversal gadgets), §14.5.3
(280 locations), Thm 14.7 (location of the fixed point), Lemma 15.7 (eq. (15.72)), Thm 1.1
(eqs. (1.60), (1.63), (1.65)), Prop 15.3 (constant). All except Prop 15.3 are now collected in
`docs/paper-gaps/gottesman_errata.tex`, together with Table 14.1 (rectangle size `490`),
eqs. (14.67)–(14.68) (level-2 rates) and §17.3.2 (classical distance at most `3`, not `4`, for a
patch with boundaries). Figure 11.2, listed here earlier as an erratum, is correct as printed
(row L9536–9591). The §17.2.1 boundary graph (L16897–16910) has its own note,
`docs/paper-gaps/gottesman_boundary_matching.tex`.
