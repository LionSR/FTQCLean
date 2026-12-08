# Coverage of Gottesman's book by FTQCLean

**Source.** D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, draft of
31 March 2026 (`References/Gottesman/QECCbook-2026.pdf`, 377 pages). The developed text is
Chapters 1–15 and 17 (75 top-level sections); Chapters 16, 18–21 and the appendices are section
titles only.

**Revision audited.** Branch `claude/funny-goodall-ih2cwq` at
`187416efbadc72b5a23f081c317a031438efc697` (contains `origin/main` at `e99d287`), working tree
of 8 December 2026. The tree was being edited by other agents during the audit; at the time of
writing `rg -n sorry FTQCLean` finds only a comment in `FTQCLean/Cert/Checker.lean` (a `sorry` in
`FT/Tower/CSS/Certificate.lean`, `CSS.Checks.cert_R`, seen earlier in the audit, had been removed
by the time of the final check). `skeleton/` and `tests/` are not counted.

**Method.** The numbered items of each section were extracted from the PDF text (definitions,
theorems, lemmas, propositions, corollaries, claims, procedures, protocols, algorithms; the
book's definition counters skip some numbers, e.g. there is no Definition 2.4, 3.8, 4.7 or 8.8 in
the 2026 draft). For each item the library was searched by citation (`rg "Theorem 10.4"` and
variants) and by content, and the Lean statement of the main declaration was opened and compared
with the book's hypotheses and conclusion. Not every one of the roughly 250 items was opened; the
statements opened are those of every theorem-level item in Chapters 10–15 and 17, and of the
principal theorem of each section in Chapters 1–9. Items marked *not verified* were accepted from
the declaration name and docstring only. Library citations use the numbering of the 2024 draft
in a few places (e.g. "Definition 2.9", "Theorem 1.8", "Proposition 2.6"); those were ignored
unless the content matched.

Status of an item:

* **done** — a Lean statement with the book's hypotheses (or weaker) and conclusion (or
  stronger). Small, documented book errata corrected in Lean count as done.
* **restricted** — proved under an extra restriction, named in the last column.
* **conditional** — the Lean statement takes as a hypothesis something the book proves.
* **missing** — no Lean statement found.

Score of a section: **direct** (every numbered item done, or the section's content formalized
when it has no numbered items), **partial** (some items done, or only restricted or conditional
forms, or only part of the unnumbered content), **not found**.

---

## Chapter 1. Quantum errors

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 1.1 quantum channel | done | `KrausFamily`, `KrausFamily.IsTP` (`Quantum/Channel/KrausFamily.lean`) | Channels are given by finite Kraus families |
| Def 1.2 dephasing channel | done | `dephasingChannel` (`Quantum/Channel/Noise.lean`) | |
| Def 1.3 depolarizing channel | done | `depolarizingChannel` (`Quantum/Channel/Noise.lean`) | |
| Def 1.4 Pauli channel | done | `pauliChannel`, `bitFlipChannel` (`Quantum/Channel/Noise.lean`, `ErrorModels.lean`) | |
| Def 1.5 amplitude damping | done | `amplitudeDampingChannel` (`Quantum/Channel/Noise.lean`) | |
| Def 1.6 erasure error | done | `erasureChannel` (`Noise.lean`), `erasureOp` (`Quantum/Code/Erasure.lean`) | |
| Def 1.7 multi-qubit Pauli channel | done | `multiQubitPauliChannel` (`Quantum/Channel/Twirling.lean`) | |
| Def 1.8 independent channel | done | `ManyBody.prodFamily`, `map_pi_eq_piMap` (`Quantum/Channel/DiamondNorm.lean`) | |
| Def 1.9 weight / `t`-qubit error | done | `KrausFamily.IsSiteErrors` (`Quantum/Channel/Noise.lean`), `ManyBody.weightAtMostOperators` | |
| Def 1.10 `t`-qubit erasure | done | `KrausFamily.IsErasures` (`Quantum/Channel/Noise.lean`) | |
| Thm 1.1 independent channel ≈ `t`-qubit error map | restricted | `theorem_1_1`, `theorem_1_1_choose`, `theorem_1_1_qubit` (`Quantum/Channel/IndependentNoise.lean`) | Weaker constant: prefactor `1 + (1 + 3ε)^n` instead of `5`, base `4eε` instead of `(4e+2)ε`, and the stronger hypothesis `4ε(n−t−1) ≤ t+1` instead of `ε ≤ (t+1)/(n−t−1)`. The module records gaps in the book's proof (eqs. (1.60), (1.63), (1.65)) that make the printed constant unproved |
| Lemma 1.2 binomial tail bounds | done | `binomial_tail_le`, `sum_choose_mul_pow_le` (`ForMathlib/Combinatorics/BinomialTail.lean`, `Quantum/Channel/DiamondBounds.lean`) | |
| Lemma 1.3 Kraus form near the identity | done | `lemma_1_3`, sharper `exists_kraus_near_id` (`Quantum/Channel/IndependentNoise.lean`) | |

Sections: 1.1 direct; 1.2 direct; 1.3 partial (Theorem 1.1 only with a weaker constant);
1.4 (no numbered items: errors during computation, location noise) direct through
`FT/Location`, `FT/Noise/LocalStochastic.lean`, `FT/Noise/BasicModel.lean`.

## Chapter 2. Basics of quantum error correction

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 2.1 no-cloning | done | `no_cloning`, `no_cloning_linear` (`Quantum/Channel/NoCloning.lean`) | |
| Def 2.1 QECC `(U, ℰ)` | done | `IsQECCWith`, `IsQECC` (`Quantum/Channel/Correction.lean`) | |
| Prop 2.2 constants independent of the codeword | done | `isQECCWith_iff_forall_exists_scalar`, `IsQECCWith.exists_const` (`Quantum/Channel/Correction.lean`) | |
| Prop 2.3 encoders with the same image | done | `isQECC_congr_range`, `exists_unitary_eq_mul` (`Correction.lean`, `Quantum/Code/Encoder.lean`) | |
| Thm 2.4 linearity of correction | done | `IsQECCWith.span`, `isQECCWith_span_iff`, `QCode.corrects_span_iff` | |
| Cor 2.5 weight-`t` Paulis suffice | done | `IsQECCWith.of_subset_span`, `corrects_siteErrors_iff_pauli` (`Stabilizer/Hilbert/PauliBridge.lean`) | |
| Thm 2.6 independent noise is corrected | done | `diamondNorm_logical_sub_id_le` (`Quantum/Channel/IndependentNoise.lean`) | Non-strict inequalities; corrects the book's eq. (2.53) |
| Thm 2.7 QECC conditions | done | `isQECC_iff_corrects`, `Encoder.isQECC_iff` (`Quantum/Channel/Recovery.lean`) | |
| Def 2.2 degenerate code | done | `QCode.IsDegenerate` (`Quantum/Code/Bounds.lean`) | |
| Def 2.3 distance | done | `QCode.DistGE`, `QCode.distance` (`Quantum/Code/Distance.lean`) | |
| Cor 2.8 distance `d` corrects `⌊(d−1)/2⌋` | done | `distGE_iff_corrects_siteErrors` (with converse) (`Quantum/Code/Distance.lean`) | |
| Def 2.5 degenerate (distance form) | done | `QCode.IsDegenerateFor` (`Quantum/Code/Bounds.lean`) | |
| Def 2.6 error-detecting code | done | `QCode.Detects` (`Quantum/Code/Basic.lean`) | |
| Thm 2.9 detection conditions | done | `mem_detectable_iff_forall_projMatrix_mulVec`, `mem_detectable_iff_projMatrix` (`Quantum/Code/Conditions.lean`) | |
| Def 2.7 detectable errors | done | `QCode.detectable` (`Quantum/Code/Basic.lean`) | |
| Thm 2.10 `d − 1` erasures | done | `distGE_succ_iff_corrects_erasureErrors` (`Quantum/Code/Erasure.lean`), `QCode.DistGE.corrects_of_isErasures` | |
| Prop 2.11 equivalent forms of the conditions | done | `corrects_iff_diag`, `corrects_iff_self_diag`, `corrects_iff_conjTranspose_mul_self` (`Quantum/Code/Conditions.lean`) | |
| Prop 2.12 erasure ⇔ reduced state independent of codeword | done | `corrects_traceOut_iff_detects`, `exists_recovery_traceOut_iff` (`Quantum/Code/InfoTheoretic.lean`), `corrects_erasureOp_iff` | |
| Def 2.8 equivalent codes | done | `QCode.IsEquivalent` (`Quantum/Code/Equivalence.lean`) | |
| Prop 2.13 equivalence preserves `k`, `d` | done | `IsEquivalent.finrank_eq`, `IsEquivalent.distance_eq` (`Quantum/Code/Equivalence.lean`) | |

Sections: 2.1–2.6 direct (2.2 and 2.3, which have no numbered items, through
`Codes/Quantum/Repetition.lean` and `Codes/Quantum/ShorStates.lean`; not verified in detail).

## Chapter 3. Stabilizer codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 3.1 Pauli group | done | `Pauli`, `GenPauli` (`Pauli/Qubit.lean`, `Pauli/Basic.lean`) | |
| Def 3.2 Pauli modulo phase | done | `StabCode.hat`, `Pauli.toSymp` (`Stabilizer/Basic.lean`) | |
| Def 3.3 stabilizer of a code | done | `pauliStabilizer` (`Stabilizer/Hilbert/CodeSpace.lean`) | |
| Prop 3.1 properties of `S(T)` | done | `neg_one_mem_pauliStabilizer_iff`, `fixedSpace_eq_bot_of_neg_one_mem` (`CodeSpace.lean`) | |
| Def 3.4 code space of `S` | done | `StabCode`, `StabCode.codeSpace` (`Stabilizer/Basic.lean`, `CodeSpace.lean`) | |
| Def 3.5 stabilizer code | done | `IsStabilizerCode` (`CodeSpace.lean`) | |
| Prop 3.2 `S = S(T(S))` | done | `pauliStabilizer_codeSpace` (`CodeSpace.lean`) | |
| Prop 3.3 `dim = 2^{n−r}` | done | `finrank_codeSpace`, `finrank_codeSpace_mul_card` (`CodeSpace.lean`) | |
| Def 3.6 stabilizer state | done | `finrank_codeSpace_eq_one_iff` (`CodeSpace.lean`) | |
| Def 3.7 normalizer | done | `StabCode.normalizer` (`Stabilizer/Normalizer.lean`) | |
| Thm 3.4 undetectable errors, distance | done | `toMatrix_mem_detectable_iff`, `distance_codeSpace` (`Stabilizer/Hilbert/Detection.lean`) | |
| Thm 3.5 correctable sets | done | `corrects_codeSpace_iff` (`Detection.lean`), `distGE_iff_correctsPaulis` | |
| Prop 3.6 degenerate iff `E₁†E₂ ∈ S` | done | `isDegenerateFor_codeSpace_iff` (`Detection.lean`) | |
| Def 3.9 degenerate stabilizer code | done | `StabCode.IsDegenerate` (`Stabilizer/Distance.lean`) | |
| Def 3.10 syndrome | done | `syndrome`, `syndromeHom` (`Stabilizer/Syndrome.lean`) | |
| Prop 3.7 properties of `c`, `σ` | done | `syndrome_mul` (`Syndrome.lean`) | |
| Prop 3.8 same syndrome iff same coset of `N(S)` | done | `IsGeneratedBy.syndrome_eq_iff` (`Syndrome.lean`) | |
| Prop 3.9 `|N(S)| = 4·2^{n+k}` | done | `card_normalizer` (`Stabilizer/Normalizer.lean`) | |
| Prop 3.10 same coset of `S` iff same action | done | `forall_mulVec_eq_iff` (`Stabilizer/Hilbert/Sectors.lean`), `logicalHom_eq_one_iff` | |
| Thm 3.11 `N(S)/S ≅ P_k` | done | `LogicalFrame.quotientEquiv`, `toQuotient_bijective` (`Stabilizer/Logical.lean`) | Isomorphism depends on a chosen logical frame (book erratum recorded) |
| Thm 3.12 nondegenerate ⇒ distinct syndromes | done | `syndrome_injOn_of_not_isDegenerateFor` (`Stabilizer/Distance.lean`) | |
| Prop 3.13 syndrome and success probabilities | done | `sum_synProb`, `succProb_eq_sum_synSuccProb`, `succProb_le_of_isMaxLikelihood` (`Stabilizer/MLDecoding.lean`) | not verified in detail |
| Def 3.11 binary symplectic representation | done | `Pauli.toSymp`, `toSympHom` (`Pauli/Basic.lean`) | |
| Def 3.12 symplectic form | done | `Symp.form` (`Symplectic/Basic.lean`) | |
| Prop 3.14 `v_P ⊙ v_Q = c(P,Q)` | done | `Pauli.commute_iff`, `commute_iff_isIsotropic` (`Pauli/Qubit.lean`, `Pauli/Image.lean`) | |
| Def 3.13 symplectic dual | done | `Symp.dual` (`Symplectic/Basic.lean`) | |
| Def 3.14 independent Paulis | done | `Pauli.IsIndependent` (`Pauli/Independent.lean`) | |
| Lemma 3.15 prescribed commutation | done | `exists_forall_form_eq`, `card_forall_form_eq` (`Pauli/Independent.lean`) | |
| Prop 3.16 every syndrome occurs | done | `IsBasis.exists_syndrome_eq`, `syndrome_surjective_iff` (`Syndrome.lean`) | |

Sections: 3.1–3.5 direct (3.1 through the nine-qubit stabilizer in `Codes/Quantum`, not
verified in detail).

## Chapter 4. Classical error correction

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 4.1 classical code | done | `ClassicalCode`, `Corrects` (`Classical/Code.lean`) | |
| Def 4.2 distance | done | `minDist`, `HasParams` (`Classical/Code.lean`) | |
| Prop 4.1 detect/correct/erasures from distance | done | `detectsErrors_iff`, `correctsErrors_iff`, `correctsErasures_iff` (`Classical/Code.lean`) | |
| Def 4.3 linear code | done | `LinearCode` (`Classical/Linear.lean`) | |
| Def 4.4 generator matrix | done | `ofGenerator`, `exists_generator` (`Classical/Linear.lean`) | |
| Prop 4.2 code is the row space | done | `mem_ofGenerator` (`Classical/Linear.lean`) | |
| Def 4.5 parity check matrix | done | `ofCheck`, `exists_check` (`Classical/Linear.lean`) | |
| Thm 4.3 dimensions of `G`, `H` | done | `card_eq_finrank_of_ofGenerator_eq`, `card_add_finrank_of_ofCheck_eq` (`Classical/Linear.lean`) | |
| Def 4.6 syndrome | done | `IsSyndromeDecoder` (`Classical/Decoding.lean`) | |
| Thm 4.4 syndromes distinguish correctable errors | done | `exists_isSyndromeDecoder_iff` (`Classical/Decoding.lean`) | not verified in detail |
| Prop 4.5 distance = minimum weight | done | `natCast_le_minDist_iff`, `exists_hammingNorm_eq_minDist` (`Classical/Linear.lean`) | |
| Thm 4.6 linear code corrects `ℰ` iff `e+f ∉ C` | done | `corrects_translations_iff` (`Classical/Linear.lean`) | |
| Def 4.8 Hamming code | done | `binaryHammingCode`, `binaryHammingCode_hasParams` (`Classical/HammingCode.lean`) | |
| Def 4.9 `R(1,m)` | done | `reedMuller` (`Classical/ReedMuller/Basic.lean`) | |
| Thm 4.7 `R(1,m)` parameters | done | `finrank_reedMuller_one`, `two_mul_hammingNorm_of_mem_reedMuller_one` (`ReedMuller/Basic.lean`) | |
| Def 4.10 `R(r,m)` | done | `reedMuller` | |
| Thm 4.8 `R(r,m)` parameters | done | `reedMuller_hasParams`, `minDist_reedMuller` (`ReedMuller/Distance.lean`) | |
| Claim 4.9 induction step | done | `two_mul_le_minDist_reedMuller_succ` (`ReedMuller/Distance.lean`) | |
| Def 4.11 dual code | done | `LinearCode.dual` (`Classical/Dual.lean`) | |
| Thm 4.10 punctured `R(1,m)` is the dual Hamming code | done | `restrict_span_coord_eq_dual_binaryHammingCode` (`ReedMuller/Distance.lean`) | |
| Thm 4.11 `R(r,m)^⊥ = R(m−r−1,m)` | done | `dual_reedMuller` (`ReedMuller/Distance.lean`) | |
| Cor 4.12 self-dual Reed–Muller codes | done | `isSelfDual_reedMuller`, `isWeaklySelfDual_reedMuller` | |
| Def 4.12 non-binary linear code | done | `LinearCode` over a field | |
| Thm 4.13 non-binary correction criterion | done | `corrects_translations_iff` (general field) | |
| Thm 4.14 `q`-ary Hamming codes | done | `exists_hasParams_hamming` (`Classical/HammingCode.lean`) | |
| Def 4.13 Reed–Solomon code | done | `reedSolomon` (`Classical/ReedSolomon.lean`) | |
| Thm 4.15 Reed–Solomon parameters, MDS | done | `reedSolomon_hasParams`, `isMDS_reedSolomon` | |
| Thm 4.16 Hamming bound | done | `hamming_bound`, `hamming_bound_entropy` (`Classical/Bounds.lean`) | |
| Lemma 4.17 entropy form of binomials | done | `choose_le_exp_binEntropy`, `exp_binEntropy_le_succ_mul_choose` (`ForMathlib/Combinatorics/BinomialEntropy.lean`) | |
| Def 4.14 perfect code | done | `IsPerfect` (`Classical/Bounds.lean`) | |
| Thm 4.18 Gilbert–Varshamov | done | `gilbert_varshamov`, `gilbert_varshamov_entropy` (`Classical/Bounds.lean`) | |
| Thm 4.19 Singleton bound | done | `singleton_bound` (`Classical/Singleton.lean`) | |
| Def 4.15 MDS code | done | `IsMDS` (`Classical/Singleton.lean`) | |
| Thm 4.20 dual of MDS is MDS | done | `IsMDS.dual`, `IsMDS.minDist_dual` (`Classical/Singleton.lean`) | |

Sections: 4.1–4.5 direct.

## Chapter 5. Quantum codes from classical codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 5.1 CSS code | done | `CSSCode` (`Stabilizer/CSS.lean`) | |
| Thm 5.1 CSS construction, `[[n, k₁+k₂−n, ≥ min(d₁,d₂)]]` | done | `CSSCode.ofDualLe`, `numLogical_ofDualLe`, `min_minDist_le_distance_ofDualLe` (`Stabilizer/CSS.lean`) | |
| Thm 5.2 additive GF(4) code → stabilizer code | done | `StabCode.ofAdditiveGF4`, `numLogical_ofAdditiveGF4_add`, `distGE_ofAdditiveGF4_iff`, `minDist_traceHermDual_le_distance` (`Stabilizer/GF4.lean`) | |
| Prop 5.3 Hermitian dual = trace-Hermitian dual | done | `traceHermDual_eq_hermitianDual` (`Stabilizer/GF4.lean`) | |
| Thm 5.4 quantum Hamming codes from GF(4) | done | `StabCode.exists_code`, `hasParams_code` (`Stabilizer/PrimePower.lean`) | `r ≥ 2` (for `r = 1` the parameters are meaningless) |

Sections: 5.1, 5.2 direct.

## Chapter 6. The Clifford group

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 6.1 Clifford group | done | `Clifford` (`Clifford/Matrix/Group.lean`) | |
| Def 6.2 Clifford group modulo phases | done | `PauliAut` (`Clifford/PauliAut.lean`), `Clifford` quotient (`Clifford/Matrix/Quotient.lean`) | not verified in detail |
| Thm 6.1 same conjugation action ⇒ equal up to phase | done | `exists_smul_eq_of_forall_conj_eq` (`Clifford/Matrix/Group.lean`) | |
| Proc 6.1 unitary from a homomorphism of `P_n` | done | `exists_unitary_of_hom` (`Clifford/Matrix/Quotient.lean`) | |
| Prop 6.2 `UPU† = ±P` ⇒ Pauli up to phase | done | `exists_smul_toMatrix_of_conj_eq_or_neg` (`Clifford/Matrix/Quotient.lean`) | |
| Thm 6.3 `C_n / (P_n·phases) ≅ Sp(2n, Z₂)` | done | `quotientEquivSymplectic`, `toSymplectic_surjective` (`Clifford/Matrix/Quotient.lean`) | |
| Proc 6.2 tableau update | done | `runCircuit`, `tableau_mul_xImg` (`Clifford/TableauSim.lean`, `Clifford/Tableau.lean`) | |
| Proc 6.3 stabilizer update | done | `StabFrame.map`, `map_codeSpace` (`Clifford/Frame.lean`, `Clifford/Matrix/Stabilizer.lean`) | |
| Prop 6.4 measurement of a non-normalizer Pauli | done | `two_mul_card_commute` (`Clifford/Frame.lean`) | |
| Cor 6.5 `|T′| = |T|` | done | `card_measureSubgroup`, `map_measProj_fixedSpace` | |
| Thm 6.6 stabilizer after measurement | done | `IsValid.stabilizer_measure`, `IsValid.measured` (`Clifford/Frame.lean`, `TableauSim.lean`) | |
| Proc 6.4 measurement simulation | done | `measStep`, `randUpdate`, `detProduct` (`Clifford/TableauSim.lean`) | |
| Thm 6.7 Gottesman–Knill | done | `gottesman_knill`, `gottesman_knill_zero` (`Clifford/TableauSim.lean`) | Adaptive circuits, `6n²m` bound |
| Thm 6.8 `H`, `S`, CNOT generate `C_n` | done | `exists_smul_mem_closure_gateSet` (`Clifford/Matrix/Generation.lean`), `exists_isHSCNOT_length_le` (`Clifford/Synthesis.lean`) | |
| Proc 6.5 synthesis | done | `Realizes`, `exists_eq_length_le` (`Clifford/Synthesis.lean`) | |
| Proc 6.6 standard encoding circuit | done | `stdEncoder`, `length_stdEncoder` (`Clifford/StandardEncoder.lean`) | |
| Thm 6.9 Clifford + any gate is dense | restricted | `dense_of_clifford_lt_unique` (one qubit), `dense_of_clifford_le_of_not_finiteModPhases`, `dense_of_clifford_le_of_ccz`, `dense_of_clifford_le_of_tof`, `dense_of_clifford_le_of_pauliRot` (`FT/Universality*.lean`) | Full statement only for `n = 1`. For `n ≥ 2` proved for groups infinite modulo phases and for specific extra gates (CCZ, Toffoli, Pauli rotations, on-site gates); the remaining case, maximality of `C_n` among groups finite modulo phases, is open (`theorem69_iff_cliffordMaximal` reduces Theorem 6.9 to it) |

Sections: 6.1–6.4 direct; 6.5 partial (Theorem 6.9 restricted).

## Chapter 7. Bounds on quantum codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 7.1 quantum Gilbert–Varshamov | done | `exists_distGE_of_gilbertVarshamov` (`Stabilizer/Bounds.lean`) | Asymptotic form (7.2) not checked |
| Thm 7.2 quantum Hamming bound (nondegenerate) | done | `QCode.hamming_bound` (`Quantum/Code/Bounds.lean`), qudit and stabilizer versions | General `((n,K,2t+1))_q` codes |
| Thm 7.3 quantum Singleton bound | done | `singleton_bound`, `singleton_bound_pow` (`Quantum/Code/Singleton.lean`) | Needs `K ≥ 2` (vacuous otherwise) |
| Lemma 7.4 `((n,q,d))_q` ⇒ `n ≥ 2(d−1)+1` | done | `two_mul_add_one_le_card_of_distGE` (`Quantum/Code/Singleton.lean`) | |
| Def 7.1 weight enumerator `A` | done | `weightCoeff`, `weightEnumerator` (`Quantum/Code/WeightEnumerator.lean`) | |
| Prop 7.5 `A` for stabilizer codes | done | `weightCoeff_codeSpace` (`Quantum/Code/LinearProgramming.lean`) | |
| Def 7.2 dual enumerator `B` | done | `dualWeightCoeff` (`WeightEnumerator.lean`) | |
| Prop 7.6 `B` for stabilizer codes | done | `dualWeightCoeff_codeSpace` (`LinearProgramming.lean`) | |
| Thm 7.7 `B_j ≥ A_j ≥ 0`, equality and distance | done | `csGap_nonneg`, `distGE_iff_weightCoeff_eq_dualWeightCoeff` (`WeightEnumerator.lean`) | not verified in detail |
| Def 7.3 pure code | done | `IsPure` (`WeightEnumerator.lean`) | |
| Thm 7.8 quantum MacWilliams identity | done | `macWilliams`, `macWilliams_enumerator` (`Quantum/Code/WeightEnumerator.lean`) | |
| Def 7.4 shadow enumerator | done | `shadowCoeff`, `shadowEnumerator` (`WeightEnumerator.lean`) | |
| Thm 7.9 shadow identity and positivity | done | `shadow_macWilliams`, `shadowCoeff_nonneg` (`WeightEnumerator.lean`) | |

Sections: 7.1–7.4 direct (7.4 including the worked LP refutation `not_hasParams_three_two_two`).

## Chapter 8. Qudit codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 8.1 qudit Pauli group (prime `p`) | done | `QuditPauli` (`Pauli/Qudit.lean`) | |
| Prop 8.1 `c(P,Q) = v_P ⊙ v_Q` | done | `QuditPauli.commute_iff` (`Pauli/Qudit.lean`) | |
| Def 8.2 GF(p²) form | done | `frobStar`, `altProd` (`Pauli/GaloisQudit.lean`) | |
| Thm 8.2 commutation via GF(p²) form | done | `commute_iff_frobStar_eq_zero` (`Pauli/GaloisQudit.lean`) | |
| Def 8.3 GF(q) Paulis | done | `FieldPauli`, `EvenFieldPauli` (`Pauli/Qudit.lean`) | |
| Thm 8.3 commutation via trace form | done | `commute_iff_traceStar_eq_zero` (`Pauli/GaloisQudit.lean`) | |
| Def 8.4 nice error basis | done | `NiceErrorBasis` (`Pauli/GaloisQudit.lean`) | |
| Prop 8.4 index group | done | `instGroupIndexGroup`, `mulIdx_assoc` (`Pauli/GaloisQudit.lean`) | not verified in detail |
| Def 8.5 index group | done | `IndexGroup` | |
| Def 8.6 GF(q) stabilizer | done | `FieldStabCode`, `EvenFieldStabCode` (`Stabilizer/PrimePower.lean`, `EvenField.lean`) | |
| Def 8.7 true GF(q) stabilizer | done | `IsTrue` (`PrimePower.lean`, `EvenField.lean`) | |
| Prop 8.5 `S(Q)` is a GF(q) stabilizer | done | `fieldPauliStabilizer_codeSpace` (`PrimePower.lean`) | not verified in detail |
| Thm 8.6 qudit stabilizer: dimension, distance | done | `finrank_codeSpace_of_isTrue`, `toMatrix_mem_detectable_iff`, `distance_codeSpace` (`PrimePower.lean`); `QuditStabCode` for `GF(p)` (`Stabilizer/Qudit.lean`) | |
| Thm 8.7 qudit CSS | done | `hasParams_codeSpace_ofCSS` (`PrimePower.lean`, `EvenField.lean`) | |
| Def 8.9 polynomial codes | done | `polynomialCode`, `lowVanishingCode` (`PrimePower.lean`) | |
| Thm 8.8 polynomial code parameters | done | `hasParams_codeSpace_polynomialCode`, `distance_polynomialCode` | |
| Def 8.10 qudit Clifford group | done | `BookClifford` (`Clifford/QuditGenerationAll.lean`) | |
| Thm 8.9 `F`, `B`, SUM generate `C_n(p)` | done | `BookClifford.closure_gateSet` (`Clifford/QuditGenerationAll.lean`) | Every prime `p` |

Sections: 8.1–8.4 direct (all four were "not found" in the old audit except 8.1).

## Chapter 9. Concatenated codes, convolutional codes, information theory

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 9.1 concatenated code | done | `QCode.concat`, `concatEncoder` (`Quantum/Code/Concatenation.lean`); `StabCode.concat` (`Stabilizer/Concatenation.lean`) | |
| Prop 9.1 distance `≥ d₁d₂` | done | `DistGE.concat`, `HasParams.concat` (`Quantum/Code/Concatenation.lean`) | |
| Def 9.2 iterated concatenation | done | `concatPower`, `distGE_range_concatPower` | |
| Proc 9.1 concatenated stabilizer | done | `isBasis_code25`, `distance_code25` (`Stabilizer/ConcatFiveQubit.lean`) | The `[[25,1,9]]` instance; the general procedure is `StabCode.concat` |
| Def 9.3 quantum convolutional code | done | `Convolutional.General.Encoder`, `Encoder.code` (`Stabilizer/ConvolutionalGeneral.lean`); `QConvCode` (`Stabilizer/Convolutional.lean`) | |
| Prop 9.2 commutation of shifted Paulis | done | `polyForm_eq_zero_iff`, `forall_commute_tailBiting_iff` (`Stabilizer/Convolutional.lean`) | |
| Alg 9.2 quantum Viterbi algorithm | done | `QConvCode.viterbiDecode`, `viterbiDecode_spec` (`Stabilizer/ConvolutionalDecoding.lean`), `decodeW_snd_le` (cost) | |
| Prop 9.3 convolutional distance bound | restricted | `Encoder.not_distGE_code`, `distance_code_le` (`Stabilizer/ConvolutionalGeneral.lean`) | Only for `j` large enough; the book's "all `j`" is false since `Q₁` is arbitrary (erratum recorded) |
| Def 9.4 catastrophic decoder | done | `Decoder.IsCatastrophic`, `QConvCode.IsCatastrophic` (`ConvolutionalDecoding.lean`) | Shown that no code is catastrophic in the book's literal sense |
| Def 9.5 coherent information | done | `coherentInfo` (`Quantum/Code/CoherentInfo.lean`) | |
| Def 9.6 coherent information of a channel | done | `channelCoherentInfo` | |
| Thm 9.4 quantum data processing | done | `channelCoherentInfo_le_coherentInfo`, `channelCoherentInfo_comp_le` | |
| Thm 9.5 recovery ⇔ `I_c = S(ρ_L)` | done | `KrausFamily.exists_recovery_iff_coherentInfo` (`CoherentInfo.lean`) | Reference at least as large as `L`, as in the book |

Sections: 9.1–9.3 direct (9.2 and 9.3 were "not found" in the old audit).

