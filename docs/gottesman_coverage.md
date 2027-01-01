# Coverage of Gottesman's book by FTQCLean

**Source.** D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, draft of
31 March 2026 (`References/Gottesman/QECCbook-2026.pdf`, 377 pages). The developed text is
Chapters 1–15 and 17 (75 top-level sections); Chapters 16, 18–21 and the appendices are section
titles only.

**Revision audited.** Branch `claude/funny-goodall-ih2cwq` at
`187416efbadc72b5a23f081c317a031438efc697` (contains `origin/main` at e99d287), working tree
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
| Def 1.8 independent channel | done | `ManyBody.prodFamily`, `map_pi_eq_piMap` (`Quantum/Channel/Diamond/DiamondNorm.lean`) | |
| Def 1.9 weight / `t`-qubit error | done | `KrausFamily.IsSiteErrors` (`Quantum/Channel/Noise.lean`), `ManyBody.weightAtMostOperators`† | |
| Def 1.10 `t`-qubit erasure | done | `KrausFamily.IsErasures` (`Quantum/Channel/Noise.lean`) | |
| Thm 1.1 independent channel ≈ `t`-qubit error map | done | `theorem_1_1`, `theorem_1_1_of_succ_le`† (`Quantum/Channel/Diamond/IndependentNoiseBook.lean`) | The printed statement, constants `5` and `(4e+2)ε`, by another argument; the construction of the book's proof gives the weaker bound of `exists_siteErrors_approx_choose_of_card_le`† (`Quantum/Channel/Diamond/IndependentNoise.lean`), and the module records gaps in the book's proof (eqs. (1.60), (1.63), (1.65)) |
| Lemma 1.2 binomial tail bounds | done | `binomial_tail_le`, `sum_choose_mul_pow_le` (`ForMathlib/Combinatorics/BinomialTail.lean`, `Quantum/Channel/Diamond/DiamondBounds.lean`) | |
| Lemma 1.3 Kraus form near the identity | done | `lemma_1_3`, sharper `exists_kraus_near_id` (`Quantum/Channel/Diamond/IndependentNoise.lean`) | |

Sections: 1.1 direct; 1.2 direct; 1.3 partial (Theorem 1.1 only with a weaker constant);
1.4 (no numbered items: errors during computation, location noise) direct through
`FT/Location`, `FT/Noise/Models/LocalStochastic.lean`, `FT/Noise/Models/BasicModel.lean`.

## Chapter 2. Basics of quantum error correction

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 2.1 no-cloning | done | `no_cloning`, `no_cloning_linear` (`Quantum/Channel/Capacity/NoCloning.lean`) | |
| Def 2.1 QECC `(U, ℰ)` | done | `IsQECCWith`, `IsQECC` (`Quantum/Channel/Recovery/Correction.lean`) | |
| Prop 2.2 constants independent of the codeword | done | `isQECCWith_iff_forall_exists_scalar`, `IsQECCWith.exists_const` (`Quantum/Channel/Recovery/Correction.lean`) | |
| Prop 2.3 encoders with the same image | done | `isQECC_congr_range`, `exists_unitary_eq_mul` (`Correction.lean`, `Quantum/Code/Encoder.lean`) | |
| Thm 2.4 linearity of correction | done | `IsQECCWith.span`, `isQECCWith_span_iff`, `QCode.corrects_span_iff` | |
| Cor 2.5 weight-`t` Paulis suffice | done | `IsQECCWith.of_subset_span`, `corrects_siteErrors_iff_pauli` (`Stabilizer/Hilbert/PauliBridge.lean`) | |
| Thm 2.6 independent noise is corrected | done | `diamondNorm_logical_sub_id_le` (`Quantum/Channel/Diamond/IndependentNoise.lean`) | Non-strict inequalities; corrects the book's eq. (2.53) |
| Thm 2.7 QECC conditions | done | `isQECC_iff_corrects`, `Encoder.isQECC_iff` (`Quantum/Channel/Recovery/CodeRecovery.lean`) | |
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
`Codes/Quantum/Small/Repetition.lean` and `Codes/Quantum/Small/ShorStates.lean`; not verified in detail).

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
| Prop 3.13 syndrome and success probabilities | done | `sum_synProb`, `succProb_eq_sum_synSuccProb`, `succProb_le_of_isMaxLikelihood` (`Stabilizer/Decoding/MLDecoding.lean`) | not verified in detail |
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
| Def 4.13 Reed–Solomon code | done | `reedSolomon` (`Classical/Algebraic/ReedSolomon.lean`) | |
| Thm 4.15 Reed–Solomon parameters, MDS | done | `reedSolomon_hasParams`, `isMDS_reedSolomon` | |
| Thm 4.16 Hamming bound | done | `hamming_bound`, `hamming_bound_entropy` (`Classical/Bounds/HammingAndGilbertVarshamov.lean`) | |
| Lemma 4.17 entropy form of binomials | done | `choose_le_exp_binEntropy`, `exp_binEntropy_le_succ_mul_choose` (`ForMathlib/Combinatorics/BinomialEntropy.lean`) | |
| Def 4.14 perfect code | done | `IsPerfect` (`Classical/Bounds/HammingAndGilbertVarshamov.lean`) | |
| Thm 4.18 Gilbert–Varshamov | done | `gilbert_varshamov`, `gilbert_varshamov_entropy` (`Classical/Bounds/HammingAndGilbertVarshamov.lean`) | |
| Thm 4.19 Singleton bound | done | `singleton_bound` (`Classical/Bounds/Singleton.lean`) | |
| Def 4.15 MDS code | done | `IsMDS` (`Classical/Bounds/Singleton.lean`) | |
| Thm 4.20 dual of MDS is MDS | done | `IsMDS.dual`, `IsMDS.minDist_dual` (`Classical/Bounds/Singleton.lean`) | |

Sections: 4.1–4.5 direct.

## Chapter 5. Quantum codes from classical codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 5.1 CSS code | done | `CSSCode` (`Stabilizer/CSS.lean`) | |
| Thm 5.1 CSS construction, `[[n, k₁+k₂−n, ≥ min(d₁,d₂)]]` | done | `CSSCode.ofDualLe`, `numLogical_ofDualLe`, `min_minDist_le_distance_ofDualLe` (`Stabilizer/CSS.lean`) | |
| Thm 5.2 additive GF(4) code → stabilizer code | done | `StabCode.ofAdditiveGF4`, `numLogical_ofAdditiveGF4_add`, `distGE_ofAdditiveGF4_iff`, `minDist_traceHermDual_le_distance` (`Stabilizer/Qudit/GF4.lean`) | |
| Prop 5.3 Hermitian dual = trace-Hermitian dual | done | `traceHermDual_eq_hermitianDual` (`Stabilizer/Qudit/GF4.lean`) | |
| Thm 5.4 quantum Hamming codes from GF(4) | done | `StabCode.exists_code`, `hasParams_code` (`Stabilizer/Qudit/PrimePower.lean`) | `r ≥ 2` (for `r = 1` the parameters are meaningless) |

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
| Thm 6.9 Clifford + any gate is dense | restricted | `dense_of_clifford_lt_unique`† (one qubit), `dense_of_clifford_le_of_not_finiteModPhases`, `dense_of_clifford_le_of_ccz`, `dense_of_clifford_le_of_tof`, `dense_of_clifford_le_of_pauliRot` (`FT/Universality*.lean`) | Full statement only for `n = 1`. For `n ≥ 2` proved for groups infinite modulo phases and for specific extra gates (CCZ, Toffoli, Pauli rotations, on-site gates); the remaining case, maximality of `C_n` among groups finite modulo phases, is open (`theorem69_iff_cliffordMaximal` reduces Theorem 6.9 to it) |

Sections: 6.1–6.4 direct; 6.5 partial (Theorem 6.9 restricted).

## Chapter 7. Bounds on quantum codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 7.1 quantum Gilbert–Varshamov | done | `exists_distGE_of_gilbertVarshamov` (`Stabilizer/Bounds/Counting.lean`) | Asymptotic form (7.2) not checked |
| Thm 7.2 quantum Hamming bound (nondegenerate) | done | `QCode.hamming_bound` (`Quantum/Code/Bounds.lean`), qudit and stabilizer versions | General `((n,K,2t+1))_q` codes |
| Thm 7.3 quantum Singleton bound | done | `singleton_bound`, `singleton_bound_pow` (`Quantum/Code/Enumerators/Singleton.lean`) | Needs `K ≥ 2` (vacuous otherwise) |
| Lemma 7.4 `((n,q,d))_q` ⇒ `n ≥ 2(d−1)+1` | done | `two_mul_add_one_le_card_of_distGE` (`Quantum/Code/Enumerators/Singleton.lean`) | |
| Def 7.1 weight enumerator `A` | done | `weightCoeff`, `weightEnumerator` (`Quantum/Code/Enumerators/WeightEnumerator.lean`) | |
| Prop 7.5 `A` for stabilizer codes | done | `weightCoeff_codeSpace` (`Quantum/Code/Enumerators/LinearProgramming.lean`) | |
| Def 7.2 dual enumerator `B` | done | `dualWeightCoeff` (`WeightEnumerator.lean`) | |
| Prop 7.6 `B` for stabilizer codes | done | `dualWeightCoeff_codeSpace` (`LinearProgramming.lean`) | |
| Thm 7.7 `B_j ≥ A_j ≥ 0`, equality and distance | done | `csGap_nonneg`, `distGE_iff_weightCoeff_eq_dualWeightCoeff` (`WeightEnumerator.lean`) | not verified in detail |
| Def 7.3 pure code | done | `IsPure` (`WeightEnumerator.lean`) | |
| Thm 7.8 quantum MacWilliams identity | done | `macWilliams`, `macWilliams_enumerator` (`Quantum/Code/Enumerators/WeightEnumerator.lean`) | |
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
| Def 8.6 GF(q) stabilizer | done | `FieldStabCode`, `EvenFieldStabCode` (`Stabilizer/Qudit/PrimePower.lean`, `EvenField.lean`) | |
| Def 8.7 true GF(q) stabilizer | done | `IsTrue` (`PrimePower.lean`, `EvenField.lean`) | |
| Prop 8.5 `S(Q)` is a GF(q) stabilizer | done | `fieldPauliStabilizer_codeSpace` (`PrimePower.lean`) | not verified in detail |
| Thm 8.6 qudit stabilizer: dimension, distance | done | `finrank_codeSpace_of_isTrue`, `toMatrix_mem_detectable_iff`, `distance_codeSpace` (`PrimePower.lean`); `QuditStabCode` for `GF(p)` (`Stabilizer/Qudit/Prime.lean`) | |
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
| Proc 9.1 concatenated stabilizer | done | `isBasis_code25`, `distance_code25` (`Stabilizer/Concatenation/FiveQubit.lean`) | The `[[25,1,9]]` instance; the general procedure is `StabCode.concat` |
| Def 9.3 quantum convolutional code | done | `Convolutional.General.Encoder`, `Encoder.code` (`Stabilizer/Convolutional/General.lean`); `QConvCode` (`Stabilizer/Convolutional.lean`) | |
| Prop 9.2 commutation of shifted Paulis | done | `polyForm_eq_zero_iff`, `forall_commute_tailBiting_iff` (`Stabilizer/Convolutional.lean`) | |
| Alg 9.2 quantum Viterbi algorithm | done | `QConvCode.viterbiDecode`, `viterbiDecode_spec` (`Stabilizer/Convolutional/Decoding.lean`), `decodeW_snd_le` (cost) | |
| Prop 9.3 convolutional distance bound | restricted | `Encoder.not_distGE_code`, `distance_code_le` (`Stabilizer/Convolutional/General.lean`) | Only for `j` large enough; the book's "all `j`" is false since `Q₁` is arbitrary (erratum recorded) |
| Def 9.4 catastrophic decoder | done | `Decoder.IsCatastrophic`, `QConvCode.IsCatastrophic` (`Stabilizer/Convolutional/Decoding.lean`) | Shown that no code is catastrophic in the book's literal sense |
| Def 9.5 coherent information | done | `coherentInfo` (`Quantum/Code/CoherentInfo.lean`) | |
| Def 9.6 coherent information of a channel | done | `channelCoherentInfo` | |
| Thm 9.4 quantum data processing | done | `channelCoherentInfo_le_coherentInfo`, `channelCoherentInfo_comp_le` | |
| Thm 9.5 recovery ⇔ `I_c = S(ρ_L)` | done | `KrausFamily.exists_recovery_iff_coherentInfo` (`CoherentInfo.lean`) | Reference at least as large as `L`, as in the book |

Sections: 9.1–9.3 direct (9.2 and 9.3 were "not found" in the old audit).


## Chapter 10. The basic framework of fault tolerance

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 10.1 locations, circuits | done | `LocKind`, `Kind`, `CircuitLayout` (`FT/Location`) | |
| Def 10.2 noisy circuit, fault paths | done | `NoisyCircuit`, `faultWeight`, `map_mixture_eq_sum_faultWeight` | |
| Def 10.3 basic (independent) noise model | done | `basicFaultWeight` (`FT/Noise/Models/BasicModel.lean`) | |
| Def 10.4 transversal gadget | done | `transversal1` and variants | |
| Def 10.5 fault-tolerant protocol | done | `QCode.FTProtocol` (`FT/Gadget/StabilizerCode/Protocol.lean`), `PauliFrame.FTProtocol` | |
| Def 10.6 simulation | done | `CircuitLayout`, `Sim` | |
| Defs 10.7–10.18 filters, ideal decoder, GPP/GCP, PPP/PCP, MPP/MCP, ECRP/ECCP | done | `filterSpace`, `IdealDecoder`, `IsFTGate`, `IsFTPrep`, `IsFTMeas`, `IsFTEC` (`FT/Gadget/StabilizerCode/Gadgets.lean`) | Stated for every QECC on qudits |
| Thm 10.1 linearity in the fault | done | `LocGadget.eval_update_linearComb` (`FT/Gadget/Hilbert/Lift.lean`), `Satisfies.of_span` (`FT/Noise/Location/FaultExpansion.lean`) | |
| Cor 10.2 Pauli faults suffice | done | `LocGadget.mem_of_forall_pauli`, `krausOp_mem_of_forall_pauli`, `isFTGate_of_forall_pauli` and the analogues for the other gadget types | |
| Thm 10.3 persistent environment | done | `PersistentEnv.SeqGadget.envBlock_mem_of_forall_pauli`, `partialTraceRight_mulVec_mem_of_forall_pauli` (`FT/Gadget/PersistentEnvironment.lean`) | Book eqs. (10.28) and (10.31) are false as printed; counterexample and corrected argument in the file |
| Thm 10.4 threshold theorem, basic model | restricted | `steane_toleratesRate` (`FT/Tower/Codes/Steane/Threshold.lean`, `p < 1/183921`); `towerQ_born_toleratesRate`, `towerQ_born_statDist_le` (`FT/Tower/CSS/Circuits/QuantumTower.lean`, `p_th = 1/327645`); `CircuitLayout.exists_level_statDist_le_and_overheads_le` (`FT/Threshold/SpaceTimeOverhead.lean`) | Unconditional only for non-adaptive Clifford (CSS-tower) circuits under adversarial local stochastic Pauli noise, `t = 1`. For universal circuits only conditional forms: `HilbertStrip.StripSim.toleratesRate_tower` (`FT/ExRec/Hilbert/LevelReduction.lean`, assumes good-exRec correctness at every level, one block) and `toleratesRate_of_lt_thresholdRate` (`FT/Gadget/GenericThreshold.lean`). Polylog overhead unconditional for the classical repetition tower (`FT/Tower/BitThreshold`), conditional otherwise |

Sections: 10.1 direct; 10.2 direct; 10.3 partial (Theorem 10.4 restricted); 10.4 (methods of
computing the threshold and overhead, no numbered items) direct through
`FT/Threshold/ThresholdValue.lean`, `FT/Threshold/SpaceTimeOverhead.lean` and `FT/Counting`.

## Chapter 11. Transversal gates

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 11.1 transversal operation | done | `transversalOp` (`FT/Gadget/StabilizerCode/MultiBlock.lean`) | |
| Prop 11.1 transversal gates are fault tolerant | done | `transversal_isFTBlockGate` | Every code |
| Prop 11.2 composition of FT gadgets | done | `IsFTGate.comp`, `DecodeCorrectWith.comp` | |
| Thm 11.3 logical action ⇔ normalizer | done | `map_codeSpace_eq_iff` (`FT/Transversal/LogicalClifford.lean`) | |
| Cor 11.4 checking on generators | done | `mapAut_eq_of_forall_apply_mem` | One inclusion suffices; the generator form is immediate, not stated separately |
| Thm 11.5 transversal CNOT ⇔ CSS | done | `mapAut_transversalCNOT_blockPower_iff`, `map_codeSpace_transversalCNOT_iff` (`FT/Gadget/PermutationCat/Gadgets.lean`), `CSSCode.map_codeSpace_transversalCNOT` (`FT/Transversal/CSSGates.lean`) | |
| Thm 11.6 transversal measurement for CSS codes | done | `CSSCode.transversalZ_isFTMeas`, `transversalZ_hilbert_isMCPH` | |
| Thm 11.7 Eastin–Knill | done | `EastinKnill.finite_logicalQuotient`, `not_dense_logicalAction` (`FT/Transversal/Limits/EastinKnill.lean`) | Distance `≥ 2`, `K ≥ 2` as in the book; finiteness of the quotient is stronger than discreteness |

Sections: 11.1–11.5 direct (11.3 via `Codes/Quantum/Transversal/SteaneClifford.lean`; 11.5 via
`Codes/Quantum/Transversal/Cliffords.lean`, `Codes/Quantum/Transversal/ReedMuller.lean`).

## Chapter 12. Fault-tolerant error correction and measurement

All items hold for every stabilizer (resp. CSS) code and every `t`, both in the Pauli-frame model
and in Hilbert space with arbitrary CP faults.

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 12.1 FT Pauli measurement by repeated cat-state measurement | done | `catRepeatedMeas_isMCP`; `catRepeatedMeas_hilbert_isMCPH`, `catRepeatedMeas_knill_hilbert_isMCPH` (`FT/Gadget/Hilbert/CatMeasurement.lean`) | |
| Lemma 12.2 cat-state measurement circuit | done | `catMeasCircuit_hilbert` | |
| Thm 12.3 Shor error correction | done | `shorEC_isFTEC` (`FT/Gadget/FTErrorCorrection.lean`, `(t+1)²` rounds); `shorCircuit_hilbert_isFTECH`, `exists_shorCircuit_hilbert_isFTECH` (`FT/Gadget/Hilbert/ShorEC.lean`) | |
| Claim 12.4 | done | `roundTraj_spec`, `stepGadget_realizes` | |
| Thm 12.5 Steane error correction and measurement | done | `steaneEC_isFTEC`, `steaneMeas_isNDMCP`, `steaneMeas_isMPP`; `steaneCircuit_hilbert_isFTECH`, `exists_steaneMeasCircuit_hilbert` | Ancilla preparation is an abstract PPP+PCP gadget, as in the book |
| Thm 12.6 Knill error correction and measurement | done | `knillEC_isFTEC`, `knillMeas_isMCP`; `knillCircuit_hilbert_isFTECH`, `knillMeasCircuit_hilbert_isMCPH` | |

Sections: 12.1–12.5 direct (12.5 through `FT/Threshold/OverheadBookkeeping.lean` and
`FT/Gadget/PauliFrameTracking.lean`). 12.2–12.4 were "not found" in the old audit.

## Chapter 13. Fault-tolerant gates and universality

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 13.1 FT preparation of stabilizer states | done | `shorPrep_isPPP`, `shorPrep_isPCP` (`FT/Gadget/FTPreparation.lean`); `exists_shorCircuit_hilbert_isPrep` | |
| Protocol 13.1 gate teleportation | done | `gate_teleportation`, `hierarchy_gate_teleportation` (`FT/Gadget/Teleportation/HierarchyTeleportation.lean`) | |
| Def 13.1 Clifford hierarchy | done | `Clifford/HierarchyLevels.lean`, `teleportCorr_mem_hierarchy` | |
| Thm 13.2 FT Clifford gates by teleportation | restricted | `cliffordGadget_isFTGate`, `cliffordTeleport_isFTGate`, `blockCliffordGadget_isFTGate` | Pauli-frame model only; no Hilbert-space teleportation gadget |
| Thm 13.3 universal FT gate set | restricted | `PauliFrame.exists_ftProtocol` (`FT/Gadget/FTProtocol.lean`) | Frame model; the `T` gadget is split into its frame part (`magicTeleport`) and an exact logical identity. No Hilbert-space non-Clifford gadget (`FT/Gadget/StabilizerCode/Protocol.lean`, "Left out") |
| Prop 13.4 | done | `Clifford.conj_mem_hierarchy_of_mem_clifford`, `exists_eq_smul_of_mem_conjFixedSpace` | |
| Lemma 13.5 Clifford-eigenstate preparation by measurement | restricted | `FT/Gadget/CliffordMeasurement/CatMeasurement.lean`, `magic_preparation_deterministic`, `magicBell_*`, `verMagic` | Fault-tolerant gadget only for the `T` magic Bell state in the frame model; the general statement is unencoded. Erratum recorded (the Clifford group is not finite) |
| Protocols 13.2–13.5 distillation | done | `Codes/Quantum/Distillation/Hilbert.lean` (`protocol132`, `protocol133`), `FT/Magic/Distillation/EncodedDistillation.lean`, `FT/Magic/Distillation/EncodedDistillationGadgets.lean` (`protocol134`), `Codes/Quantum/Distillation.lean` (`protocol135Output`, `err5`) | not verified in detail |
| Thm 13.6 twirling to the diagonal | done | `IsSpectralFamily.twirlList_eq_pinch` (`Codes/Quantum/Distillation/MagicTwirl.lean`) | |

Sections: 13.1 direct; 13.2 partial; 13.3 direct (`compressed_teleportation`); 13.4 partial
(was "not found" in the old audit); 13.5 direct.

## Chapter 14. The threshold theorem

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Def 14.1 adversarial local stochastic noise | done | `AdvNoise` (`FT/Threshold/Noise/NoisyCircuit.lean`), `IsLocalStochastic` | |
| Defs 14.2–14.8 exRecs, truncation, good/bad, correctness, malignant/benign, \*-decoder | done | `GateGadget.exRec`, `truncExRec` (`FT/ExRec/Generic.lean`), `countBad` (`FT/ExRec/BadRectangles.lean`), `ExRecCorrect`, `TruncCorrect`, `Malignant`, `Benign`, `starCorrect` (`FT/Threshold/Reduction/StarCorrect.lean`) | |
| Thm 14.1 good exRecs are correct | done | `exRecCorrect_of_good`, `truncCorrect_of_good`; Hilbert `exRec_rectCorrect_of_good` (`FT/ExRec/Hilbert/Correct.lean`), `PersistentEnv.envExRec_correct_of_card_le` | Hilbert version for gadgets realizing frame gadgets (Clifford), not for a Hilbert `T` gadget |
| Thm 14.2 simulation with a bad exRec | restricted | `flip_eq_zero_of_good` (`FT/ExRec/Simulation.lean`, `MultiBlockSimulation.lean`); Hilbert one-block `Realization.out_eq_ideal` | Frame model; Hilbert form for one block only |
| Prop 14.3, Cor 14.4 \*-decoder purification | done | `exRec_exists_starIsometry_of_good` (`FT/ExRec/StarPurification.lean`), `exRec_mem_correctOn_of_good` | |
| Proc 14.1 level reduction | restricted | `exists_logFlip_eq`, `reduce_rate`; `FT/Tower/Gadgets/Reduction.lean` | Frame model, located one-block protocols with deterministic outcomes (`IsDeterministic`), and concatenated Clifford circuits |
| Lemma 14.5 | restricted | as Procedure 14.1; Hilbert `simReal_out` | As above; the Hilbert version is one block and conditional on good-exRec correctness |
| Thm 14.6 level reduction for noise | restricted | `reduce_rate`, `exists_reduced_noise` | As above |
| Defs 14.9, 14.10 concatenated protocol, threshold | done | `tower`, `towerQ`; `ProtocolFamily`, `threshold`, `codeThreshold` (`FT/Threshold/ThresholdValue.lean`) | |
| Thm 14.7 threshold theorem | conditional | `MalignantEnumerator.toleratesRate_of_lt_fixedThreshold` (`FT/Threshold/EnumeratorFixedPoint.lean`) | Takes the level reductions as hypotheses; discharged unconditionally only for the Steane and CSS towers of Clifford circuits and the classical bit tower. Book remark corrected (the fixed point lies in `(0,1]`) |

Sections: 14.1–14.3 direct; 14.4 partial (Theorem 14.2); 14.5 direct (`FT/Gadget/MalignantCounts.lean`
for 14.5.2–14.5.3, `FT/Threshold/ThresholdValue.lean` for eq. (14.32), `FT/Tower/CSS/Circuits/Steane.lean`);
14.6 partial; 14.7 partial.

## Chapter 15. Other assumptions

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Thm 15.1 Solovay–Kitaev | done | `solovayKitaev_su2`, `IsNet.solovayKitaev_polylog`, `solovayKitaev_cliffordT` (`FT/Synthesis/SolovayKitaev/Theorem.lean`, `FT/SolovayKitaev/*`) | Proof for `SU(2)`; the recursion is stated for `SU(n)` given balanced commutators (`HasBalancedCommutators`), proved only for `n = 2`. Running time in `FT/Synthesis/SolovayKitaev/RunningTime.lean` |
| Thm 15.2 optimal `O(log 1/δ)` Clifford+T synthesis | missing | lower bound only: `IsNet.log_inv_le` (`FT/Synthesis/SolovayKitaev/LowerBound.lean`) | The upper bound (exact synthesis over `ℤ[1/√2, i]`) and the `polylog(1/δ)` classical running time are not formalized (`FT/Synthesis/Compiling/Budget.lean` states this) |
| Prop 15.3 nearest-neighbour circuits | done | `NearestNeighbor.length_compile_le`, `NearestNeighbor.locations_compile_le` (`FT/Noise/Architecture.lean`) | On a line; fault-tolerant strip and grid layouts as location refinements in `FT/Noise/Architecture/LocalArchitecture.lean` |
| Thm 15.4 no fresh ancillas | done | `FT/Noise/FreshAncillas/FreshAncilla.lean` | Proof in Hilbert–Schmidt norm instead of entropy; conclusion (approach to the maximally mixed state, exponentially) as in the book |
| Def 15.1 composed fault paths | done | level maps in `FT/Tower/Coherent.lean` | |
| Def 15.2 non-Markovian error model | restricted | `CoherentTower.CoherentNoise` (`FT/Tower/Coherent.lean`), `FT/Hamiltonian/NonMarkovian/Model.lean` | Discrete time steps; the Hamiltonian model enters through step operators `exp(-iδH)` with `δ` fixed |
| Thm 15.5 non-Markovian threshold | restricted | `NonMarkovianLevel.norm_bad_le_tower`, `exists_level_tower_lt` (`FT/Hamiltonian/NonMarkovian/LevelReduction.lean`); `CoherentTower.statDist_tower_le`, `exists_level_wrongProb_le`, `exists_level_polylog_seven` (`FT/Tower/Coherent.lean`) | Unconditional (with polylog overhead) only for concatenated repetition-code bit circuits; for a general protocol the per-level reduction is a hypothesis (`hstep`), discharged for one level of a one-block circuit (`exists_strip_threshold`) |
| Lemma 15.6 fault-path expansion | restricted | `FT/Hamiltonian/NonMarkovian.lean`; `CoherentTower.suppBy_prod_reverse`, `CoherentNoise.suppBy_pathOp` | Exact at every step size; the limit `δ → 0` and the Trotter formula (15.43) are not formalized |
| Lemma 15.7 | restricted | `StripCoherent.norm_sum_superset_bad_le`, `PauliFrame.LocatedProtocol.nonMarkovian_levelReduction` (`FT/Hamiltonian/NonMarkovian/LevelReduction.lean`); `norm_sum_superset_ubad_le` (`Coherent.lean`) | One-block located protocols and multi-block bit circuits. Erratum: eq. (15.72) fails with truncation (`NonMarkovianLevel.badness_not_local`); the repaired rate carries an extra factor `ρ(1+2ρ) ≤ 5` |
| Claim 15.8 inclusion–exclusion | done | `AmplitudeRep.hasRep_indicator`, `AmplitudeRep.norm_sum_smul_le` | |

Sections: 15.1 partial (Theorem 15.2 missing); 15.2 direct (`Architecture.lean`,
`LocalArchitecture.lean`, `SelfSimilarLayout.lean`); 15.3 direct (`FreshAncilla.lean`,
`FT/MeasurementFree/*`, including a measurement-free level reduction for the Steane code,
`mfProtocol_levelReduces`); 15.4 direct (`FreshAncilla.lean`, `EntropyFresh.lean`,
`NonUnitalCooling.lean`); 15.5 direct (`Synchronization.lean`, `WaitingAncillas.lean`,
`FT/Gadget/AncillaFactory.lean` for pipelining); 15.6 direct (leakage-reduction units, `Leakage.*` in
`NoiseModels.lean`); 15.7 direct (`BiasGadgets.lean`, `PhaseCodeGadgets.lean`,
`PhaseCodeThreshold.lean`, every `t`); 15.8 partial (Theorem 15.5 and Lemmas 15.6–15.7
restricted). 15.1 and 15.4–15.7 were "not found" in the old audit.

## Chapter 17. Topological codes

| Item | Status | Lean declaration (file) | Restriction or gap |
|---|---|---|---|
| Prop 17.1 products of plaquettes are closed loops | done | `Toric.mem_dual_xStabilizers_iff`, `homologous_loops` (`Codes/Quantum/Toric/Geometry.lean`) | Stated as the cycle/boundary characterization over `F₂` |
| Prop 17.2 closed loops are in the normalizer | done | same file; `ToricLattice.distance_toricLatticeCode` (`Codes/Quantum/Toric/Lattice.lean`, distance `L`) | |
| Def 17.1 cycle | done | `ToricLattice` (`IsCycle`), `Codes/Quantum/Toric/Geometry.lean` | |
| Def 17.2 surface code of a cellulated surface | done | `Codes/Quantum/Surface/ClosedCodes.lean` (rotation systems; `k = 2g`), `Codes/Quantum/Surface/BoundedCodes.lean` | |
| Defs 17.3–17.6 graph, planted tree, augmenting path, blossom | done | `PlantedTree` (`Binary/Matching/Blossom/EdmondsMatching.lean`), `Binary/Matching/Blossom/Structure.lean`, `Binary/Matching/Blossom/Algorithm.lean` | |
| Algorithm 17.6 Edmonds | done | `Blossom.algorithm_correct` (`Binary/Matching/Blossom/Termination.lean`), with Subroutines 17.1–17.5 and the dual certificate `Edmonds.isMaxWeight_of_slack` | |
| Protocol 17.7 magic-state growth | done | `LatticeSurgery.protocol_17_7`, `grow_by_merge` (`FT/Surface/LatticeSurgery/XX.lean`) | |

Sections: 17.1 direct (`ToricLattice`, `Planar`, `PlanarHoles`, `Rotated`, `Codes/Quantum/Surface/ClosedCodes.lean`);
17.2 direct (Edmonds, `ToricMatching*`, `ToricSpacetime*`, `FT/Surface/FowlerCircuit/FowlerThreshold.lean`); 17.3 direct
(`FT/LatticeSurgery*.lean`, `FT/Surface/Universal/Computation.lean`, `FT/Surface/Factory.lean`). The §17.3.5
threshold for a whole Clifford+T surface-code computation (`FT/Surface/Factory.lean`) carries one
semantic hypothesis, `IsFactorySlot`†: a distillation round whose Clifford gadgets all succeed acts
as the ideal round.

---

## Summary by chapter

| Chapter | Sections | direct | partial | not found | Items | done | restricted | conditional | missing |
|---|---|---|---|---|---|---|---|---|---|
| 1 | 4 | 3 | 1 | 0 | 13 | 12 | 1 | 0 | 0 |
| 2 | 6 | 6 | 0 | 0 | 20 | 20 | 0 | 0 | 0 |
| 3 | 5 | 5 | 0 | 0 | 28 | 28 | 0 | 0 | 0 |
| 4 | 5 | 5 | 0 | 0 | 34 | 34 | 0 | 0 | 0 |
| 5 | 2 | 2 | 0 | 0 | 5 | 5 | 0 | 0 | 0 |
| 6 | 5 | 4 | 1 | 0 | 16 | 15 | 1 | 0 | 0 |
| 7 | 4 | 4 | 0 | 0 | 13 | 13 | 0 | 0 | 0 |
| 8 | 4 | 4 | 0 | 0 | 18 | 18 | 0 | 0 | 0 |
| 9 | 3 | 3 | 0 | 0 | 13 | 12 | 1 | 0 | 0 |
| 10 | 4 | 3 | 1 | 0 | 22 | 21 | 1 | 0 | 0 |
| 11 | 5 | 5 | 0 | 0 | 8 | 8 | 0 | 0 | 0 |
| 12 | 5 | 5 | 0 | 0 | 6 | 6 | 0 | 0 | 0 |
| 13 | 5 | 3 | 2 | 0 | 13 | 10 | 3 | 0 | 0 |
| 14 | 7 | 4 | 3 | 0 | 18 | 13 | 4 | 1 | 0 |
| 15 | 8 | 6 | 2 | 0 | 10 | 5 | 4 | 0 | 1 |
| 17 | 3 | 3 | 0 | 0 | 10 | 10 | 0 | 0 | 0 |
| **Total** | **75** | **65** | **10** | **0** | **247** | **230** | **15** | **1** | **1** |

Grouped rows (e.g. "Defs 10.7–10.18") count every item in the range. Compared with the old audit
(33 direct, 28 partial, 14 not found), all 14 "not found" sections now have Lean content: 8.2–8.4,
9.2, 9.3, 12.2–12.4 and 15.1, 15.4–15.7 are direct, 13.4 is partial.

## Remaining gaps, ranked

1. **Threshold theorem for universal circuits (Thm 10.4, Thm 14.7).** Unconditional only for
   Clifford/CSS towers (and the classical bit tower). The universal version takes good-exRec
   correctness or level reductions at every level as hypotheses.
2. **Hilbert-space non-Clifford gadget (Thm 13.3, and Thm 14.1 for `T`).** The `T` gadget exists
   only in the frame model plus an exact logical identity; there is no Hilbert-space `T` exRec,
   so Cor 10.2 cannot be applied to it.
3. **Multi-block level reduction in Hilbert space (Thm 14.2, Proc 14.1, Lemma 14.5, Thm 14.6).**
   Frame model for multi-block circuits; Hilbert form for one block, conditional.
4. **Non-Markovian threshold for general protocols (Thm 15.5, Lemma 15.7).** Unconditional only
   for repetition-code bit circuits; the general tower takes `hstep` as a hypothesis.
5. **Theorem 15.2** (optimal `O(log 1/δ)` Clifford+T synthesis, exact synthesis over
   `ℤ[1/√2, i]`): missing; only the matching lower bound is proved.
6. **Clifford teleportation in Hilbert space (Thm 13.2)** and the general **Lemma 13.5**
   (only the `T` magic Bell state is encoded).
7. **Theorem 6.9 for `n ≥ 2`** (maximality of the Clifford group in the unitary group modulo
   phases): only `n = 1`, groups infinite modulo phases, and specific gates.
8. **Continuous-time limit of Lemma 15.6 / Def 15.2** (`δ → 0`, Trotter formula (15.43)).
9. **Theorem 1.1 constant**: proved with a weaker constant and a stronger smallness hypothesis
   than printed (book proof gaps recorded).
10. **Solovay–Kitaev for `SU(d)`, `d > 2` (Thm 15.1)**: the balanced-commutator step is proved
    only for `SU(2)`; also the §17.3.5 surface-code threshold assumes `IsFactorySlot`† (ideal
    action of a successful distillation round).

Not gaps: Prop 9.3 and Lemma 15.7 differ from the printed statements because the printed
statements are false; the corrected forms are proved.

## Chapters 16 and 18–21

These chapters are titles only in the 2026 draft. The library covers several of their topics
independently of the book:

* **Ch. 18 (other codes / entanglement):** subsystem codes (`Stabilizer/CodeFamilies/Subsystem.lean`), entanglement
  distillation (`Quantum/EntanglementDistillation.lean`).
* **Ch. 19 (capacities):** no-cloning bound on capacity (`Quantum/Channel/Capacity/NoCloningCapacity.lean`),
  hashing bound (`Stabilizer/Bounds/HashingBound.lean`).
* **Ch. 20 (graph states):** `Stabilizer/Measurement/GraphState.lean`.
* **Ch. 21 (cryptography):** quantum secret sharing (`Crypto/SecretSharing.lean`) and multiparty
  computation (`Crypto/MultipartyComputation.lean`).
* **Ch. 16:** power-law correlated noise in `FT/Hamiltonian/NonMarkovian/PowerLawThreshold.lean` cites §16.3.
* Outside the book: qLDPC families (hypergraph product `Stabilizer/ProductCodes/HGP.lean`, quantum Tanner, bivariate bicycle),
  Fowler's matching threshold (`FT/Surface/FowlerCircuit/FowlerThreshold.lean`), Aharonov–Ben-Or (`FT/AharonovBenOr`).
