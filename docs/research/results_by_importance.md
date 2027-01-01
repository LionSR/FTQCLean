# New results, ordered by importance

Results proved in Lean during the research push of December 2026, ordered by my judgement of their
importance: first whether they settle a question that others stated as open, then how much they
improve the known bound, then how general they are. Every theorem named here is checked by the
kernel and depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The comparison
with each source is in `docs/strengthenings.md`. "Not proved" lists the limits that matter for the
claim.

Novelty: for each item I searched arXiv and did not find an earlier proof. A search can miss work,
and none of this has been refereed.

## A. Open questions of others, settled completely

0. **The converse of Veitch–Ferrie–Gross–Emerson fails: Wigner negativity does not imply
   distillability (odd `d ≥ 5`), verified formally.** `BoundMagicQudit.wigner_negative_fidelity_gap`:
   for every odd `d ≥ 5` there is a single-qudit state with `W(0) = -1/(4d)` such that for every
   pure target `ψ`, on any number of qudits, that is not an eigenvector of a nontrivial Weyl
   operator, there is `ε > 0` with fidelity at most `1 − ε` for every output of every stabilizer
   protocol on any number of copies (Clifford unitaries, ancillas, `Z` measurements with
   postselection, mixing); explicitly the fidelity is at most `(1 + μ)/2` with
   `μ = max_{u≠0} |⟨ψ|W_u|ψ⟩| < 1`. `BoundMagicQudit.wigner_negative_not_distillable_prime`: VFGE's
   question literally, for prime `d ≥ 5` and every non-stabilizer one-qudit target (Weyl
   eigenvectors are stabilizer states in prime dimension: `pureProj_mem_pureStab_of_weyl_eigen`).
   `BoundMagicQudit.wigner_negative_not_distillable`: the exact version.
   `Quantum/BoundMagicQudit/MultiQudit.lean` closes the multi-qudit gap completely for every odd
   prime `d ≥ 5` and every finite register `κ` (`BoundMagicQudit.wigner_negative_not_distillable_prime_all`,
   `BoundMagicQudit.wigner_negative_exact_not_distillable_prime_all`, and for every odd prime `d ≥ 3`:
   `BoundMagicQudit.exists_fidelity_gap_mem_boundSet`,
   `BoundMagicQudit.pureProj_mem_boundSet_iff_pureStab`), covering every pure non-stabilizer target `ψ`
   (including multi-qudit Weyl eigenvectors) via constructive Clifford peeling of single-site `Z`
   eigenvectors.
   `Quantum/BoundMagicQudit/DiscreteWigner.lean` completes the surrounding discrete Wigner theory:
   the sharp `1 / d^n` PPT Weyl weight bound (`BoundMagicQudit.IsPPTWeyl.le_inv_pow`, all `d ≥ 1`),
   Gross's Clifford covariance (`phasePoint_conj_clifford`, `wigner_conj_clifford`,
   `wigner_nonneg_of_mem_stabSet`, all odd `d`) and full iff discrete Hudson theorem
   (`pureProj_mem_pureStab_iff_wigner_nonneg`, all odd primes `d` and all finite registers `κ`),
   complete forward VFGE Theorem 2 with explicit quantitative fidelity ceiling
   `Re ⟨ψ|X|ψ⟩ ≤ (1 - λ² / (λ² + 2λ + 4)) Tr X` (`Reach.wigner_nonneg`,
   `Reach.re_fidelity_le_of_wigner_neg`,
   `Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg`,
   `Reach.exact_not_distillable_of_wigner_nonneg`), the universal qutrit Wigner-positivity barrier
   `B_n^{(3)} ⊆ W_+^{(3, n)}` (`wigner_nonneg_of_mem_boundSet_three`, `wigner_nonneg_of_reach_three`,
   every `n ≥ 0`), the sharp odd-dimension dichotomy `(∃ ρ ∈ boundSet d ι, ∃ u, (wigner ρ u).re < 0) ↔ 5 ≤ d`
   (`exists_wigner_neg_mem_boundSet_iff`, every odd `d ≥ 3` and `n ≥ 1`), single-qutrit and all-`n`
   Wigner-positive qutrit bound magic `STAB_n^{(3)} ⊊ B_n^{(3)} ⊆ W_+^{(3, n)}`
   (`partialTrace_mem_stabSet_unit`, `stabSet_ssubset_boundSet_qutrit`,
   `stabSet_ssubset_boundSet_qutrit_all`, `qutrit_bound_magic_every_n`,
   `qutrit_bound_magic_exact_every_n`), and unified strict inclusion `STAB_n^{(d)} ⊊ B_n^{(d)}`
   for every odd `d ≥ 3` (prime or composite) and every `n ≥ 1` (`stabSet_ssubset_boundSet_odd_all`).
   `Quantum/BoundMagicQudit/CompositeOdd.lean` settles the composite odd-dimensional scope sharply:
   every pure state in `B_n^{(d)}` is Wigner-positive for **every odd `d ≥ 1`**
   (`wigner_nonneg_of_pureProj_mem_boundSet`); CRT tensor decomposition extends Gross's discrete Hudson
   theorem (`pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree`), the pure-state boundary
   `proj ψ ∈ boundSet d κ ↔ proj ψ ∈ pureStab d κ` (`pureProj_mem_boundSet_iff_pureStab_of_squarefree`),
   and complete forward VFGE Theorem 2
   (`Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree`,
   `Reach.exact_not_distillable_of_wigner_nonneg_of_squarefree`) to **every squarefree odd `d`**
   and every finite register `κ`; while for every non-squarefree odd `d` (`p² ∣ d`) and nonempty
   register `ι`, the subgroup state `psiSubgroup d p` lies in `B_n^{(d)}` and is Wigner-positive
   yet outside `pureStab d ι` (`exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree`),
   yielding exact iff dichotomies `discrete_hudson_pureStab_iff_squarefree` and
   `pureProj_mem_boundSet_iff_pureStab_iff_squarefree` (`↔ Squarefree d`). Finally, Choi compactness
   (`isCompact_pptOutputs`, `exists_fidelity_gap_of_pureProj_not_mem_boundSet`, all `d ≥ 1`) upgrades
   Luo's full multi-qudit VFGE converse from odd primes to **every squarefree odd dimension
   `d ≥ 5`** (`exists_fidelity_gap_mem_boundSet_of_squarefree`,
   `Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree`,
   `wigner_negative_not_distillable_squarefree_all`,
   `wigner_negative_exact_not_distillable_squarefree_all`), covering every finite register `κ` and
   every pure non-stabilizer target `ψ` (including multi-qudit Weyl eigenvectors). Moreover, across
   **all odd dimensions `d ≥ 1`** (prime, squarefree, or non-squarefree alike),
   `pureProj_mem_boundSet_iff_wigner_nonneg` and `wigner_nonneg_iff_exists_lagrangian_stabilizers`
   prove the exact triple equivalence `proj ψ ∈ boundSet d κ ↔ (∀ u, 0 ≤ wigner (proj ψ) u) ↔ ψ`
   has `d^n` Weyl stabilizers, and `exists_fidelity_gap_of_wigner_neg_mem_boundSet`,
   `wigner_negative_not_distillable_of_wigner_neg_all`, and
   `wigner_negative_exact_not_distillable_of_wigner_neg_all` prove that for **every odd `d ≥ 5`**
   (with no primeness or squarefreeness hypothesis), Luo's Wigner-negative state `σ` cannot distill
   **any** Wigner-negative pure target `ψ` on any finite register `κ`.
   The counterexample is Yu Luo's (arXiv:2611.41046, unrefereed); the Lean proof is independent and
   its route differs (no twirl; explicit fidelity bounds for non-Weyl-eigenvectors and odd primes,
   and Choi compactness for composite odd `d`). Not proved: Wigner-negative `d = 3`
   undistillability outside `B_n^{(3)}` (Luo's argument there rests on Faisal, arXiv:2611.34921);
   non-squarefree odd `d` counterexamples against Wigner-positive non-Clifford subgroup states
   outside `B_n^{(d)}` (which `pureProj_mem_boundSet_iff_wigner_nonneg` shows all lie in `B_n^{(d)}`).

0a. **The worst-case noise that makes every one-qubit gate a mixture of Clifford gates is exactly
   `(5 − 2√2)/8 ≈ 27.1%`, alongside the complete depolarizing threshold `θ̂ = (6 − 2√2)/7 ≈ 45.3%`,
   exact `Z`-rotation thresholds, and exact `T`-gate adversarial threshold `(2 − √2)/4 ≈ 14.64%`.**
   `Clifford.WorstCaseNoise.thetaTilde_eq` (Clifford/NoisyGates/WorstCaseNoise,
   WorstCaseNoiseUpper, DepolarizingThreshold): Buhrman–Cleve–Laurent–Linden–Schrijver–Unger
   (quant-ph/0604141v2, Lemma 2, Theorem 1, & §5 "Worst case noise") define `θ̃ = sup_{U ∈ SU(2)} p_U`,
   where `p_U` is the
   least `p` such that `(1−p)UρU† + pE(ρ)` is a mixture of Clifford unitaries for some operation `E`,
   prove `21% ≈ (1−1/√3)/2 ≤ θ̃ ≤ (3/4)θ̂ ≈ 34%`, and leave the precise value open. Lower bound
   (`le_thetaTilde`, `le_pU_U₀`): attained at the rotation by `2π/3` about `(√2,0,−1)/√3`, for every
   completely positive `E`, by a Choi functional nonnegative on CP maps, equal to 4 on `U₀` and at most
   `3/2 + √2` on every Clifford unitary. Upper bound (`pStar_mem_admissible`): for every `U`, with
   `h = cos²(π/8)`, `h·q` (`q` the unit quaternion of `U`) is a mixture of at most six of the 48
   binary-octahedral quaternions (the 288-cell has inradius `h`), by a two-cell certificate after
   sorting the coordinates; Jensen's inequality then gives an explicit `E`, a mixture of six unitaries,
   at `p = 1 − h²`. `Clifford/NoisyGates/DepolarizingThreshold.lean` additionally formalizes
   BCLLSU Lemma 2 and Theorem 1 (`Clifford.WorstCaseNoise.thetaHat_eq`,
   `pHat_mem_depolAdmissible`, `isCliffordMixture_depolNoisy_of_ge_pHat` via an elementary
   11-Clifford quaternion-Gram SOS decomposition), the exact iff depolarizing threshold
   `2 (cos θ + sin θ − 1) / (2 (cos θ + sin θ) − 1)` for every `Z`-rotation `rzGate θ`,
   `θ ∈ [0, π/4]` (`rzGate_depolNoisy_isCliffordMixture_iff`, `pDep_rzGate_eq`, specializing to
   `tGate_depolNoisy_isCliffordMixture_iff` and `pDep_T_eq`), the §5 bridge
   (`pU_le_three_fourths_pDep`, `thetaTilde_le_three_fourths_thetaHat`), and the exact adversarial
   `T`-gate threshold `p_T = (2 − √2)/4` (`pU_T_ge`, `pU_T_le`, `pU_T_eq`, matching Reichardt,
   quant-ph/0608085). `Clifford/NoisyGates/AdversarialZRotation.lean` further proves left/right
   Clifford invariance of `pU` and `pDep` (`pU_clifford_left`, `pU_clifford_right`,
   `pDep_clifford_left`, `pDep_clifford_right`), quarter-turn periodicity and angle-negation
   symmetry (`pU_rzGate_add_pi_div_two`, `pU_rzGate_add_zsmul_pi_div_two`, `pU_rzGate_neg`,
   `pDep_rzGate_eq_halfPi`), the exact closed-form adversarial noise threshold
   `1 − cos²(π/8) / cos²(π/8 − θ/2) = sin(θ/2) sin(π/4 − θ/2) / cos²(π/8 − θ/2)` for every
   `Z`-rotation `θ ∈ [0, π/2]` (`pU_rzGate_ge`, `pU_rzGate_le`, `pU_rzGate_eq`, `pU_rzGate_eq_sin`,
   attained by an explicit 2-Clifford mixture of `I` and `S`), and the global maximum
   `pU (rzGate θ) ≤ (2 − √2)/4 < θ̃` for every `θ : ℝ` (`pU_rzGate_le_pU_T`, `sSup_pU_rzGate_eq`,
   `pU_rzGate_lt_thetaTilde`). Scope: Clifford operations are Clifford unitaries, as in the source; mixtures of
   non-unitary or adaptive stabilizer operations are not covered. Printed typo (θ̂ for θ̃):
   `docs/paper-gaps/bcllsu06_theta_tilde.tex`. Paper proof refereed with no error
   (`referee_bcllsu06_upper.md`). A literature search found no earlier determination.

0b. **Nemec–Tansuwannont's strengthened Hamming bound for degenerate codes holds for EVERY length
   `n` and EVERY radius `t`, completely proved in Lean.** `StabCode.degenerate_hamming`
   (`Stabilizer/Bounds/DegenerateHamming.lean`, [write-up](../new-results/degenerate-hamming.md)) proves
   their eq. (18) for every length and radius (including `k = 0`) by puncturing a small stabilizer
   and applying a symplectic Hamming bound on the complement with short-length bounds. Independently,
   `StabCode.degenerate_hamming_two` (Stabilizer/Bounds/DegenerateHammingAll + DegenerateHammingTwo): every degenerate `[[n, k, 5]]`
   stabilizer code on any finite number `n` of qubits (a nonidentity stabilizer element of weight
   at most 4) satisfies `2^(k+1) Σ_{i≤2} 3^i C(n−4, i) ≤ 2^n`, their eq. (18) at `t = 2`
   (arXiv:2306.00048, Corollary 1). They prove it for `n ≥ N(2) = 60` and ask to "prove
   Corollary 1 holds for all n for values of t > 1". Proof: for `n ≤ 59`
   (`StabCode.degenerate_hamming_two_of_card_le_59`), `n ≤ 10` is vacuous by Rains's bound at
   distance 5, and for `11 ≤ n ≤ 59`, a least violating `k` is reduced to by moving logical
   operators into the stabilizer and refuted by an exact integer certificate of the shadow LP
   with the degeneracy constraint (needed at `n = 26, 27, 35–39, 47–58`); for `n ≥ 57`
   (`StabCode.degenerate_hamming_two_of_card_ge_57`, improving `N(2) = 60` to `57`), a maximal
   pairwise support-disjoint family of `m ≥ 1` low-weight stabilizers gives
   `2^(k+m) Σ_{i≤t} 3^i C(n − 2tm, i) ≤ 2^n` (`StabCode.exists_disjoint_degenerate_hamming`),
   followed by step-4 strong induction. The same file also proves Corollary 2 (`t = 1`) for every
   `n` (`StabCode.degenerate_hamming_one`) and Corollary 1 asymptotically for every `t ≥ 1`
   (`StabCode.degenerate_hamming_asymptotic`). Not in Lean: nonadditive degenerate codes.

0c. **The quantum Hamming bound holds for every qubit AND qudit code (`q ≥ 2`), of every distance
   and length, checked in Lean** (`QCode.quditHammingBound_three`, `QCode.quditHammingBound_all'`
   in `Quantum/Code/Qudit/Qutrit.lean`, [write-up](../new-results/qutrit-hamming.md), closing the
   middle length range of Zhang–Chen arXiv:2606.22538v2 eq. (8) for qutrits `q = 3`; and for qubits
   `QCode.hamming_bound_qubit`, with Rains's Thm 15 for every `t`, both parities; see
   the Gottesman §7.3 bullet below). The first step was distance at most 8: `QCode.hamming_bound_three`, `_four`, `_five`, `_six`, `_seven`, `_eight`
   (Quantum/Code/Enumerators/LiXing, HammingFive, HammingSmall, about 1290 lines). For `d = 5`: every qubit code
   `Q` (any subspace, not necessarily stabilizer, degenerate or not) with `dim Q ≥ 2` and distance
   at least 5 on `n` qubits satisfies `dim Q · (1 + 3n + 9 C(n,2)) ≤ 2^n`. This is Zhang–Chen's
   Theorem 1 (arXiv:2606.15558, unrefereed) at `d = 5`; before it, the bound for general codes was
   reported known only for `d = 3, 4` (Yu–Lai–Oh, arXiv:1005.4758). Proof: the Li–Xing linear program for every `K`
   (`QCode.liXing`), the two-centre identity (`Pauli.sum_lloyd_sq_mul_krawtchouk`, their eq. (3)),
   crude intersection counts that suffice at `t = 2` for `n ≥ 11` (four quartics with positive
   coefficients), and Rains's bound at `t = 2` for every code by shadow certificates for
   `n ≤ 10`. Their general argument for `R_{n,t}(s) ≤ 1` is not used. Not our theorem; our part is
   the machine check and the short route. For `d = 7`, `K(1 + 3n + 9C(n,2) + 27C(n,3)) ≤ 2^n` by
   the same route (`QCode.hamming_bound_of_lloyd`, for every `t`, reduces it to polynomial
   inequalities that hold for `t = 1, 3` and `n ≥ 6t − 1` with nonnegative coefficients; Rains at
   `t = 3` by shadow certificates for `n ≤ 16`); `d = 3` likewise; even `d` from `d − 1`, as in the
   source. Not proved: `d ≥ 9`, where the crude count bound is not checked.

0d. **The noisy CNOT is bi-entangling exactly from depolarizing noise `(8 − 2√6)/5 ≈ 62.0%`.**
   `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff` (Clifford/NoisyGates/BiEntanglingCNOT, 978
   lines): Virmani–Huelga–Plenio (quant-ph/0408076) call a two-qubit operation bi-entangling if its
   Jamiołkowski state lies in the convex hull of the three separable cones (their eq. (2)), a
   sufficient condition for efficient classical simulation of circuits of such gates, and show that
   the CNOT followed by independent depolarizing noise of strength `p` on each qubit (their
   eq. (17)) is bi-entangling for `p ≥ 2/3`, leaving the optimal value "to another occasion". Here,
   for every `p ≤ 1`: bi-entangling iff `p ≥ (8 − 2√6)/5`. Lower bound: a witness
   `W = ½Π − |ψ⟩⟨ψ|` (Π the projector of a stabilizer element) nonnegative on all three cones by
   integer certificates `4W = uu† + Γ_c(Σ vv†)`, with `tr(4W J_p) = −2(1−p)² + (3/4)p²`. Upper
   bound: an explicit mixture of 160 products of stabilizer states with weights in `ℚ(√6)` at the
   threshold, and monotonicity in `p`. `Clifford/NoisyGates/BiEntanglingClifford.lean` extends this
   to the exact dichotomy for **every** two-qubit Clifford gate `U : Clifford (Fin 2)` via the
   4-double-coset decomposition of `Sp(4, F₂)` lifted to `Clifford (Fin 2)`
   (`Clifford.BiEntanglingClifford.symplectic_fin2_decomp`, `clifford_fin2_decomp`,
   `noisyChoiOf_clifford_dichotomy`, `noisyChoiOf_mem_biEnt_of_nonEntangling`,
   `noisyChoiOf_mem_biEnt_iff_of_entangling`, `noisyChoiOf_cz_mem_biEnt_iff`,
   `noisyChoiOf_iSWAP_mem_biEnt_iff`, `noisyChoiOf_cnot10_mem_biEnt_iff`): non-entangling
   two-qubit Cliffords are bi-entangling for all `p ∈ [0, 1]`, while every entangling two-qubit
   Clifford has exact threshold `p ≥ (8 − 2√6)/5`. Paper proof refereed with no error
   (`referee_vhp_cnot.md`); labelling slip in the source: `docs/paper-gaps/vhp04_bientangling_labels.tex`.
   Not claimed: anything about classical simulability below the threshold, which bi-entangling
   does not characterize.

0e. **Harrow–Nielsen's gate robustnesses are not determined by the Choi state: both (73) and (74)
   are strict with unbounded exponential separation ratio, alongside unconditional `U(4)` Cartan
   Theorem 5, exact controlled and multi-controlled gate robustnesses, qudit `HarrowNielsen.quditSwap` / parallel
   multiplicativity, the sharp universal `min(|A|², |B|²) − 1` CPTP channel bound, the full
   operational calculus (convexity, data processing, serial composition, and exact adversarial noise
   thresholds), Vidal–Tarrach / Harrow–Nielsen Proposition 3 random robustness, and ancilla
   operation separability.**
   `HarrowNielsen.opStateRob_exact_lt_opGlobalRob_eq_opSepRob`,
   `HarrowNielsen.twoQubit_robustness_eq`, `HarrowNielsen.cGate_opRob_eq`,
   `HarrowNielsen.cGate_strict_sep_iff`, `HarrowNielsen.multiCGate_opRob_eq`,
   `HarrowNielsen.toffoli_strict_sep`, `HarrowNielsen.exists_unitary_stateRob_lt_and_opRob_eq_one`,
   `HarrowNielsen.quditSwap_robustness_eq`, `HarrowNielsen.twoQubit_parallelProd_robustness_eq`,
   `HarrowNielsen.unitary_robustness_chain_and_universal_bound`,
   `HarrowNielsen.cptp_robustness_chain_and_universal_bound`,
   `HarrowNielsen.one_add_two_mul_opSepRob_comp_le`,
   `HarrowNielsen.not_isSepCP_convex_of_lt_opGlobalRob`,
   `HarrowNielsen.opRandomRob_twoQubit_le_eight`,
   `HarrowNielsen.opRandomRob_cnot_eq_eight`, and
   `HarrowNielsen.isSepCPTP_iff_forall_ancilla_preserves_sep`
   (`Quantum/GateRobustness/ChoiStateBound`, `Quantum/GateRobustness/VidalTarrach`, `Quantum/GateRobustness/Ops`,
   `Quantum/GateRobustness/Thm5`, `Quantum/GateRobustness/Controlled`, `Quantum/GateRobustness/TwoQubitCartan`,
   `Quantum/GateRobustness/ControlledExact`, `Quantum/GateRobustness/MultiControlled`,
   `Quantum/GateRobustness/QuditSwap`, `Quantum/GateRobustness/UniversalBound`,
   `Quantum/GateRobustness/Composition`, `Quantum/GateRobustness/RandomRob`): Harrow–Nielsen
   (quant-ph/0301108, §V.B) prove
   `R(ρ(E)) ≤ R_s(E)` (73) and `R(ρ(U)) ≤ R_g(U)` (74), ask whether they hold with equality, and
   "suspect that the answer is, in general, 'no', in both cases"; for two qubits equality holds
   (their Theorem 5). For the qubit–qutrit gate `U = I − 2|1,2⟩⟨1,2|` (a qubit-controlled
   `diag(1, 1, −1)`), proved in Lean: `R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)` both in Choi form
   (`GateRobustness.stateRob_exact_lt_globalRob_eq_sepRob`, alongside the rational certificate
   `GateRobustness.stateRob_lt_globalRob_eq_sepRob`) and directly on operational Kraus channels
   (`HarrowNielsen.opStateRob_exact_lt_opGlobalRob_eq_opSepRob`). Beyond this witness, the twelve
   modules establish a complete picture:
   - `Quantum/GateRobustness/VidalTarrach.lean` proves the general Vidal–Tarrach formula
     `R(|ψ⟩⟨ψ|) = R_g(|ψ⟩⟨ψ|) = (∑ s_k)² − 1` for every finite-dimensional pure bipartite state
     (`VidalTarrach.stateRob_pure_eq`, `VidalTarrach.globalStateRob_pure_eq`,
     `VidalTarrach.stateRob_pure_eq_sum_sqrt_eigenvalues`,
     `VidalTarrach.globalStateRob_pure_eq_stateRob`).
   - `Quantum/GateRobustness/Ops.lean` proves HN's Theorems 1–3 (`HarrowNielsen.isCP_iff_choiState_posSemidef`,
     `HarrowNielsen.isCPTP_iff_isChoiTP`, `HarrowNielsen.isSepCPTP_iff_mem_sep_and_refMarg`),
     eq. (51) (`HarrowNielsen.isSepCP_add_smul_iff_mix_mem_sep`), and eqs. (73)–(74)
     (`HarrowNielsen.stateRob_le_opSepRob`, `HarrowNielsen.globalStateRob_le_opGlobalRob`) directly
     for bipartite Kraus operations, plus `R(ρ(C-V)) = √(1 − (‖tr V‖/d)²)`
     (`HarrowNielsen.stateRob_choiState_cGate`), `R_s(C-V) ≤ 1` (`HarrowNielsen.opSepRob_cGate_le_one`),
     and `R = R_g = R_s = 1` whenever `tr V = 0` (`HarrowNielsen.cGate_robustness_eq_one_of_trace_zero`).
   - `Quantum/GateRobustness/Thm5.lean` and `Quantum/GateRobustness/TwoQubitCartan.lean` prove local-unitary
     invariance (`HarrowNielsen.localUnitary_equiv_robustness`), HN Theorem 5
     (`HarrowNielsen.robustness_eq_of_unitary_schmidt`), exact `R = R_g = R_s = d − 1` for
     `HarrowNielsen.quditSUM` for every `d ≥ 1` (`HarrowNielsen.quditSUM_robustness_eq`), the full
     Cartan (KAK / Kraus–Cirac) decomposition of every `U ∈ U(4)` via the magic basis and
     `S³ × S³ → SO(4)` surjectivity (`HarrowNielsen.exists_cartan_decomp`), and unconditional HN
     Theorem 5 `R(ρ(U)) = R_g(U) = R_s(U) ≤ 3` for **every** two-qubit unitary `U ∈ U(4)`
     (`HarrowNielsen.twoQubit_robustness_eq`, `HarrowNielsen.twoQubit_robustness_le_three`,
     attained at `3` by `HarrowNielsen.swap2_robustness_eq`).
   - `Quantum/GateRobustness/Controlled.lean` and `Quantum/GateRobustness/ControlledExact.lean`
     completely solve **every** qubit-controlled unitary `C-V` in every finite dimension
     `d = |B| ≥ 1`: exact operational robustness `R_g(C-V) = R_s(C-V) = √(1 − (numRangeDistZero V)²)`
     (`HarrowNielsen.cGate_opRob_eq`, `HarrowNielsen.cGate_opGlobalRob_eq_opSepRob`), exact
     coordinate-free iff classification `R(ρ(C-V)) = R_g(C-V) ↔ star z • V + z • Vᴴ = (2 * ‖z‖²) • 1`
     (`z = tr V / d`, `HarrowNielsen.cGate_stateRob_eq_opGlobalRob_iff`,
     `HarrowNielsen.cGate_strict_sep_iff`), universal strict separation for odd `d` with non-scalar
     non-traceless `V` (`HarrowNielsen.cGate_strict_sep_of_odd_card`), exact `‖1 − λ‖ / 2` for
     every single-phase gate (`HarrowNielsen.cGate_single_phase_exact_rob`), and sharpness at
     `d = 2` (`HarrowNielsen.cGate_twoQubit_robustness_eq`).
   - `Quantum/GateRobustness/MultiControlled.lean` solves every multi-controlled unitary
     `multiCGate a₀ V` on `ℂ^A ⊗ ℂ^B` (`|A| ≥ 2`): exact
     `R(ρ(C_A-V)) = (2 √(|A| − 1) / |A|) √(1 − (‖tr V‖ / |B|)²)`
     (`HarrowNielsen.stateRob_choiState_multiCGate`), exact
     `R_g(C_A-V) = R_s(C_A-V) = √(1 − (numRangeDistZero V)²)` (`HarrowNielsen.multiCGate_opRob_eq`),
     universal strict separation for every `|A| ≥ 3` and every non-scalar `V`
     (`HarrowNielsen.multiCGate_strict_sep_of_three_le`), 3-qubit Toffoli & `CCZ` separation
     `√3 / 2 < 1` (`HarrowNielsen.toffoli_strict_sep`, `HarrowNielsen.ccz_strict_sep`), and `C^k-X`
     exponential decay `2 √(2^k − 1) / 2^k → 0` vs `R_g = R_s = 1`, proving the ratio
     `R_g(U) / R(ρ(U))` is unbounded (`HarrowNielsen.multiCNOT_exponential_sep`,
     `HarrowNielsen.exists_unitary_stateRob_lt_and_opRob_eq_one`).
   - `Quantum/GateRobustness/QuditSwap.lean` proves exact robustness `(∑ ‖c_p‖)² − 1` for
     Weyl–Heisenberg diagonal unitaries in every `d ≥ 1` (`HarrowNielsen.weylDiag_robustness_eq`),
     exact `d² − 1` for `d`-dimensional `HarrowNielsen.quditSwap` (`HarrowNielsen.quditSwap_robustness_eq`), exact
     continuous robustness for fractional `SWAP` `HarrowNielsen.quditFracSwap`
     (`HarrowNielsen.quditFracSwap_robustness_eq`), and unconditional exact multiplicativity
     `1 + R_s(U₁ ⊗_par U₂) = (1 + R_s(U₁))(1 + R_s(U₂))` (with `R(ρ) = R_g = R_s`) for parallel
     products of unitary-Schmidt gates and arbitrary pairs `U₁, U₂ ∈ U(4)`
     (`HarrowNielsen.parallelProd_unitary_schmidt_robustness_eq`,
     `HarrowNielsen.twoQubit_parallelProd_robustness_eq`).
   - `Quantum/GateRobustness/UniversalBound.lean` proves the general `4^{|ι|}`-phase polarization
     identity (`HarrowNielsen.multi_four_phase_polarization`), unconditional feasibility and the
     sharp universal bound `0 ≤ R(ρ(U)) ≤ R_g(U) ≤ R_s(U) ≤ min(|A|², |B|²) − 1` for **every**
     bipartite unitary `U ∈ U(A × B)` (`HarrowNielsen.unitary_robustness_chain_and_universal_bound`),
     universal `R_s ≤ |A| − 1` and trace-orthogonal equality `|A| − 1` for quantum multiplexors
     (`HarrowNielsen.opSepRob_blockDiagGate_le`, `HarrowNielsen.blockDiagGate_orth_robustness_eq`),
     and `R_s ≤ min(|A|, |B|) − 1` for every bipartite diagonal unitary
     (`HarrowNielsen.opSepRob_diagGate_le`).
   - `Quantum/GateRobustness/Composition.lean` extends unconditional feasibility and the sharp
     universal bound `0 ≤ R(ρ(E)), R_g(ρ(E)) ≤ R_g(E) ≤ R_s(E) ≤ min(|A|², |B|²) − 1` to **every**
     (possibly non-unitary) bipartite CPTP channel `E : OpMap A B`
     (`HarrowNielsen.cptp_robustness_chain_and_universal_bound`), and proves the full operational
     calculus: zero robustness for separable CPTP operations
     (`HarrowNielsen.opGlobalRob_eq_zero_of_isSepCPTP`,
     `HarrowNielsen.opSepRob_eq_zero_of_isSepCPTP`), convexity (`HarrowNielsen.opGlobalRob_convex`,
     `HarrowNielsen.opSepRob_convex`), separable-CPTP data-processing monotonicity
     (`HarrowNielsen.opGlobalRob_comp_sep_le`, `HarrowNielsen.opSepRob_comp_sep_le`), serial
     composition submultiplicativity `1 + R_g(E₂ ∘ E₁) ≤ (1 + R_g(E₁))(1 + R_g(E₂))` and
     `1 + 2 R_s(E₂ ∘ E₁) ≤ (1 + 2 R_s(E₁))(1 + 2 R_s(E₂))` with arbitrary finite-circuit `compList`
     products (`HarrowNielsen.one_add_opGlobalRob_comp_le`,
     `HarrowNielsen.one_add_two_mul_opSepRob_comp_le`,
     `HarrowNielsen.one_add_opGlobalRob_compList_le`,
     `HarrowNielsen.one_add_two_mul_opSepRob_compList_le`), and exact adversarial noise thresholds
     `R_g(E) / (1 + R_g(E))` and `R_s(E) / (1 + R_s(E))`
     (`HarrowNielsen.not_isSepCP_convex_of_lt_opGlobalRob`,
     `HarrowNielsen.not_isSepCP_convex_of_lt_opSepRob`,
     `HarrowNielsen.exists_cptp_isSepCPTP_convex_of_gt_opGlobalRob`,
     `HarrowNielsen.exists_sepCPTP_isSepCPTP_convex_of_gt_opSepRob`).
   - `Quantum/GateRobustness/RandomRob.lean` proves exact Vidal–Tarrach (1999) eq. (27) pure-state
     random robustness `R_r(|ψ⟩⟨ψ|) = |A| |B| max_{i ≠ j} (s_i s_j) ≤ |A| |B| / 2`
     (`HarrowNielsen.randomStateRob_pure_eq`,
     `HarrowNielsen.randomStateRob_pure_attained_and_le_half_card`), operational equality
     `R_r(E) = R_r(ρ(E))` (`HarrowNielsen.opRandomRob_eq_randomStateRob_choiState`), universal
     unitary bound `R_r(U) ≤ |A|² |B|² / 2` (`HarrowNielsen.opRandomRob_unitary_attained_and_le`),
     Harrow–Nielsen §V.A Proposition 3 (`R_r(U) ≤ 8 = R_r(CNOT)` for every `U ∈ U(4)`, contrasting
     with `R_r(SWAP) = 4`, `HarrowNielsen.opRandomRob_twoQubit_le_eight`,
     `HarrowNielsen.opRandomRob_cnot_eq_eight`, `HarrowNielsen.opRandomRob_swap2_eq_four`), exact
     qudit and controlled random robustnesses (`d²` for `HarrowNielsen.quditSwap`, `d³` for
     `HarrowNielsen.quditSUM`, `d³ |sin θ| √(cos² θ + sin² θ / d²)` for
     `HarrowNielsen.quditFracSwap`, `2 |B|² √(1 − (‖tr V‖ / |B|)²)` for `C-V`:
     `HarrowNielsen.opRandomRob_quditSwap_eq`, `HarrowNielsen.opRandomRob_quditSUM_eq`,
     `HarrowNielsen.opRandomRob_quditFracSwap_eq`, `HarrowNielsen.opRandomRob_cGate_eq`), exact
     global-depolarizing operation-separability iff threshold `p ≥ R_r(U) / (1 + R_r(U))`
     (`HarrowNielsen.isSepCPTP_depolMix_unitary_iff`,
     `HarrowNielsen.isSepCPTP_depolMix_twoQubit_of_ge_eight_ninths`), and the Harrow–Nielsen §II /
     Theorem 3 operation-separability theorem with arbitrary finite local ancillas
     (`HarrowNielsen.isSepCPTP_iff_forall_ancilla_preserves_sep`).
   Not proved in Lean: whether `R_g(U) < R_s(U)` can ever occur for a general non-controlled
   bipartite unitary `U`, exact closed-form formulas for arbitrary non-unitary channels `E` or
   generic non-controlled, non-unitary-Schmidt unitaries in local dimension `d ≥ 3`, and the
   finite-precision bit-complexity part of Harrow–Nielsen Theorem 4. Paper and refereeing:
   `hn_gate_robustness.md`, `referee_hn_robustness.md`. Harrow–Lowe (arXiv:2403.01018) relax to
   Choi states without settling the question; no other answer found.

1. **The time overhead of noisy quantum circuits is logarithmic, and this is tight.**
   `NoisyReads.time_overhead`: computing the parity of `W D` bits with noisy circuits on `O(W)`
   qudits needs depth `Ω(log (W D))` times the noiseless depth `D`.
   `NoisyReads.exists_noisy_parity_circuit_of_error`: this depth is enough.
   Source: Nguyen–Pattison, arXiv:2411.03632, Outlook, suspect this without proof.
   Not proved: the input is read only through noisy gates, each of which depends on at most `k`
   bits; noiseless processing that does not touch the input is free; heralded erasures, queries in
   superposition and circuits without classical input are not covered.

2. **Lake's conjecture: a local decoder on the torus needs time `Ω(log L)`, and this is tight.**
   `LocalDecoder.Torus.exists_log_le_mean_time`: lower bound `Ω(log L)` for every dimension; the
   source proves `Ω((log L)^(1/D))` and conjectures `Ω(log L)` (arXiv:2506.03266).
   `LocalDecoder.Torus.theta_log`: mean time `Θ(log L)`.
   `LocalDecoder.Torus.decoder_bounds`: an explicit automaton with mean time `O(log² L)` and failure
   `exp(-Ω(L))`. `LocalDecoder.Torus.doublingDecoder_bounds`, `doublingDecoder_isLocal`,
   `doublingDecoder_memory`: an automaton with `O(log L)` bits per site, mean time
   `O(log L · log log L)` and failure `exp(-Ω(L))`; so with logarithmic memory the mean time is known
   up to a factor `log log L`.
   Not proved: `Θ(log L)` with `O(log L)` bits; the automata use a common clock, so they are not local
   in Lake's strict sense; their thresholds are tiny; the bit count is stated through bounds on the
   labels, not as one theorem.

3. **Union-find decoding: the same exponent as matching, for every detector graph.**
   `UnionFind.prob_uf_fail_errors_le`: logical failure with exponent `d/2` for every graph of
   bounded degree; the source proves `Ω(d^(η / log log d))` for the rotated surface code
   (Yoshida–Lake–Yamasaki, arXiv:2602.20238, Theorem 1).
   `UnionFind.expected_rounds_le_log`: `O(log n)` rounds of growth, against
   `exp O(log log n · log log log n)` in the source's Theorem 2.
   `FowlerCircuit.depolarizing_unionFind_sharp_le`: on a printed syndrome-extraction circuit of the
   planar code, threshold `1/430000` for depolarizing noise.
   Not proved: the rotated code of the source. The proved thresholds are far below simulated
   ones. Exponential suppression for union-find has also been claimed by others in unrefereed work.

4. **The critical noise of arbitrary `k`-qubit gates is `1 - Θ(1/√k)`.**
   `ArbitraryGates.critical_noise`: circuits of arbitrary `k`-qubit gates forget their input for
   depolarizing noise above `1 - 1/√(3k)`, and the order `1/√k` cannot be improved. The known bound
   for arbitrary gates was `1 - 1/k` (Razborov, quant-ph/0310136); `1 - Θ(1/√k)` was known for
   mixtures of unitaries (Kempe–Regev–Unger–de Wolf, arXiv:0802.1464).
   Not proved: I have not read Unger's 2008 thesis, which may contain this; check it before
   claiming novelty.

5. **Magic state cultivation: a cat verified once keeps the full fault distance, at every
   distance.** `VerifiedCat.full_distance`, `VerifiedCat.exists_check`: a check of a logical
   operator `∏ U_q X_q U_q†` (with real `T` gates) whose cat state is verified once, on the parities
   of pairs of qubits that share a stabilizer generator, passes no wrong state with fewer than `d`
   faults, for every stabilizer code with one logical qubit and every schedule; faults are arbitrary
   operators on their locations. `VerifiedCat.noisy_full_distance`,
   `VerifiedCat.colorCode_cultivation`: `d` such rounds on an arbitrary, noisy input. The limits
   paper arXiv:2611.24852 certifies one verification only up to distance 9 by an integer program
   and proves every distance with `d - 1` verifications. `VerifiedCat.unverified_two_faults`: without
   verification two faults can suffice at every distance. `FoldCheck.exists_half_distance`: some
   fold fails with `(d+1)/2` faults (arXiv:2611.24852, Corollary 6 and Proposition 34, formalized for
   folds on the data qubits, without the partner qubits of the published circuits).
   `VerifiedCat.rounds_necessary`: for an arbitrary input, `d` rounds are also necessary.
   Prior art: Chamberland and Noh, arXiv:2003.03049, already verify the cat once per check on
   triangular color codes of distance 3, 5 and 7, found by numerical search, with a guarantee of
   only `(d+1)/2` faults. So one verification is not a new idea; what is new is the proof at full
   distance `d` for every distance, with the parities taken from the generators. The step from an
   ideal to an arbitrary input is short (some round has no fault).
   `OctagonCode.distGE_code`, `VerifiedCat.octagon_cultivation`: a triangular family on the 4.8.8
   lattice with `n = d² - d + 1` and distance at least `d` for every odd `d`, so cultivation with
   one verification per cat holds at every odd distance with no distance hypothesis
   (`VerifiedCat.pattern_cultivation`: a pattern of `T` and `T†` replaces uniform `T`, since some
   faces have weight 6). `VerifiedCat.rounds_distance`: checks whose cat is verified in more
   rounds than faults (each round the parities of a graph connected on the measured support) keep
   the full distance of any stabilizer code, with gate-level faults, no one-logical-qubit
   hypothesis; `VerifiedCat.octagon_cultivation_path` uses path parities (the source's Lemma 23
   with Theorem 4, in this model). A grid layout with nearest-neighbour gates is not reached: a
   one-ancilla parity on the square grid joins sites of the same chessboard colour, so these rounds
   are not connected on a cat grown by neighbouring CNOTs (`sameColor_of_commonNeighbour`).
   `VerifiedCat.nnCheck_distance`, `VerifiedCat.octagon_nnCheck`: the check of the logical
   operator laid out with nearest-neighbour gates only on the square grid (data in a row, cat
   qubits of one colour beside them, bridge cat qubits of the other colour, parity ancillas between
   them), with `d` rounds, keeps distance `d` for any stabilizer code, so for the octagon codes at
   every distance; as mathematics this is Shor-style repeated verification (the source's
   Corollary 37). `VerifiedCat.octagon_grid_cultivation`: a whole cultivation round (the X and Z
   check of every face, then the logical check) with every two-qubit gate between grid neighbours,
   from any input, tolerates `2k` gate-level faults at distance `2k + 1`, for every `k`; the data
   sit in a row and every check uses a cat along all `n` columns, so the gates are local but the
   layout is not (`O(n)` qubits and `O(nd)` parities per face check); no acceptance probability.
   `VerifiedCat.octagon_local_cultivation`: with the data at fixed positions of the 4.8.8 lattice,
   every face check uses only qubits within distance 6 of its face and nearest-neighbour gates, the
   logical check is a comb along the data rows with nearest-neighbour gates only, and the same
   fault tolerance holds; the comb has `O(n)` qubits and grows in linear depth, faces are checked
   one after another. `VerifiedCat.octagon_local_cultivation_few`: 8 rounds per face check suffice
   at every distance (a check touching at most `R` data qubits needs no more than `R` rounds); the
   logical check still uses `2k + 1` rounds. `VerifiedCat.comb_cut`: for the path-grown comb check
   with `R` rounds there are `R + 1` faults leaving `U X U†` on a nonempty proper part of the data,
   so the check of `M` alone has fault distance at most `R + 1` in the operator sense; but
   `VerifiedCat.comb_cut_detected`: that error anticommutes with a `Z` check of the code, so it is
   detected by the next round, and the bound says nothing about the whole protocol.
   `VerifiedCat.cut_harmless`: more generally, for one logical qubit, any error made of the
   operators `U X U†` on any set of data qubits commutes with `M`, so its projection onto the code
   is a multiple of the magic state; every attack made only of growth faults and masked parities
   (tree cuts of any shape) is harmless; `VerifiedCat.tree_cut_harmless`: the same at circuit
   level, for every check of `M` grown along a tree, every cut and every number of rounds.
   `VerifiedCat.cut_data_harmless`: a cut on a set `P` together with arbitrary operators on a set
   `W` of data qubits is harmless when `|W ∪ P| < d` or `|W ∪ Pᶜ| < d`, so a cut is worth only its
   smaller side.
   Numerically (not in Lean; an effective model on the real growth tree of the path comb, with
   cuts, cat sign flips and data errors, `R = 1, 2, 3`) a cut plus data faults costs at least `d`
   faults for `k ≤ 2`, and
   correcting the comb cut's syndrome needs weight `d − 2` for `k ≤ 8`; whether a constant number of
   rounds suffices for the planar check of `M` remains open. Whether a round
   with a constant number of repetitions of the check of `M` keeps fault distance `2k + 1` is open. `VerifiedCat.octagon_round_accept`: fault-free rounds accept the magic state
   with certainty (summed over all accepted readout strings), and noisy rounds whose branches
   contain the fault-free ones scaled by `√cᵢ` accept with probability at least `∏ cᵢ`; with the
   exact location counts this gives the standard `(1-p)^{O(k³)}` per round, not derived from a
   channel. This family is known (Bombin, arXiv:1311.0277, draws the `[[73,1,9]]`
   member) and its distance is regarded as known; no written proof of the lower bound at every
   distance was found in a short search. `FaultCriterion.one_code_decides`: Theorem 1 of
   arXiv:2611.24852 (whether a fault in a postselected Clifford circuit with diagonal one-qubit
   gates is harmless is decided by one stabilizer code on the gates), formalized by a different
   proof (a Lagrangian subspace of Pauli pairs followed through the circuit); its consequence
   `FaultCriterion.card_gates_ge` (`k + 2(d-1)` gates) is weaker than the paper's Theorem 3.
   `FaultCriterion.octagon_one_code_decides`: its hypotheses hold for one round of cultivation on
   the octagon codes (each Pauli measurement one operation). `FaultCriterion.exists_distillation_circuit`:
   the converse part of the paper's Theorem 22 (a code on the `T` states that collapses low-weight
   errors gives a circuit of that fault distance, with one round of cat comparisons on all pairs
   instead of `d - 1`), in the model of arbitrary operators as faults.
   `FaultCriterion.card_gates_ge_rains`: at least `3d - 4` `T`-type gates for odd `d ≤ 15`, as in
   the paper's Theorem 3, from Rains' bound `n ≥ 6t - 1` at distance `2t + 1`
   (`StabCode.rains_odd`, `StabCode.rains_even`; Rains, quant-ph/9611001, Theorem 15, known,
   formalized for `d ≤ 16` by exact shadow certificates, degenerate codes included).
   `FT/Magic/FaultCriterion/TCountAll.lean` removes the `d ≤ 15`/`16` cap for **every** distance `d`:
   `FaultCriterion.card_gates_ge_rains_odd` (`3d - 4` for every odd `d = 2t + 1 ≥ 3`),
   `FaultCriterion.card_gates_ge_rains_even` (`3d - 2` for every even `d = 2t + 2 ≥ 2`, +4 gates
   tighter than `3d - 6`), `FaultCriterion.card_gates_ge_rains_all`,
   `FaultCriterion.card_gates_ge_rains_multiLogical` (`3d - 3` for `k ≥ 2` logical qubits), and
   `FaultCriterion.hamming_bound_gates` (unrestricted quantum Hamming bound on non-Clifford gate
   count).
   Not proved: the usual triangular 4.8.8 family at every distance; no layout on the square grid;
   the growth stage is not analysed (the input is arbitrary instead).
   `CultivationCoherent.Stage.stage_bound`: a check stage under coherent noise with an arbitrary
   bath (each single-site slot an isometry on the bath plus a fault of norm at most `q` on its site
   and the bath, hook faults included; ideal checks of a transversal involution `M` on a code of
   distance `t + 1`): acceptance amplitude at least `1 − ((1+q)^L − 1)`, and the normalized accepted
   output lies within `C(L, t+1)(2eq)^{t+1} / (1 − ((1+q)^L − 1))` of the correct outputs, so
   infidelity of order `q^{2(t+1)}`, the same exponent as the depolarizing analysis, with crude
   constants. We found no theorem bounding cultivation under coherent or non-Markovian noise
   (`docs/research/postselection/cultivation_coherent.md`). Scope: the check stage only, ideal check
   projectors (no misreported outcomes), single-site slots, and informative only for `Lq ≲ ln 2`.

6. **Postselection by the matching gap multiplies the error exponent by exactly `1 + g`.**
   `Toric.postselection_exponents`, `FowlerCircuit.postselection_exponents`,
   `FowlerCircuit.unionFind_postselection_exponents`: upper and lower bounds with the same exponent,
   so `log P(accepted and fail) / (d log p) → (1 + g)/2` and `log P(rejected) / (d log p) →
   (1 - g)/2` (first `d → ∞`, then `p → 0`), for the toric code, for a printed syndrome-extraction
   circuit with depolarizing noise, and for union-find with its cluster gap.
   `MatchingGraph.prob_accepted_fail_le`, `MatchingGraph.prob_rejected_le`: the general upper
   bounds. Chen et al., arXiv:2510.05222, observe the gain numerically and support it with a
   large-deviation principle that they do not prove; the gap is used in magic-state preparation
   and in yoked surface codes. Meister, Pattison and Preskill, arXiv:2405.07433, Theorem 14, prove
   both bounds for the repetition code with independent flips, and for the surface code only a
   bound per syndrome. The lower bounds here come from a trade-off that holds for every decoder
   (`DistProblem.pow_le_rejected_add`): add a logical operator to the faults; the idea is close to
   the symmetry used by Chen et al. and to Chow's optimal rejection rule.
   Not proved: the rate at a fixed `p` below threshold; the limits are stated in the docstrings,
   from the two bounds, not as a Lean statement about limits.

6a. **Postselection under memoryless coherent noise: the accepted output is close to the ideal one,
   with no division by the acceptance probability.** `MemorylessPostselection.memoryless_bound`
   (FT/Postselection: GradedCone, GradedContraction, GradedLeakage, MemorylessPostselection; about
   1,350 lines): `M` noisy rounds `S_r ⊗ 1 + B_r` (good part `S_r` contracting on junk, bad part
   `B_r` with fault exponents) from `e₀ ⊗ ψ`, `ψ` the ideal logical state; with `s = 16η`,
   `τ = ⌈d/2⌉`, `a = 2ν(d+4)s^d`, `b = 2ν(τ+2)s^τ`, `D = (127/126)(63/61)(Ma + (3/2)b) ≤ 1/4`, the
   accepted output's component orthogonal to the ideal logical state is at most `4D` times its
   no-syndrome norm, for every `M` with `D ≤ 1/4` (so `M` up to about `1/(8c₁a)`, which is large
   since `a ∝ (16η)^d`). Coherent errors can concentrate on the accepted branch, so the
   usual bound `ε/P(accept)` blows up as acceptance decays; this bound does not. The second term is
   AGP's unprotected final decoding step and counts once. Scope (assumptions (A1)–(A3) of the
   note): every round measures a generating set; the round's logical circuit preserves the
   fault-unit weight (transversal CNOTs between blocks and non-transversal gates excluded); `d` is
   the round's fault distance `d_f`, hooks included, flags not counted. The step from circuits to
   the hypotheses of the theorem (Lemma 1, the grading of a round) is on paper; the theorem is
   stated in the interaction picture; constants are coarser than the paper's (`16η` for `8η`).
   Paper proof refereed (`referee_postselection_G.md`: no fatal error). Contrast: with a bath of
   unbounded memory, postselection has no threshold (In progress, section (E)).
   **An instance, so the hypotheses can be met:** `RepetitionInstance.repetition_memory_bound`
   (FT/Postselection/Repetition*, 1115 lines): the repetition memory of `d = N + 1` qubits under
   coherent bit-flip noise `I + β_i I + α_i X_i` per qubit and round, each check `Z_jZ_{j+1}`
   measured by a fresh ancilla and postselected on `+1`, with misreports `m_j Π_odd`, all
   amplitudes `≤ q`, varying from round to round; for `2(2N+1)q ≤ 1/128` and `D ≤ 1/4` the
   accepted state from `|0…0⟩` has its logical-1 part (as a minimum-weight decoder reads it, summed
   in `ℓ¹` over the syndrome sectors; an amplitude ratio, not a probability) at most `4D` times its
   no-syndrome norm; junk with logical bit 0 is not bounded (audit round 6) (`η = ρ = 8(2N+1)q`,
   `ν = 1`). Junk survives in this model, so the bound is not vacuous. `RepetitionCircuit
   .repetition_circuit_bound` (312 lines) states it for the circuit: data gates, fresh ancillas,
   two CNOTs per check, an ancilla fault `(1+c_j)I + m_jX` before readout (the misreport),
   postselection on `0` (`roundCircuit_eq`). Not covered: phase faults (the code does not detect
   them), inputs other than `|0…0⟩`, faults between the CNOTs of a check or on the CNOTs.
   **Rounds that erase wrong logical states, no limit on `M`:** `SlicedRounds.sliced_bound`
   (FT/Postselection/SlicedRounds, SlicedBound, 435 lines): when the rounds are diagonal in a
   fixed logical basis, the ideal slice good and every other slice killed (all its blocks small),
   the wrong-logical part of the accepted output is at most `(192/35)ν(τ+2)(16η)^τ` times the
   no-syndrome norm, `τ = ⌈d/2⌉`, for every number of rounds `M`; wrong logical states are erased
   by later rounds and do not accumulate (a single induction on block norms, no bootstrap). It is
   meant for cultivation-type checks with fault distance `d` counted over supports (so with the
   real-`T` fault distances of Chan et al.). The full exponent for the code sector:
   `sliced_bound_code` (same file, 439 lines in all): after an ideal final syndrome measurement,
   the accepted wrong-logical amplitude is at most `(256/25)ν(d+2)(16η)^d` times the no-syndrome
   norm, for every `M`, so the accepted infidelity is `O((16η)^{2d})`; the `ℓ¹` bound loses
   `⌈d/2⌉` only through junk sectors (AGP's final unprotected step). A toy instance with an
   erased slice, `RepetitionCheck.repetition_check_bound` (171 lines): the repetition memory with
   an ideal decoded logical check before each noisy round; after any number of rounds
   `|v(1…1)| ≤ (256/25)(N+3)(16η)^{N+1}‖(v(0…0), v(1…1))‖`, for `N = 2`, `q ≤ 10⁻⁵` a constant
   `≤ 2·10⁻⁵` (`_d3`); the wrong amplitude is not projected away (a flip of all bits), but its
   nonvanishing is not proved (audit round 8: the killed slice is exactly 0 and the ideal check
   resets the wrong slice before every round, so in effect a one-round bound). A Clifford-check
   version for general stabilizer codes, `CheckInstance.check_rounds_bound`
   (FT/Postselection/MagicCheck/{Frame,Round,Magic,Instance}, 1300 lines): for a code of
   distance 3 with a check `(1+U)/2`, `U` a weight-preserving Clifford involution preserving the
   code (the GSJ-type `H_XY` check), coherent single-qubit data faults of any form, misreports and
   faulty syndrome rounds, all coefficients `≤ q`, after any `M` rounds the accepted component of
   the code sector orthogonal to the target magic state is at most `(256/5)(64Tq)³` times its
   norm, `T = 4n + r`, no factor `M`. **The `[[7,1,3]]` instance** (`CheckSteane.steane_check_bound`,
   250 lines; Steane code, `U = H_XY^{⊗7}`): for coefficients `≤ q ≤ 1/4352` and any `M`, the
   accepted component orthogonal to the target magic state is at most `(256/5)(2176q)³` times the
   code-sector norm (frame and basis existential). **Audit round 9: both bounds are trivially
   true.** In this model the ideal check `(1+U)/2` is the last operation on the data, and on the
   code sector it is the rank-one block at the target state, so the bounded component is
   identically 0 for every `q` and `M`; the theorems are correct but say nothing (docstrings now
   say so). A nontrivial statement needs faults after the check or the check as a circuit.
   **The GSJ check circuit** (FT/Postselection/{GSJCertificate,CheckCircuit,CheckGSJ,
   CheckGSJBound}, 843 lines): the `d = 3` double-cat check of Gidney–Shutty–Jones with real `T`
   gates, as a Clifford circuit on 13 qubits with a postselected root reset and partner readout.
   `CheckGSJ.single_fault`: for each of the 606 single faults (Paulis on every qubit at every
   layer boundary, two-qubit Paulis after every CNOT), the accepted output has no component along
   any code vector orthogonal to the magic state (fault distance ≥ 2; a 606-case certificate
   checked by `decide +kernel` in 1.7 s, plus a support criterion for detection on Steane).
   `CheckGSJBound.gsj_bound`: with coherent faults of size `≤ q` at every location, `606q ≤ 1`,
   the wrong-magic component is at most `e(606q)²‖m̄‖`. The exponent 2 is tight (Chan–Strikis–
   Sun–Cai 2609.17706, not proved here). Limits: one round, exact magic input, faults on the `T`
   gates only just after `T†` or before `T`, normalization against the ideal output; the bound
   is not vacuous, **proved in Lean** (`CheckGSJWitness.wrong_pair`, 161 lines): for the two-fault
   set {X₃ mid-check, Y₇ before the `T` layer} the wrong component is `‖m̄‖/2` against an explicit
   code vector orthogonal to the magic state, so the `q²` term is attained. The accepted magic
   component is at least `(1 − e·606q)‖m̄‖²` (`CheckGSJAccepted.accepted_close`), so the wrong part
   relative to the accepted one is `≤ e(606q)²/(1 − e·606q)`. Next: the Z-flagged version
   (Chan et al. 2609.17706 Fig. 8; `cultivation_coherent_circuit.md` §11) numerically restores
   `q³` (all 218 surviving single faults and all 33 674 surviving pairs give no wrong component;
   90 pairs need the finer T-expansion test). In Lean so far (722 lines): the transcription of
   Fig. 8 cross-checked against the Crumble string and the figure; every single fault and every
   pair of distinct faults is accepted by the finer test (`FlaggedCertificate.pair_ok`, 415 416
   pairs in seven kernel chunks), the finer test is sound (`CheckFine`), and accepted fault sets
   leave no wrong magic (`CheckFlagged.wrong_eq_zero_accept`). **The `q³` theorem is proved**
   (`CheckFlaggedBound.flagged_bound`; 1170 lines in all): with coherent faults of size `≤ q` at
   the 912 locations (6 of them extra flag locations) and `912q ≤ 1`, the wrong-magic component is
   at most `e(912q)³‖m̄‖`; per-module memory peak 4.9 GB. **Tight, proved in Lean**
   (`CheckFlaggedWitness.wrong_triple`, 101 lines): three `Y` faults (on qubit 8 before the first
   CNOT layer, on qubit 11 mid-check and just after the root reset) pass every flag and give a
   wrong component of norm 8 against the same code vector as the GSJ witness, so the `q³` term
   is attained; the fault-free output is exactly `m̄` (`CheckFlaggedWitness.out_empty`). About
   1220 lines in all, after sharing the circuit and tail lemmas with the GSJ modules. Same limits
   as the GSJ bound (one round, exact magic input, faults on `T` and on measurements only as
   Pauli faults next to them). Refereed correct (`referee_flagged_check.md`; the Lean `T` layers
   are uniform `T^{⊗7}`, the paper mixes `T` and `T†`, which changes nothing in the bound or the
   witness). **Over-rotated `T` gates** (`CheckOverRotation`, 284 lines): with `T·e^{iε_j Z}` on
   every data qubit in both `T` layers (ideal CNOTs, measurements and resets), the accepted output
   is an exact expansion over the 14 rotation terms, so the flagged certificates apply, and the
   wrong-magic amplitude is at most `e(14s)³‖φ‖‖m̄‖` for `|sin ε_j| ≤ s`, `14s ≤ 1`
   (`rot_bound`); the order sin³ε is attained (`wrong_Z`: two early and one late rotation;
   numerically 28 of the 364 triples are harmful and no pair). Closest prior work: Balada
   Gaggioli–Mareček 2611.24852 (a harmlessness criterion for coherent Kraus operators, with
   fault distances for stochastic noise only); no bound in `sin ε` tied to the fault distance was
   found. **Arbitrary coherent noise at given locations** (`CheckCoherent.coherent_bound`, 405
   lines): for location operators `U_ℓ = a_ℓ·1 + Σ_k b_{ℓk} P_k` over fault terms of the
   certificate, `|a_ℓ| ≤ 1`, `|b_{ℓk}| ≤ q`, multiplied in any order at their positions, the
   wrong-magic amplitude is at most `e(Mq)³‖φ‖‖m̄‖` (`M` the number of terms, `Mq ≤ 1`); the
   circuit is multilinear in the `U_ℓ`, so no reordering is needed. **Physical instance**
   (`CheckCoherentPhys.coherent_phys`, 109 lines): a unitary at every CNOT (15 two-qubit Pauli
   terms), at every other live qubit after every layer (X, Y, Z), and an over-rotation `e^{iεZ}`
   at every data qubit next to each `T` layer, all with Pauli coefficients `≤ q`, `926q ≤ 1`:
   wrong-magic amplitude `≤ e(926q)³‖φ‖‖m̄‖`; `|a_ℓ| ≤ 1` is proved from unitarity. **Arbitrary
   unitaries** (`CheckCoherentUnitary.coherent_unitary`, 277 lines): any unitary `U_ℓ` supported
   on each location's qubits (every one-qubit unitary at the `T` locations), every Pauli
   coefficient `tr(σ_v U_ℓ)/2^15`, `v ≠ 0`, of modulus `≤ q`, `954q ≤ 1`: wrong-magic amplitude
   `≤ e(954q)³‖φ‖‖m̄‖`; the Pauli expansion is derived, not assumed. Refereed correct
   (`referee_cultivation_coherent.md`); the constant is loose (a direct count of triples gives
   `C(954,3) ≈ 1.4·10⁸` against `e·954³ ≈ 2.4·10⁹`, and only harmful triples count). Limits:
   unitary memoryless noise on the system only, noise after layers only, one round, exact magic
   input, uniform `T` layers. **Relative to the accepted state**
   (`CheckCoherentAccepted.unitary_relative`, 188 lines): Parseval for each location, the
   accepted magic component `|⟨m̄, out⟩| ≥ (1 − 954q² − e·954q)‖m̄‖²`, and so
   `|⟨φ, out⟩|·(1 − 954q² − e·954q)‖m̄‖ ≤ e(954q)³‖φ‖·|⟨m̄, out⟩|` for every code vector
   `φ ⊥ m̄`: the wrong-magic amplitude relative to the accepted magic amplitude is `O(q³)`.
   Not covered: a cultivation stage.

7. **Aliferis–Gottesman–Preskill's syndrome-class bound, eq. (80), fails as an operator bound.**
   `AGP80.eq80_operator_form_fails` (FT/Tower/AGP/SyndromeClasses): AGP (quant-ph/0504218, §11.6)
   propose to improve their threshold for local coherent noise, whose amplitude is effectively the
   square of the stochastic one, by splitting the bad fault paths of an exRec into `N` syndrome
   classes that "cannot interfere", giving `‖B⁽¹⁾‖² ≤ N(Meη²)²` (80) and `η₀⁻¹ = eM√N` (81); they
   did not attempt the bounds on `N`, `M`, and Preskill (arXiv:1207.6131) repeats the proposal.
   The recursion needs (80) for every input; on a superposition of syndromes, faults of different
   classes write the same record on different branches and add coherently: two faults of norm `η`
   in different classes whose sum has norm `2η` (three qubits, the record an orthogonal register).
   `AGP80.norm_add_sq_of_definite`: for inputs of definite syndrome the norms do add in quadrature,
   so (80) is right there. On paper (docs/paper-gaps/agp05_syndrome_classes.tex, not formalized):
   restricting the quadrature to paths with no fault in a leading EC is valid, and the class of
   faults invisible inside the exRec forces `M ≥ M₀`, so the gain is a constant factor and the
   threshold for coherent noise stays quadratic in this framework. For a simplified Steane CNOT
   exRec (docs/research/limits/agp_syndrome_classes.md, numerics): 138747 malignant Pauli pairs, 69% of
   them touching a leading EC, largest class `M₀ = 2016`; the valid form gains at most a factor
   1.40 in `η₀`. A proposal, not a conjecture;
   the counterexample is small. No linear threshold is claimed either way.

## B. Large improvements or new regimes

7. **Cluster decoders cannot correct more than `O(log d)` errors on quantum LDPC codes, and need
   a topological hypothesis to do better.**
   `ClusterGrowth.QuantumLimit.limit`: CSS codes with checks of weight at most 5, qubits in at most
   3 checks of each type, both distances `d`, and an error of weight `O(log d)` on which every
   output of a cluster decoder is a logical error; `ClusterGrowth.QuantumLimit.limit_growAll`
   covers Algorithm 1 of Delfosse–Londe–Beverland (arXiv:2103.08049) as printed.
   `ClusterGrowth.prob_fail_le_of_narrow`: an exponent linear in `d` when small connected kernel
   vectors are trivial, which holds for the surface code (`ClusterGrowth.prob_surface_fail_le`).
   Not proved: decoders that grow clusters in the order of soft information are not covered, and
   the counterexample does not contradict the source, which proves a bound for specific families.
   `ClusterGrowth.prob_spacetime_fail_le`: the threshold also with noisy syndrome measurement.

8. **The renormalization group decoder of Bravyi and Haah: exponent between `log₆ 3` and `2/3`, not
   `log₁₀ 2`.**
   `RGDecoder.RGCode.prob_fail_le` and `RGDecoder.torus_prob_fail_le`: failure
   `|X| (K p)^(((Lt - 2)/6)^(log₆ 3))` for codes with topological order at scale `Lt`, under local
   stochastic noise; the source's exponent is `log₁₀ 2 ≈ 0.30` (arXiv:1112.3252, appendix), here
   `log₆ 3 ≈ 0.61`. `RGDecoder.Toric.toric_prob_fail_le` instantiates it for the 2D toric code.
   `RGDecoder.Toric.toric_exists_error_forall_fail_rpow`, `RGDecoder.Toric.toric_prob_fail_ge`: on
   the toric code with `L = 3 · 2^(3m+3)` an error on `Lt^(2/3)` sites defeats every run (the Cantor
   pattern of Hutter–Loss–Wootton, arXiv:1410.4478, who argue heuristically for `2/3`), so the
   exponent of this decoder lies in `[0.613, 0.667]`. `RGDecoder.SpaceTime.spaceTime_prob_fail_le`:
   with noisy syndrome measurement (toric code memory, up to about `2L/3` noisy rounds and a perfect
   final readout, the decoder run on the space-time history) the same exponent `log₆ 3`; the source
   assumes perfect syndromes. `RGDecoder.Cubic.cubic_prob_fail_le`: Haah's cubic code, for every
   `L ≥ 6`, with failure `L³ (K p)^(((L/3 - 2)/6)^(log₆ 3))` for X errors; the topological-order
   conditions (`RGDecoder.Cubic.tqo_one`, `RGDecoder.Cubic.tqo_two`), which the source only cites,
   are proved by a polynomial version of the broom argument; the cubic code is the source's main
   application, so this is its threshold theorem with the larger exponent;
   `RGDecoder.Cubic.cubic_memory_prob_fail_le`: arbitrary Pauli errors, X and Z decoded separately,
   failure at most twice that bound. Not proved there: the number of encoded qubits.
   `LogBarrier.Code.barrier`: Bravyi–Haah's logarithmic energy barrier (arXiv:1105.4159,
   Theorem 1) for one CSS half on a finite space, from the topological-order conditions and the
   no-strings rule with diameters at most `Λ`, with an explicit cluster matching in place of the
   source's Proposition 1, so the bound does not depend on the maximal number of defects.
   `RGDecoder.Cubic.cubic_barrier`, `RGDecoder.Cubic.cubic_barrier_log`: the logarithmic energy
   barrier of Haah's cubic code (the source's main application, known): every walk of single-qubit
   Pauli steps to a nontrivial logical operator passes an energy above `log₂₀ L − 1` (`L ≥ 100`),
   for X and Z errors; the no-strings rule is proved with `α = 7` (the source cites `α = 15`) by a
   new argument, a charge map into `F₄[t]` whose order at `t = 0` separates cancelling charges.
   The source's Lemma 2 and Proposition 1 have gaps, recorded in
   `docs/paper-gaps/bh11_energy_barrier_lemma2.tex`. `RGDecoder.Cubic.cubic_barrier_theta`: for
   `L = 2^n`, `n ≥ 7`, the X-type barrier lies between `log₂₀ L − 1` and `12n + 4`, so it is
   `Θ(log L)` with explicit constants on both sides (the upper bound is the source's fractal
   operator, with a cruder count than its `4n + 4` and a new parity proof of nontriviality).
   `RGDecoder.Cubic.cubic_barrier_isolated_log`: the source's Theorem 2 for a single defect: making
   one defect with no other defect within `R` costs more than `log₂₀ R − 2` defects on the way
   (`1000 ≤ R ≤ L`). `RGDecoder.Cubic.logb_lt_pauliBarrier`: the same lower bound for the library's
   barrier of Z-type logical operators (Zhao's notion). Not done: Theorem 2 for general charged
   clusters; Theorem 3, whose printed proof (Appendix B) is a sketch; the upper bound when `L` is
   not a power of 2, and for Zhao's notion.
   Not proved: the exact exponent; the source assumes `Lt ≤ L/2`, here
   `3 Lt ≤ L`; windowed decoding for longer memories; noise is per space-time site.

9. **Cluster decoders of general LDPC codes have a threshold when the distance is polynomial.**
   `ClusterGrowth.prob_fail_le`: a constant threshold for every family of bounded degree with
   `d ≥ n^α`, for any choice of solutions inside the clusters; `ClusterGrowth.prob_active_le`:
   `O(log n)` rounds. Delfosse–Londe–Beverland (arXiv:2103.08049) leave the threshold open.
   `ClusterGrowth.Limit.limit`: the exponent `log d` cannot be improved in general, shown by a
   classical code (item 7 gives the quantum limit).
   `ClusterGrowth.prob_spacetime_fail_le`: the same with noisy syndrome measurement.
   `ClusterGrowth.prob_logicalFail_of_spread_le_cluster`, `ClusterGrowth.gallager_bitFail_le_cluster`,
   `ClusterGrowth.gallager_phaseFail_le_cluster`: under circuit noise (depth-bounded extraction
   circuits with any schedule, hook errors included, from the library's formalization of Gottesman's
   arXiv:1310.2984), a positive-rate family of hypergraph products of Gallager codes has a threshold
   for the cluster decoder, which is efficient. Gottesman uses minimum-weight decoding, which he
   notes is not necessarily efficient; Fawzi–Grospellier–Leverrier (arXiv:1808.03821) have an
   efficient decoder that needs expansion; Kovalev–Pryadko (arXiv:1208.2317) treat code capacity
   with maximum-likelihood decoding.
   `ConstantOverhead.GallagerHGP.gallager_css_cluster_constant_overhead`: the same decoder in the
   library's constant-overhead composition (circuit noise with hook errors, overhead at most `10κ`
   physical qubits per logical qubit), so constant overhead with an efficient decoder for these
   codes; as in the library's version of Gottesman's theorem, the exactness of each stage of the
   computation without faults in bad sets is a hypothesis, and the threshold depends on the depth
   exponent.
   Not proved: only unsolvable clusters grow, unlike the printed Algorithm 1; the threshold is
   astronomically small; polynomial running time of the decoder is not formalized; that the
   noiseless circuit measures the stabilizers is not formalized.

10. **Real-time local decoding with measurement errors, exponent `1` in `L`.**
   `LocalDecoder.Memory.prob_memory_fail_le`: a cellular automaton with one update per round and no
   backlog, failure `(T+1) L^D (r^L + r^(R+1))`; earlier local decoders in real time have
   `exp(-c L^β)` with an unspecified `β > 0` (Lake, arXiv:2510.08056; Selub–Bhardwaj–Lake,
   arXiv:2609.11457). `LocalDecoder.Memory.prob_window_memory_fail_le`: latency `6R`.
   `LocalDecoder.Memory.small_memory`, `LocalDecoder.Memory.loglog_memory`: a hierarchical streaming
   decoder with latency below `7L` reaches failure `exp(-Ω(L))` with `O(L^ε)` bits per site for every
   `ε > 0`, and `exp(-Ω(L/polylog L))` with `O(log log L)` bits per site; here memory is the
   logarithm of the number of states of the whole decoder, averaged over sites, with unbounded
   computation per round and a clock, so this is an information-theoretic statement, not an
   automaton; `L` has a special form. `LocalDecoder.Memory.site_memory_root`,
   `LocalDecoder.Memory.site_memory_subpolynomial`: the same failure `exp(-Ω(L))` with
   nearest-neighbour machines and `O(L^(1/a))` bits on every single site, for every `a`, or
   `L^{o(1)}` bits with a loss `L^{o(1)}` in the exponent. `LocalDecoder.Memory.gate_memory_root`:
   the same with `O(L^(1/a))` gates per site and round in a Boolean-circuit cost model.
   `LocalDecoder.Memory.polylog_memory`: failure `exp(-c L^(1-1/a))` for every `a`, so every
   exponent `β < 1` in `exp(-c L^β)`, with `O(log² L)` bits on every site and `O(log L)` gates per
   site and round; the circuits may depend on the site and the round, with a common clock, gates
   are error-free and `L` has a special form, so this is a space- and time-dependent automaton,
   not a translation-invariant one. `LocalDecoder.Memory.Async.async_memory`: the same without a
   clock, with one rule at every site and every event, for every activation order fixed before the
   faults (marching soldiers of Berman–Simon, as Lake uses; positions and a round counter are still
   stored, so initial states are not translation invariant). `LocalDecoder.Memory.uniform_fails`:
   a fully translation-invariant machine on a torus of even side fails on some straight chain of
   `L/2` errors, so it cannot always end without syndrome; this does not exclude failure
   `exp(-Ω(L))`. Paletta, arXiv:2603.02328, is numerical (a translation-invariant signal rule with
   `O(log d)` stacks and a final global matching); neither statement implies the other.
   `LocalDecoder.Memory.Invariant.invariant_memory_linear`: a fully translation-invariant machine
   (one initial state, one rule, one output function, no positions or counters) on the
   `D`-dimensional torus, for every number of rounds, with failure `(T+1) L^D exp(-A L/60)` under
   local stochastic noise of rate `exp(-A)`, `A ≥ 960(D+1)`, with `O(L^(D+1))` bits per site; the
   correction inside a cluster is chosen once per translation orbit. Selub–Bhardwaj–Lake
   (arXiv:2609.11457) have translation-invariant decoders with far less memory and an unspecified
   exponent; neither statement implies the other. The output function is chosen, not an explicit
   circuit; updates are synchronous.
   `LocalDecoder.Sweep.polylog_invariant_memory`: for the repetition code with measurement errors
   (`D = 1`), one explicit translation-invariant machine with at most `(log₂ L)²` bits per site and
   latency at most `L` has failure `(T+1) L exp(-A L^(1/6)/6)` for every `T`, under local
   stochastic noise of rate `exp(-A)`, `A ≥ 46`: invariance, polylogarithmic memory and an
   explicit exponent together, in one dimension (carriers sweep each cluster from its left end,
   level by level; probability by Bravyi–Haah chunks). Lake (arXiv:2510.08056) and
   Selub–Bhardwaj–Lake cover the toric code with an unspecified exponent; no search for explicit
   exponents of one-dimensional invariant decoders was made.
   `LocalDecoder.Sweep.toric_invariant_memory`: the same in two dimensions, for one error type of
   the toric code with noisy outcomes: for every `L ≥ 5000` one explicit translation-invariant,
   clock-free machine with at most `2(log₂ L)²` bits per site and latency at most `L` has failure
   `(T+1) L² exp(-A L^(1/7)/7)` for every `T`, under local stochastic noise of rate `exp(-A)`,
   `A ≥ 92` (a wave from the first charge gathers each cluster into one column, which the
   one-dimensional level then removes). Selub–Bhardwaj–Lake prove `exp(-c L^α)` for invariant
   toric and surface code decoders with memory down to `poly(log log L)` and unspecified `α`;
   Balasubramanian–Davydova–Lake (arXiv:2412.19803) have an explicit exponent near 0.018 without
   invariance, under circuit-level noise. What is new here is the explicit exponent with
   invariance and the formal proof; the literature search was short.
   `LocalDecoder.Sweep.toric_invariant_memory_joint`: both error types at once (two copies, any
   Pauli error at a faulty qubit, arbitrary correlation between the types), failure at most
   `2(T+1) L² exp(-A L^(1/7)/7)`. `LocalDecoder.Sweep.Circuit.circuit_invariant_memory`: the same
   under circuit-level noise in the Pauli-frame model of the standard extraction circuit (ancilla
   per check, four CNOT layers, faults on preparations, gates, measurements and idle qubits,
   ancilla errors spreading to data), rate `exp(-A)`, `A ≥ 828`, failure at most
   `2(T+1) L² exp(-A L^(1/7)/63)`. `LocalDecoder.Sweep.Circuit.physical_invariant_memory`: the same
   on Hilbert space, through the library's toric extraction circuit: except with that probability,
   every encoded state is restored up to a phase for every Pauli error (and superposition of Pauli
   errors) at the faulty locations and every record. Noise is a distribution over sets of faulty
   locations, not a channel; encoding, the last measurement and the correction are ideal;
   processors are fault-free. `LocalDecoder.Sweep.Circuit.pauli_channel_memory`: with independent
   Pauli channels at every location, the decoded state is within trace distance
   `2(T+1) L² exp(-A L^(1/7)/63)` of the encoded one. `LocalDecoder.Sweep.Circuit.general_channel_memory`:
   for arbitrary independent channels at every location, coherent ones included, whose Pauli-basis
   matrix is within `exp(-A)` of the identity (`A ≥ 2526`, `L ≥ 5000·128^20`), the trace distance is
   at most `2(T+1) L² exp(-A L^(1/140)/8)` (bad boxes of a fixed grid replace chunks, since signed
   contributions forbid the union bound). `LocalDecoder.Sweep.Circuit.cluster_channel_memory`: the
   same with exponent `1/7`, `A ≥ 578`, `L ≥ 5000`, bound `128 T L² exp(-A L^(1/7)/8)`, the exponent
   of the local-stochastic case, by a cluster decomposition of the faults (a point surviving `j`
   levels has `2^j` faults of one cluster near it) and the signed cluster bound. No earlier proof
   for a local decoder of a topological code with general channels at all extraction locations was
   found in a short search; arXiv:2412.19803 and Selub–Bhardwaj–Lake (arXiv:2609.11457) say without
   proof that their methods should extend to coherent noise. No reference system, ideal preparation
   and last measurement, fault-free processors. `LocalDecoder.Sweep.Circuit.reference_channel_memory`:
   the same with a reference system of any finite dimension.
   `LocalDecoder.Sweep.Circuit.bath_memory`: the same machine with all locations in all rounds
   acting one after the other on one common environment of any finite dimension, each within
   `exp(-A)` in operator norm of an isometry acting on the environment alone; trace distance at most
   `192 T L² exp(-A L^(1/7)/8)`, independent of the environment's dimension. Not the Hamiltonian
   model of Aliferis–Gottesman–Preskill or Aharonov–Kitaev–Preskill (no simultaneous interactions,
   no couplings between distant qubits). Known for concatenated codes (Terhal–Burkard, AGP, AKP,
   Ng–Preskill); no earlier proof for a topological code was found.
   `LocalDecoder.Sweep.Circuit.hamiltonian_memory`: the same with simultaneous interactions: in each
   of the 7 noise periods of a round the qubits and one common environment evolve under
   `1 ⊗ H_B(t) + Σ_l H_l(t)`, continuous in `t`, each `H_l` on the qubits of location `l` and the
   environment with norm at most `exp(-A)`; same bound. This is the local-coupling Hamiltonian model
   of Aliferis–Gottesman–Preskill (quant-ph/0504218, for concatenated codes) for the toric code with
   a local decoder. Not covered: noise during gates of finite duration (ideal operations are
   instantaneous between the periods), infinite-dimensional environments, a noisy final
   measurement, a faulty decoder.
   `LocalDecoder.Sweep.Circuit.power_law_memory`: the same bound when all pairs of locations of a
   noise period interact through the environment with norm at most `λ (1 + dist)^(-α)`, for every
   `α > 2`, if `512 λ Σ_r (r+1)^(1-α) ≤ exp(-2A)`; the condition on `λ` does not depend on `L`. The
   amplitude bound is that of Aharonov–Kitaev–Preskill (quant-ph/0510231, for concatenated codes);
   no earlier proof for a topological code with power-law couplings was found in a short search
   (Hutter–Loss, arXiv:1402.3108, treat the surface code with a bosonic bath and unbounded
   couplings, outside this theorem). Nothing for `α ≤ 2`; `λ` is very small.
   `LocalDecoder.Sweep.Circuit.gate_pair_memory`, `gate_power_law_memory`: the same bounds with
   noise during the CNOT layers: the gates are made by Hermitian, continuous two-qubit Hamiltonians
   of any size, acting for unit time together with the noise, which may differ from round to round
   (`cnotPulses`: they exist). Preparations and readouts remain ideal and instantaneous. Noise during
   gates is part of the models of Aliferis–Gottesman–Preskill and Aharonov–Kitaev–Preskill for
   concatenated codes.
   `LocalDecoder.Sweep.Circuit.power_law_no_memory`, `power_law_no_machine`: the converse for
   `α ≤ 2`: for every `λ > 0` and all large `L` there are pair couplings of norm at most
   `λ (1 + dist)^(-α)` (each a product of Pauli operators on two different qubits and an operator
   on a one-qubit environment) under which two orthogonal code states give the same data state for
   every record string, so every recovery fails for one of them with trace distance at least `1/2`.
   So `α = 2` is the exact boundary for this circuit and this worst-case class. The couplings are
   chosen by an adversary; nothing is claimed for a natural interaction such as `Σ d^(-α) Z_i Z_j`;
   asymptotic only (at `α = 2`, `L` must grow exponentially in `1/λ`). Aharonov–Kitaev–Preskill
   prove `α > D` sufficient and do not pose `α ≤ D`; Fowler–Martinis, arXiv:1401.2466, give the
   heuristic for stochastic noise; no earlier proof was found in a short search.
   `LocalDecoder.Sweep.Circuit.gaussian_memory`, `ball_covariance_ge` (FT/LocalDecoder/SweepingMachine/Environment/GaussianMemory,
   FieldCorrelation, ScaleEvents): a proof, for all distances and noisy syndrome extraction, of a
   mechanism visible in Klesse–Frank (quant-ph/0505153: one common Gaussian variable, perfect
   correction, random CSS codes; no threshold at fixed variance, scalable correction when the
   variance falls as a power of the size); it gives an example of fault tolerance below the
   criterion `D + z < 2δ` of Novais–Mucciolo–Baranger (arXiv:0710.1624, who ask for "any example"
   either way), for a classical field and a memory. The renormalization is of the type of
   Muirhead–Severo (arXiv:2206.10723), whose theorems give no decoder and suggest the exponent
   `min(δ, 1/12)` is not optimal. The noise
   is a classical Gaussian field on space-time, a sum of independent fields of range `128^i/4` and
   standard deviation at most `λ 128^(-δ i)`; given the field, each location independently has a
   Pauli error of any type with probability `sin² φ`. For every `δ > 0` and `A ≥ 2` there is a
   threshold for `λ`, independent of `L`, `T` and the number of scales, below which the same local
   machine keeps the encoded state within `(T+1) L² exp(-A (L/5000)^κ)`, `κ = min(δ, 1/12)`,
   averaged over the field. For averages over balls the correlation at space-time distance `d` is
   at least `λ² (1024(d+1))^(-2δ)/2048`, so for `2δ ≤ 3` the field violates the criterion. A
   memory, not computation; a classical field with random Pauli errors, not their quantum bosonic
   bath (no commutator, so no bath-mediated interactions; `power_law_no_memory` shows those can
   destroy a memory); correlations must decay in time; ideal last measurement and decoder; tiny
   threshold; only a lower bound on the correlations. Related, none a proof of this: Clader et al.
   (arXiv:2101.11631: Gaussian rotation angles equal on all qubits give no threshold, heavy tails
   make codes fail, so both the decay and the Gaussian tail are used here); Sriram et al.
   (arXiv:2409.03325, statistical mechanics: rare events raising the error rate on the whole patch
   at a fixed rate in time destroy the threshold; here large fluctuations are much rarer); Aitchison
   et al. (arXiv:2611.26506, random error rates). No earlier proof found in a longer search (which
   cannot exclude one). The multiscale recursion
   (`ScaleEvents`) applies to any noise whose faults have finite-range causes on scales `128^i` of
   small probability.
   Toward the quantum bath (`docs/research/baths/quantum_dephasing_bath.md`, route B):
   `LocalDecoder.Sweep.Circuit.field_kick_memory` (FT/LocalDecoder/SweepingMachine/Environment/KickMemory) replaces the random Paulis
   by coherent kicks `exp(-iφZ)`, forced (any strength, any noise) where `|φ| > η` and of rate `q`
   elsewhere, with coherent period terms in place of the commutator, and bounds, at a fixed scale
   `K`, the trace distance of each field realization by a function `g` whose mean is at most
   `#locations·exp(-Aβ^{20K+1}) + 18(T+1)L² exp(-(A/(2β^19))β^{20K})`;
   `field_kick_memory_scaled` (FT/LocalDecoder/SweepingMachine/Environment/KickMemoryScale): for `L ≥ 5000·128^19` one local machine
   keeps the field-averaged state within `(#locations + 18(T+1)L²) exp(-c (L/5000·128^20)^κ)`,
   `κ = min(δ, 1/140)`, assuming the state's entries are measurable in the field
   (`Matrix.traceDistance_integral_le`: trace distance to an entrywise average);
   `field_kick_memory_hamiltonian` (FT/LocalDecoder/SweepingMachine/Environment/KickMemoryHamiltonian): the same bound when each
   period is generated by system–environment Hamiltonians, the terms at forced slots (any strength)
   acting before the others (a Trotter-type split, exact when they commute) and the others of norm
   at most `q`. Not proved: deriving that split and the field statistics from a microscopic bath;
   measurability in the field is a hypothesis. Constants astronomical.
   `LocalDecoder.Sweep.Circuit.commuting_bath_dephasing_memory` (FT/LocalDecoder/SweepingMachine/Environment/DephasingBathMemory, with
   WeylClassical, CommutingBathMemory, DephasingPeriods): the same machine and bound for a quantum
   Gaussian bath whose couplings commute at all times (`Im⟨f_l, f_m⟩ = 0` for all locations), with
   the bath traced out: by `reducedState_eq_mean` such a bath acts on the data exactly as a classical
   Gaussian field with the same covariance, so here the field statistics are derived, not assumed,
   given the period form `e^{-iθ(z)} W(f_z)` (dephasing kicks and bath-mediated Ising terms `J`
   with `Σ_s (|J_ls| + |J_sl|) + 2η ≤ q²`), which is cited data (Reina–Quiroga–Johnson 2002,
   Novais–Baranger 2006). The covariances must be of the multiscale form of `gaussian_memory`
   (named hypothesis `CouplesAsScaleField`, correlations as slow as `r^{-2δ}`). Not covered: the
   non-commuting bath (the core of Novais–Mucciolo–Baranger), a general spectral density, deriving
   the period form from a bath Hamiltonian, noise in the data-idle period (scope restriction).
   `LocalDecoder.Sweep.Circuit.random_sign_memory`, `random_sign_power_law_memory`
   (FT/Hamiltonian/BosonicBath/SignExpansion, FT/LocalDecoder/SweepingMachine/Environment/RandomSigns): coherent pair couplings `ε g P_s P_s'` with independent
   uniform signs `ε = ±1`, new for every pair and every period, no environment; for the state
   averaged over the signs, the same machine works for `|g| ≤ λ (1+d)^(-α)` with every `α > 1`,
   where `power_law_no_memory` excludes `α ≤ 2` for adversarial couplings (with a one-qubit
   environment, so not exactly the same class). The averaged noise is stochastic with pair errors
   of probability `sin² g ≈ λ²(1+d)^(-2α)` (the main step, `average_sign`); `α > D/2` is the
   summability of probabilities, the expected stochastic analogue of the AKP condition `α > D`
   for amplitudes. A useful but expected result. Not covered: quasi-static signs (the usual
   disorder case), typical sign choices (on paper only, through the infidelity). The converse,
   `random_sign_no_memory` and `tendsto_eta_zero` (FT/LocalDecoder/SweepingMachine/Environment/RandomSignFailure, 855 lines; paper
   refereed, `referee_zero_mean_field.md`): for every `λ > 0` and `α < 1`, couplings in the same
   class (`Z_sZ_s'`, `g = min(λ,1/2)(1+d)^(−α)`) make the sign-averaged state of one data period
   from `ψ` and from `Z̄ψ` (orthogonal code states, `L ≥ 2`) differ by at most `η_L → 0` in trace
   distance, so every positive trace-preserving recovery fails for one of them with probability
   at least `(1 − η_L)/2`. So in `D = 2` the dichotomy is sharp at `2α = D` up to `α = 1`, which is
   open. Elementary. The full circuit and fidelity form are in Lean too
   (`random_sign_no_memory_circuit`, `random_sign_no_memory_fidelity`, FT/LocalDecoder/SweepingMachine/Environment/RandomSignCircuit,
   496 lines): a coupling in the class acting in the data period of the sixth step only; for
   every machine, every number of rounds `T + 1 ≥ 1` and every recovery, the two outputs are
   within `η` and one input is lost with probability at least `(1 − η)/2`. The dichotomy in one
   statement, `random_sign_no_uniform_memory`: for `α < 1` no error bound `ε_L → 0` holds
   uniformly over the class and the code states, even with one round and a machine chosen for
   each `L`; its docstring states memory for `α > 1` (small `λ`), failure for `α < 1`, and
   `α = 1` on paper. Audited (`audit_vacuity_2026-12-25.md`, round 5): same
   noise class as the memory theorem, genuine orthogonal code states for every `L ≥ 2`, nothing
   hidden in `min(λ,1/2)`, `max α 0`; the convergence `η_L → 0` is very slow near `α = 1` or for
   small `λ`. The full circuit follows from a witness supported on the data period (then
   extraction is ideal and the rest is a sign-independent channel); "sharp" means sharp for this
   circuit and noise class, not for every scheme. The critical case `α = 1` (paper only;
   refereed, `referee_critical_random_sign.md`: correct, no gap, BJR's hypotheses checked in the
   original; four wording and constant fixes): it fails too, for every `λ > 0` (capped
   couplings), so for small `λ` the random-sign threshold of the toric code is exactly `α = 1`
   (for `α > 1` and large `λ` nothing is known); the activated-pair graph is reduced to
   long-range percolation at `s = D` and a winding open circuit of both classes is built by
   block clusters (citing Bollobás–Janson–Riordan, math/0504589, Thm 3.1, for a truncated
   kernel), sprinkling over dyadic scales and planar duality; no rate.
   `traceDistance_corrected_le_of_linked`
   (FT/Counting/FaultClusters/LinkedSets): any decoder whose failures need a linked set of `n₀` faults (clusters with
   polynomial gaps) keeps the stochastic exponent `n₀` under arbitrary independent channels; applied
   to the Bravyi–Haah renormalization-group decoder (`RGDecoder.css_channel_le`,
   `RGDecoder.Cubic.cubic_channel_le`, ideal syndromes). For the cubic code a threshold under such
   channels is known for minimum-weight decoding with a better exponent (Han et al.,
   arXiv:2609.20537, Theorem 19); the new part is the renormalization-group decoder.
   `LocalDecoder.Memory.additive_fails`: every additive machine (linear states, rule and
   corrections) fails with probability at least `p` for independent faults of rate `p ≤ 1/2`, with
   any memory, latency, position or clock dependence; a restriction on the rules, not a memory
   bound. Not proved: any memory lower bound (the literature searched states none and poses none);
   updates are synchronous.
   `RingParity.mass_ge`: on a ring, a sum of functions of adjacent blocks is wrong about the logical
   bit with probability bounded below independently of the number of blocks.

10b. **A local memory under uniform long-range `ZZ` crosstalk, for every `α > 1 = D/2`.**
   `LocalDecoder.Sweep.Circuit.random_frame_memory`: for every `L ≥ 5000` one translation-invariant
   machine without clock (at most `2 (log₂ L)²` bits per site) keeps the 2D toric code when in every
   round the data qubits carry the `Z` errors of `exp(-i Σ J_ab Z_a Z_b)` taken between a fresh
   random `X` frame and its inverse, with couplings of any signs (all equal allowed) and
   `|J_ab| + |J_ba| ≤ λ(1+d)^{-α}`, plus any other local stochastic Pauli noise of rate `p`. For
   `α > 1` and small `λ`, `p` (conditions independent of `L` and `T`) the trace distance to the
   encoded state is at most `(T+1) L² exp(-A (L/5000)^{1/(7q)} / 2)`. The frames turn amplitudes
   into probabilities, so `Σ J²` must converge rather than `Σ |J|`: Aharonov–Kitaev–Preskill's
   threshold for such Hamiltonian noise needs `α > D` (no frames). `PairPhases.twirl_pairUnitary`:
   the twirled evolution is the Pauli channel with probabilities `errorProb J`.
   `PairPhases.sum_errorProb_superset_le`: `P(E ⊇ S) ≤ (e R)^{|S|}`, which is not a local
   stochastic bound for dense `S`; `sum_physicalFails_le_of_spread` runs the memory for any noise
   with such a bound on sparse tree-like `S` only, which may serve for other correlated noise.
   Paper proof checked by an independent referee with numerics (`docs/research/lake/local_decoders.md`,
   Statement 32). `random_frame_hamiltonian_memory` states the same bound for the circuit itself:
   at the end of every round the data qubits evolve with `exp(-i Σ J_ab Z_a Z_b)` between fresh
   uniform bit flips and the same flips (`frameState_eq` identifies its decoded state with the one
   for the Pauli law `frameLaw J R`). The frames are applied without faults, and there is one
   waiting period per round. Not covered:
   no frames, ancilla couplings, an environment, `α ≤ 1` (failure there is not proved). The exponent
   condition uses `α − 1` where the paper has `2α − 2`. Novelty: nothing found in three searches.

10a. **The memoryless sweep rule of the 3D toric code has a threshold with measurement errors.**
   `SweepRule.sweep_threshold` (FT/LocalDecoder/SweepRule, about 2800 lines): 3D toric code on the periodic
   cubic lattice, `L ≥ 8`, Z errors (loop sector). Every round has new errors, one noisy
   measurement of every check and one application of the Kubica–Preskill sweep rule in one of the
   eight directions (the rule is free at records it never sees and may change from round to round
   within the fixed direction). Faults on data and records jointly local stochastic with rate
   `p ≤ (126·750^100)^(-28) ≈ 10^(-8110)`. After `T` noisy rounds and `L` clean rounds the errors are
   a stabilizer except with probability at most `T L³ (p/p₀)^(⌊L/4⌋/2800)`.
   Vasmer–Browne–Kubica (arXiv:2004.07247) ask for a threshold of the sweep rule with measurement
   errors and say that their technique seems to break down; Kubica–Preskill (arXiv:1809.10145)
   prove the rule without measurement errors. This answers the question for the periodic cubic
   lattice, not for their rhombic dodecahedral lattice with boundaries. `SweepRule.System.reg_cluster`
   is a lattice-independent form of Gács's proof of Toom's theorem.
   Not proved: X errors (point-like syndrome, no sweep rule), changing directions and the rhombic
   dodecahedral lattice (paper only, `docs/research/lake/local_decoders.md`, Statement 34), boundaries
   (the proof breaks there), circuit noise, `d = 4`. The threshold is an existence result only.
   Ponarovsky (arXiv:2610.38847, unrefereed) claims a stronger theorem in `d = 4` whose method
   probably covers this case.

10c. **Toom-type local rules for toric codes in every dimension, and the 4D toric code in both
   sectors, with measurement errors.** `SweepRule.Dim.threshold` (FT/LocalDecoder/SweepRule/HigherDimension, about 2200
   lines): the toric code on `(ℤ/L)^d`, `d > 0`, qubits on 2-faces, checks on edges; in every round
   new errors, one noisy measurement of every check and one application of a rule of the class
   `IsEroding` (a face is flipped only if both its forward edges are marked; a vertex whose marked
   edges are all forward loses all of them; the rule may change from round to round); faults on
   faces and records jointly local stochastic with rate `p ≤ p_d`: after `T` noisy and `L` clean
   rounds the errors are a boundary except with probability at most
   `T L^d (p/p_d)^(⌊L/4⌋/c_d)`. `threshold_both`: for `d = 4` both sectors at once (the second as
   the first sector of the dual lattice, records on 3-cells), one joint distribution on all faults.
   `threshold_toomRule`: the same for the rule "flip a face iff both its forward edges are marked",
   which Drechsler–Oreg–Aharonov (arXiv:2610.05589, Definition 6.2) attribute to Ahn's thesis
   (2004, not read here) and whose failure estimate (their Proposition 6.4) they import without
   proof; ours has the form `T × (clean-round bound)` with `L` clean rounds rather than their
   per-round form with a decoder. Dennis–Kitaev–Landahl–Preskill (quant-ph/0110143, §X) argue a
   threshold for an isotropic random rule by a heat-bath analogy; that rule is not in the class
   and is out of reach of the method. Ponarovsky (arXiv:2610.38847v3, Theorem 6.3) claims a 4D
   memory for another sweep rule with fault-free cycles (no separate measurement errors). Not
   proved: circuit noise in syndrome extraction, gates, other wall directions (by reflection, not
   formalized); `Y` errors count as two faults, so depolarizing noise of strength `p` needs the
   theorem at rate about `√p`; tiny constants.

10d. **Sweep rules with changing directions: a period of order `log L` is necessary and sufficient
   for a threshold, on the 3D torus.**
   `SweepRule.Balanced.no_threshold` (FT/LocalDecoder/SweepRule/Balanced*, 652 lines): the same sweep-rule
   memory as `SweepRule.sweep_threshold` (the 3D toric code with perfect or noisy measurements, any
   rule `IsSweep` in the direction of the round), but with directions that change so that the
   times of opposite directions in a plane differ by at most `m` at every time. For every
   `0 ≤ p ≤ 1` there is a local stochastic noise of rate `p`, with perfect measurements, such that
   after `T` rounds the errors are a complete plane (a logical operator without syndrome) and stay
   so without noise, with probability at least `1 − L²(1 − p^(16m+8))^T` (the tile is the boundary
   of an octagon, at most `16m + 8` faces). The key step
   (`Covers.step`) is deterministic: in the plane the rule is monotone, a round only displaces the
   diagonal sides of an octagonal tile, and unions of tiles never shrink. `no_threshold_periodic`:
   the eight directions in any fixed order, `τ` rounds each: for
   `T ≥ p^(−(32τ+8))(2 log L + log(1/ε))` the errors are not a stabilizer with probability
   `≥ 1 − ε`, after any number of clean rounds. So with a constant period the memory time is
   `O(log L)`, while a fixed direction has a threshold (`sweep_threshold`, item 10a).
   **The other half, also in Lean:** `SweepRule.slow_threshold` (FT/LocalDecoder/SweepRule/Schedule): if every
   direction is kept for at least `τ` rounds before it changes (any order, blocks of any length),
   `L ≥ 8` and `p ≤ p₀`, the errors after `T` noisy and `L` clean rounds are not a stabilizer with
   probability at most `T L³ (p/p₀)^(min(τ, L/4)/56000)`; `slow_threshold_log`: so `τ` and `L/4`
   of order `log(TL³/ε)` suffice for failure `≤ ε`. So for the same rule a period of order
   `log(LT)` is enough. `Balanced.no_threshold_sublog`: if `(32τ + 8) log(1/p) ≤ a log L`, the
   memory is lost after `L^a (2 log L + log(1/ε))` rounds, so for `τ = o(log L)` the memory time is
   below every power of `L` at every fixed `p`. So a period of order `log L` is necessary and
   sufficient, up to constants (which are far apart); necessity is shown for periodic and balanced
   schedules, not for unbalanced schedules with short blocks. Constants
   are tiny (`p₀ = (126·750²⁰⁰⁰)^(−28)`); data and record noise only, no circuit noise; the proof
   is shorter than the paper proof of extension (1) and its sketch is not refereed (the theorem
   does not depend on it). Vasmer–Browne–Kubica (arXiv:2004.07247) change directions to handle
   boundaries and simulate independent noise; this says nothing about independent noise.
   Refereed on paper (`referee_statement37.md`: no error, independent torus simulation).

10e. **The toric code with Toom's rule, asynchronous: a threshold uniform in the update rate, so a
   time-independent local memory in the limit.** `SweepRule.Dim.async_threshold`
   and `async_threshold_both` (FT/LocalDecoder/SweepRule/Async, about 2690 lines): on `(ℤ/L)^d`, `d ≥ 2`, qubits on faces, in each small
   step every face is active with probability `q`, independently of everything else, and an active
   face flips if both its forward edges are marked; errors are local stochastic with rate `p`.
   There are `p₀ > 0`, `Δ`, `b`, `L₀` depending on `d` only such that for `L ≥ L₀`,
   `0 < q ≤ 1/2`, `p ≤ p₀ q` and `T = M⌈Δ/q⌉` steps, a fixed decoder of the exact final syndrome
   (no measurement errors) fails with probability at most `M L^d 2^(−⌊L/b⌋)`. Both sectors of the 4D toric
   code (`async_threshold_both`): every face has one clock per sector, all independent; one joint
   error law, independent of the clocks and required to be local stochastic only on each sector
   separately (so `Y` errors are included: depolarizing noise of rate `p_dep` needs
   `p_dep ≤ (3/2) p₀ q`; audited, `audit_vacuity_2026-12-25.md`, round 3), fails with probability at most `2 M L^4 2^(−⌊L/b⌋)`. The limit `q → 0`, in Lean
   (`SweepRule.Dim.toom_memory`, Async/Lindblad and three more files, 1350 lines): for the
   Lindbladian with jumps `Z_f P_f`, `X_f Q_f` at rate 1 per face and single-qubit Pauli noise
   with rates constant in time (`γ_Z + γ_Y ≤ p₀`, `γ_X + γ_Y ≤ p₀` on every face), for every
   `t > 0` and every state `ρ ⪰ 0` with all checks `+1`, `R(e^{tL}ρ) − cρ ⪰ 0` with
   `c ≥ 1 − 2⌈t/Δ⌉L⁴2^(−⌊L/b⌋)`, where `R` measures all checks without error and applies a
   fixed Pauli correction (`e^{tL}ρ` is the unique solution, `solution_eq`). So the 4D toric
   code keeps all six logical qubits for times exponential in `L` under a time-independent local
   dynamics. Audited (`audit_vacuity_2026-12-25.md`, round 4): not vacuous (the code space has
   rank `2^6`, depolarizing rates `p₀/2` qualify), faithful to PCC up to `X ↔ Z` and
   lower ↔ forward, and `R(σ) ⪰ cρ` gives fidelity at least `c`. Since proved in Lean
   (Async/CodeSpace, Async/TracePreserving): a code state exists (`exists_codeState`), `R`
   preserves the trace, the generator is a sum over faces (`toomLindbladian_apply`), `e^{tL}`
   preserves the trace and maps code states to density matrices for all rates
   (`posSemidef_evolve_toom`), and the trace-distance form
   `TD(R(e^{tL}ρ), ρ) ≤ 2⌈t/Δ⌉L⁴(1/2)^⌊L/b⌋` for code states (`toom_memory_traceDistance`); not in
   Lean: the code space has dimension `2^6`, translation invariance. PCC's printed eqs. (32), (33), (38) condition a `Z` flip on stabilizers it
   cannot violate, a typo against their text. Not proved: a reference system, coherent or correlated
   noise, noisy measurement in `R`, explicit constants. On paper (`docs/research/lake/async_toom.md`,
   refereed, `referee_async_toom.md`: no error left): also syndrome-dependent and sector-mixing
   Pauli jumps (§3.2). Pastawski–Clemente–Cirac
   (arXiv:1010.2901) wrote this master equation with numerics only; Drechsler–Oreg–Aharonov
   (arXiv:2610.05589, §1.5.3): "Proving memory in the asynchronous setting for this model is an
   open problem"; their results are synchronous or Floquet. Why Gray's instability of asynchronous
   eroders does not apply: the coordinate functions lose nothing for every subset of simultaneous
   updates; only the height must gain, and it needs one isolated activation. Classical Toom
   stability in continuous time is Gray's (1999); the new part is the quantum code, whose rule is
   not monotone on syndromes, both sectors, and the bound uniform in `q`. Not covered: measurement
   errors (the updates read the exact syndrome), coherent or non-Pauli noise, circuit noise, gates;
   `T` a multiple of a block. By-product on paper: cooperative branching with the identity map
   has `p_c(r) = Θ(r)` (arXiv:2501.09660 prove `p ≤ c r²` and conjecture `p_c ~ c r`).

11. **Three published conjectures and one published claim are false.**
   * `EnergyBarrier.not_zhaoConjecture` (Zhao, arXiv:2506.19219, Conjecture 12, on energy barriers
     of tensor product codes): it fails by an unbounded factor, also for LDPC codes
     (`EnergyBarrier.Comb.barrier_tensor_lt`) and in the bound the source derives from it for 3D
     hypergraph products (`EnergyBarrier.Comb.zBarrier_hgp3_comb_lt`, with Zhao's barrier for
     Pauli walks in `EnergyBarrier.Comb.pauliBarrier_hgp3_comb_lt`).
   * `not_BBCoverConjecture` (Symons–Rajput–Browne, arXiv:2511.13560v3, Section 4): a
     `[[48, 2, 4]]` cover of a `[[24, 2, 5]]` code and a `[[40, 4, 7]]` cover of a `[[20, 4, 3]]`
     code. Not proved: checks of weight 6, the case most used in practice, remain open.
   * `not_A2BGATransversalCliffordConjecture` (Hopkin et al., arXiv:2605.19298v1): a `[[30, 2, 3]]`
     two-block code with a transversal logical `T†`, and `not_A2BGATransversalCliffordConjecture_sqrtT`,
     a `[[62, 2, 3]]` code with a transversal `√T`, a gate of the fourth level.
     Converse in part, for odd weights: `TwoBlockDiagonalGates.four_mul_wt_eq_zero` and
     `bivariateBicycle_diagGate_pm_one`: on a two-block code over a finite abelian group with both
     polynomials of odd weight, any code-preserving product of single-qubit `T`, `T†`, `S`, `S†`,
     `Z` gives logical phases in `{±1, ±i}` (no logical `T`); if moreover the weights agree mod 4
     (every weight-6 bivariate bicycle code), it acts on every coset state by `±1` (no logical `T`,
     `S` or `CS`; logical CCZ-type actions are not excluded). Our `[[30, 2, 3]]` code shows the
     odd weights are needed. `TwoBlockDiagonalGates.four_mul_eq_zero`: for any CSS code whose X
     checks cover every qubit and whose `C_Z^⊥` has full Schur square, every such gate uses only
     powers of `S`, hence is Clifford; a computer scan finds the Schur square full for every
     weight-6 bivariate bicycle code with `k > 0` for the eight pairs `(ℓ, m)` listed in
     `docs/research/qldpc/bbt/README.md`, up to `(5, 6)` (25,832 codes; not in Lean).
     `BB144.four_mul_eq_zero`: on the gross code `[[144, 12, 12]]` every code-preserving product of
     single-qubit `T`, `T†`, `S`, `S†`, `Z` has even exponents, so it is a product of `S`-type gates
     and acts as a logical Clifford (the last step is standard and not restated);
     `four_mul_eq_zero_of_unit_products` gives the same for every two-block code with two pairs of
     check rows meeting in one qubit of each block.
     Not proved: non-diagonal gates, levels above 3, CCZ for general odd weights. Fu–Zheng–Li–Liu,
     arXiv:2507.16797, prove the analogue for hypergraph products; arXiv:2611.31953 uses the same
     Schur-square mechanism for qudit codes with `p ≥ 5`; no such statement for these qubit codes
     was found.
     `AbelianTwoBlockDimension.numLogical_eq_zero_or_four_le`: such a code with one polynomial of
     odd weight has `k = 0` or `k ≥ 4` (Postema–Kokkelmans, arXiv:2502.17052, Lemma 3.6, state it for
     bivariate bicycle trinomials; here for any finite abelian group).
   * `DoublyEven41.css` (Jain et al., arXiv:2408.12752, claim that CSS codes from classically
     optimal doubly-even codes subsume the smallest codes with transversal Clifford group at each
     distance; their smallest at `d ≥ 9` is `[[47,1,11]]`): a self-dual doubly-even `[[41,1,9]]` code
     on which `H^{⊗41}` and `S^{⊗41}` act as logical `H` and `S`; that their construction gives
     nothing at `d = 9` below 47 uses a cited classical bound (Mallows–Sloane). Whether a
     `[[41,1,9]]` code with transversal Clifford group appears elsewhere was not checked.
     `TransversalCliffordLength.seventeen_le_card`, `TransversalCliffordLength.twentyThree_le_card`:
     a self-dual doubly-even CSS code with one logical qubit (uniform transversal `H` and `S`) needs
     `n ≥ 17` at distance 5 and `n ≥ 23` at distance 7, so the `[[17,1,5]]` color code and the
     Golay `[[23,1,7]]` code are the smallest of this class; no prior statement was found, but they
     may follow from classifications of short self-dual codes, which were not checked.
     `TransversalCliffordLength.fortyOne_le_card`, `TransversalCliffordLength.smallest_length_nine`:
     `n ≥ 41` at distance 9, so with `DoublyEven41.css` the smallest length of the class at
     distance 9 is exactly 41 (`smallest_length_five`: exactly 17 at distance 5); since `41 + 1` is
     not divisible by 8, this code cannot come from puncturing a doubly-even self-dual code, which
     is consistent with the source's construction missing it. The Golay code attains 23 at distance 7, but that
     exact-minimum statement is not packaged.
     `TransversalT177.code177`: the source's doubling map (Section II, Theorem II.1), proved in
     general (`Doubling.isTE_double`), applied along `[[15,1,3]] → [[49,1,5]] → [[95,1,7]] →
     [[177,1,9]]` with `DoublyEven41.css` as the last self-dual input, gives a `[[177,1,9]]` code on
     which `T^{⊗177}` acts as logical `T` up to a global phase, smaller than the source's
     `[[189,1,9]]`; minimality and smaller codes elsewhere in the literature were not checked.
     `TransversalCliffordLength.smallest_length_eleven`: at distance 11 the smallest length of the
     self-dual class is exactly 47 (the quadratic-residue `[[47,1,11]]` code, `QR47.css`);
     `TransversalT271.code271`: doubling it with the 177-qubit code gives `[[271,1,11]]` on which
     `T^{⊗271}` acts as logical `T†`, below the source's `[[283,1,11]]` (Table II), and also below
     the triorthogonal `[[279,1,11]]` of its other table, which needs Clifford corrections.
     `TransversalCliffordLength.sixtyFive_le_card`: `n ≥ 65` at distance 13 for the self-dual
     class (the linear program is feasible at 65, and no code of length 65 or 73 was found).
     `QR79.css`: the quadratic-residue `[[79,1,15]]` code has distance exactly 15 (a cyclic window
     argument and a kernel search). `Doubling.isSTE_double`: doubling with signs, so the
     transversal gate is a pattern of `T` and `T†`; `TransversalT429.code429` (`[[429,1,13]]`) and
     `TransversalT429.code587` (`[[587,1,15]]`), on which such a pattern acts as logical `T` up to a
     global phase with no Clifford correction, below the source's `[[441,1,13]]` and `[[599,1,15]]`
     but above its triorthogonal `[[417,1,13]]` and `[[575,1,15]]`, which need Clifford
     corrections; minimality and the wider literature were not checked.
   The refutations are complete, but these conjectures were side remarks of their papers.

12. **Reaction time of logical measurements.** `LocalDecoder.Reaction.reaction_time_theta`: if
    the announced outcome is a free sum of bits each computed from the measurements within
    distance `t`, the least `t` that works is `Θ(log L)`, for sequences of adaptive logical
    measurements (this is what limits `T` gates in sequence). With nearest-neighbour signals only,
    an announcement before time about `L/2` is a coin flip. `LocalDecoder.Memory.prob_stream_not_valid_ge`:
    a decoder with latency `ℓ` fails with probability at least `(p/(1-p))^(2ℓ+3)/2`, so failure
    `exp(-Ω(L))` needs latency `Ω(L)`. Not proved: magic-state preparation and the Clifford
    correction are not modelled.

13. **Codes with transversal `T` need many qubits.** `TransversalT.twentyNine_le_card_of_transversalT`,
    `TransversalT.thirtyNine_le_card_of_transversalT`: a CSS code with one logical qubit on which
    `T^{⊗n}` acts as a non-Clifford gate has `n ≥ 29` at distance 5 and `n ≥ 39` at distance 7
    (quantum Hamming bound: 11 at distance 5); `n ≥ 15` at distance 3 recovers Koutsioumpas–
    Banfield–Kay (arXiv:2210.14066). Certificates of linear programs from the MacWilliams
    identities. `TransversalT.thirtyThree_le_card_of_transversalT`,
    `TransversalT.fifty_le_card_of_transversalT`: `n ≥ 33` at distance 5 and `n ≥ 50` at distance 7,
    from a MacWilliams identity split along the support of a lightest logical operator (the
    smallest known codes have `n = 49` at distance 5). `TransversalT.fortyNine_le_card_of_transversalT`:
    `n ≥ 49` at distance 5 if every nonzero Z stabilizer has weight at least 3 (the projective
    condition of the computer classification of Wills–Jain–Singh, arXiv:2609.30860, whose smallest
    distance-5 entry has `n = 49`; a weight-2 Z stabilizer lets `T ⊗ T` act as `S` on a pair, so the
    condition is not free); without it the bound stays 33. `TransversalT.BH49.smallest`: the
    49-qubit code of Bravyi–Haah (arXiv:1209.2426, Appendix B) meets all these hypotheses, so 49 is
    the exact minimum at distance 5 for CSS codes with transversal `T` and no Z stabilizer of weight
    1 or 2. `TransversalT.DoublingExact.seventySeven_le_and_ninetyFive`: at distance 7 the same
    hypotheses give `77 ≤ n`, and the 95-qubit code of the doubling chain meets them, so the minimum
    lies in `[77, 95]`. Beyond CSS codes: `TransversalT.transversalT_mem_codeSpace_iff`, for any
    stabilizer code, `T^{⊗n}` preserves the code space exactly when
    `wt(s + P_x) ≡ wt(s) (mod 8)` for every stabilizer `P` and every basis string `s` fixed by the
    Z-type stabilizers; `TransversalT.fifteen_le_card_of_stab`,
    `TransversalT.four_mul_le_card_of_stab`: any stabilizer code with transversal non-Clifford `T`
    and distance `d` whose Z-type stabilizers fix `|0…0⟩` has `n ≥ 15` at `d = 3` (known in
    greater generality from Koutsioumpas–Banfield–Kay) and `n + 1 ≥ 4(d + 1)`;
    `TransversalT.fortyNine_le_card_of_stab`, `TransversalT.seventySeven_le_card_of_stab` (and the
    33 and 50 versions): if moreover every nonzero Z-type stabilizer has weight at least `d` (true
    for non-degenerate codes), `n ≥ 49` at `d = 5` and `n ≥ 77` at `d = 7` for every stabilizer code,
    through the explicit CSS shadow of Rengaswamy et al. (arXiv:1910.09333, Corollary 10). Signed Z
    stabilizers (a `T/T†` pattern) are not covered: there only the dimension step transfers. `TransversalT.seventySeven_le_card_of_transversalT`: under the same
    condition, `n ≥ 77` at distance 7 (certificates for every length 50 to 76); the linear program
    is feasible at 77, so this method stops there. `TransversalT.two_pow_succ_le_of_transversalRot`: a CSS code (any number of logical
    qubits) with Z distance at least 3 on which `R_{π/2^l}^{⊗n}` preserves the code space and its
    `2^(l-1)`-th power is not a scalar there has `n ≥ 2^(l+1) - 1`, for every `l`, by one argument
    (character orthogonality and a Plotkin average, `TransversalT.Level.two_pow_succ_le`). This is
    the minimality part of the claim of Koutsioumpas–Banfield–Kay, whose argument for it is
    incomplete; the bound is attained by the punctured Reed–Muller codes. The argument is short and
    may be folklore. `TransversalT.two_pow_mul_le_of_transversalRot`: at Z distance `d`, for every
    level, `n + 1 ≥ 2^(l-1) (d + 1)`, by a Griesmer-type residual code (for `T`: 23 at `d = 5`,
    weaker there than the linear programs). Not proved: non-CSS codes, other transversal gates, several logical qubits for
    the distance-5 and -7 bounds; the smallest known code at distance 5 has 49 qubits.

14. **The `T`-count of CCZ patterns: one direction of a conjecture of Mazumder.**
    `TCount.Circuit.tCount_ge_of_not_liftable`: a test by linear algebra over `𝔽₂` (the quartic
    lifting system); if it fails, every Hadamard-free circuit needs at least `2n + 3` `T` gates, two
    above the floor. `TCount.Circuit.cycle_tCount_ge`, `TCount.Circuit.square_tCount_ge`,
    `TCount.Circuit.triangle_tCount_ge`: CCZ gates on blocks that form a cycle fail the test, so the
    sharing floor `2n + 1` is not attained (arXiv:2610.01024v3, Conjecture 40, "only if" direction,
    for these patterns). `TCount.Circuit.triangle_tCount_eq_fifteen`: the triangle of Remark 41 has
    `T`-count exactly 15, which the source reports from exact Reed–Muller decoding only.
    `TCount.Circuit.cycleLayer_tCount_eq`: for every `k ≥ 3`, the cycle of `k` CCZ gates on
    `n = 2k` qubits has Hadamard-free `T`-count exactly `2n + 3`, with an explicit circuit (one clean
    ancilla) and a matching lower bound; the source has only `k = 3`.
    `TCount.Circuit.tCount_ge_of_not_isAcyclic`: every linear pattern of CCZ gates covering the
    qubits whose qubit–block incidence graph has a cycle needs at least `2n + 3`, unless all its
    triangles of blocks are fully crossed: the "only if" direction of Conjecture 40 of the source
    outside that case (proof through a shortest cycle); `TCount.Circuit.tCount_ge_of_fano_or_ag33`:
    the same bound for every linear pattern containing a Fano plane or `AG(2,3)` (Fano at least 17,
    `AG(2,3)` at least 21), by certificates of lifting equations summing to `0 = 1`;
    `TCount.Circuit.tCount_ge_of_two_pencils`: if two qubits each pair up a common set of `m`
    qubits through their blocks, with `m ≡ 2 (mod 4)`, at least `2n + 3` are needed, by one uniform
    certificate; `TCount.Circuit.steiner_tCount_ge`: so every Steiner triple system on
    `n ≡ 1 (mod 4)` qubits (`STS(13)`, `STS(21)`, `STS(25)`, ...) needs `2n + 3`;
    `TCount.Circuit.tCount_ge_of_k31`: so does every pattern containing a 15-block configuration
    found in a cyclic `STS(31)` that no earlier criterion covers (the containment was checked by
    computer); in all sampled Steiner systems the floor `2n + 1` is excluded;
    `TCount.Circuit.degreeTwo_floor_iff`: Conjecture 40 of the source holds for linear patterns in
    which every qubit lies in at most two blocks: `2n + 1` is reached exactly when the qubit–block
    incidence graph is a forest, and otherwise at least `2n + 3` are needed (the construction for
    forests is the source's Proposition 39).
    `TCount.Circuit.chainLayer_tCount_eq` (the chain of CCZ gates, `2n + 1`, as in the source) and
    `TCount.Circuit.tCount_ge_slice` (the lower bound of Campbell–Howard, Appendix C, for
    controlled diagonal Cliffords, with a short new proof; controlled-`S^{⊗k}` needs
    `2k + (k mod 2)`) are known results, formalized.
    `TCount.Circuit.cczLayer_tCount_eq`: the exact `T`-count `6m + 1` of a layer of `m` disjoint
    CCZ gates (the source's theorem, formalized). Not proved: patterns in which every triangle is
    fully crossed (Steiner triple systems, by computer only); the reduction of the general case to a
    shortest cycle; the "if" direction; circuits with internal Hadamard gates, measurement or
    catalysts.

15. **The weight-4 conjecture, graph case.** `WeightFour.sq_le_of_graph`: stabilizer codes whose
    qubits are the edges of a connected graph of degree at most 4, with every check on the edges at
    one vertex or on a closed walk of length at most 4, and a link condition at the vertices of
    degree at least 3, have `d² ≤ 128 n + 384`. The conjecture of arXiv:2601.19848 is `d = O(√n)`
    for every code with checks of weight 4. Not proved: edges with only one link partner at a vertex
    of degree 3 or 4, boundaries, qubits in three or more X checks, the general case. A random
    search over small graph codes found nothing beyond `d = 3`.
    `WeightFour.sq_le_of_css_twoX_twoZ`: CSS codes with checks of weight at most 4 and every qubit
    in exactly two X and two Z checks (the class of Wang et al., arXiv:2601.15446) have
    `d² ≤ 128 n + 384`, under four further explicit conditions (each check pair meets in at most
    two qubits, a pinch condition, no Z check made of two disjoint 2-cycles, connected X checks).
    Wang et al. prove the stronger `k d² = O(n)` for their whole class; this is an independent
    argument with an explicit constant, for `d` only.

## C. Supporting results

15c. **Coherent and general single-qubit noise with minimum-weight decoding**, a formal proof of a
   known type of result by a different argument. `ClusterGrowth.traceDistance_corrected_le_of_ball`:
   stabilizer codes with checks local for a metric of polynomial growth, arbitrary channels near the
   identity, ideal syndromes, any minimum-weight correction, error exponent `d / log² d`;
   `ClusterToric.toric_threshold`, `ClusterRotation.toric_rotation_threshold` for the toric code.
   Han–Zhao–Xu–Wang–Liu (arXiv:2609.20537, Theorems 18–19) prove more: all sparse stabilizer codes
   with `d = Ω(log n)`, exponent `d`. Tamiya–Koashi (arXiv:2609.20708, Theorem 1) treat coherent
   `Z` rotations with maximum-likelihood recovery.

15b. **A fully rigorous DKLP threshold for minimum-weight decoding of the toric code.**
   `Toric.prob_fail_le_dklp_of_le`: with perfect syndromes and local stochastic noise of rate
   `p ≤ 0.0324`, every minimum-weight decoder fails with probability at most
   `4096 L² (2λ√p)^L / (1 − 2λ√p)`, `λ = 2.7757`. The connective constant is certified by a
   transfer-matrix certificate on windows of 6 steps checked by the kernel
   (`SqWalk.card_SA_le_cert6`). The library's previous bound here was `p < 1/1065`. DKLP's `.0373`
   uses a series estimate of the connective constant, not a proved bound
   (`docs/paper-gaps/dklp02_connective_constants.tex`); rigorous constants give `.0361`
   (Pönitz–Tittmann) and `.0366` (Couronné, arXiv:2211.16146) for independent noise. Not a
   strengthening of DKLP. `Toric.prob_fail_le_dklp_odds_of_le`: DKLP's form with `p(1−p)`, for
   local stochastic noise, `p ≤ 0.0335`. Faulty syndromes: `Toric.Spacetime.prob_logicalFailure_le_dklp_of_le`,
   the library's spacetime decoder with log-odds costs, data and readout faults of rates
   `p, q ≤ 0.0105` (DKLP eqs. (60)–(62) with a proved `μ₃ ≤ 4.8646`, certificate
   `card_SA_le_cert3`), failure at most `1128 (T+1) L² (λ₃u)^L / (1 − λ₃u)`; the library had
   `p(1−p) < 0.00034`, DKLP's estimate gives `.0114`. Not proved: circuit-level noise.
   Erasures: `Toric.prob_erasedCycle_le_of_le`, every decoder that corrects inside the erasure
   (maximum likelihood, peeling, union-find) succeeds unless a homologically nontrivial cycle is
   erased, which has probability at most `4096 L² (λp)^L/(1 − λp)` for `p ≤ 0.36`;
   `Toric.Spacetime.prob_erasedWitness_le`: erased data and readouts, `p ≤ 0.2055`. The true
   erasure threshold is `1/2` (bond percolation on `ℤ²`); not proved here.
   `Toric.prob_erasedCycle_le_arm`, `Toric.prob_erasedCycle_le_of_decay`: for independent erasures the
   failure probability is at most `L² θ(p, n)` with `θ` the one-arm probability of a box of `ℤ²`
   (`2n + 1 ≤ L`), so exponential decay of `θ` for `p < 1/2` (Harris, Kesten, Duminil-Copin–Tassion),
   taken as a hypothesis, gives the exact threshold `1/2`; that decay is not proved here.

16. **Matching decoders.** `MatchingGrowth.mean_growthTime_le`: the growth of sparse-blossom-type
   matching takes `O(log n)` time in expectation. `MatchingGrowth.prob_window_inexact_le_of_log_le`:
   windowed matching with buffers `O(log n)` agrees with global matching with high probability.
   `FowlerCircuit.eightStep_mean_growth_le`: the same growth bound on the printed circuit.

17. **The greedy decoder has exponent exactly `log₃ 2`.** `Toric.toric_greedyRadius_bounds`, and
   `FowlerCircuit.exists_threshold_greedy` at circuit level. Wootton (arXiv:1310.2393) found the
   exponent informally.

17b. **Repetition codes cannot distill in the T direction below `r₁ = √3(√2−1) ≈ 0.7174`, and
   this is sharp.** `RepetitionMagic.no_edge`, `no_gain`, `edge_sharp` (Quantum/RepetitionMagic):
   one round of the `n`-qubit repetition code, any `n ≥ 1`, any pattern of `H` on the inputs and any
   syndrome, applied to copies of a state on the `T` axis with Bloch radius `r ≤ r₁`: the output
   crosses no edge plane of the stabilizer octahedron (so Reichardt's `H`-type distillation never
   applies) and has no larger `T` projection after any Clifford correction; for every even `n` the
   all-equal syndrome crosses an edge plane for every `r > r₁`. Part of the Bravyi–Kitaev question
   whether `T`-direction states with `r < √(3/7)` are distillable; since `r₁ > √(3/7)`, it rules
   out one family used once and says nothing about the threshold itself. `n = 2` is presumably
   known (Reichardt). Computer searches (C, not Lean; `docs/research/limits/bk_tdirection.md`): no
   one-logical-qubit code with `n ≤ 8` (for `n = 8`: all 12346 graphs, about `8 × 10⁸` codes), used
   once, improves `r = 0.654`, nor do two-step protocols
   with both codes of length `≤ 5`.

17c. **No bias-preserving continuous evolution of `n` qubits reaches a non-diagonal gate.**
   `BiasNoGo.isDiag_of_path` (FT/Noise/BiasedNoise/BiasPreservingNoGo): a continuous unitary path from the
   identity with `U(t) Z_j U(t)†` diagonal for all `t` and `j` stays diagonal; `not_path_cnot`
   (Guillaud–Mirrahimi, arXiv:1904.09474, App. A, Thm. 1, two qubits, by Lie theory),
   `not_path_toffoli` (asserted there without proof). `FT/Noise/BiasedNoise/BiasPreservingNoGoQudit.lean`
   generalizes this to arbitrary mixed-dimension qudit registers (`∀ j : ι, ZMod (d j)`, `d j ≠ 0`)
   with both directions proved (`BiasNoGoQudit.isBiasPreserving_iff_perm_mul_diag`,
   `isBiasPreserving_propagated_iff`, `exists_biasPreserving_path_iff_isDiag`, `not_path_quditSUM`,
   `not_path_quditSwap`, `not_path_quditToffoli`, `exists_path_quditCZ`). Elementary proof (rows of a bias-preserving
   unitary have one nonzero entry, then the intermediate value theorem); the first step is Thm. 2.1
   of Roy–Kolhe–Lalitha–Kashyap (arXiv:2510.07532). No earlier statement for `n` qubits was found.
   The library already had the two-qubit `CNOT` case in another form
   (`PhaseCodeGates.no_biasPreserving_cnot`, a target phase fault along any continuous path).
   `BiasedHam.norm_exp_sub_exp_le`, `exists_mul_plusProj` (FT/Hamiltonian/NonMarkovian/BiasedHamiltonian): the
   single-location part of Aliferis–Preskill's "more realistic Hamiltonian biased noise model"
   (arXiv:0710.1301): faults at `|+⟩` preparations and `X` measurements are dephasing-type for any
   noise, and for `CZ`, idle and `Z`-rotation locations Hamiltonian noise is block diagonal up to
   `T‖H_O‖`. `BiasedCoherent.norm_sum_isBad_pathOp_le`, `norm_sum_isBad_le_of_mem_gateSet`
   (FT/Noise/BiasedNoise/BiasedCoherentExRec): the one-level amplitude bound, a two-type version of
   Gottesman's Claim 15.8: for locations `G + D + O` with `‖D‖ ≤ q_Z` (dephasing part) and
   `‖O‖ ≤ q_X`, the bad part of every exRec of the `CZ`/`|+⟩`/`M_X` protocol tolerating `t` phase
   faults has norm at most `(C(A,t+1)(2q_Z)^{t+1} + 2A q_X)((1+2q_Z)(1+2q_X))^A`. Not done: the
   Hilbert-space meaning of the good part, overlapping exRecs and the concatenated threshold.
   `BiasedHam.location_decomposition` connects the two: for Hermitian `H_id + H_D + H_O` on bath ⊗
   location with `H_id`, `H_D` block diagonal, `e^{-iTH} = G + D + O` with `G`, `D` block diagonal,
   `‖D‖ ≤ T‖H_D‖`, `‖O‖ ≤ T‖H_O‖`, which are the hypotheses of the amplitude bound.
   The good part, for the memory rectangle: `DiagCirc.MemQ.coherent_mem`
   (FT/Noise/BiasedNoise/DiagonalCircuit/CoherentMem): for a `CZ`/`|+⟩`/`M_X` memory exRec of the
   repetition phase code tolerating `t` phase faults, with a bath, arbitrary input on the data,
   fresh ancillas and location faults block diagonal on their qubits outside at most `t`
   locations (acting on the bath only elsewhere), every record with a nonzero branch decodes, by
   majorities, to the common outcomes of an ideal record of some input; `coherent_mem_sum` for the
   good part as a sum over good fault paths; `MXQ.coherent_mx` for the `M_X̄` rectangle, with
   `dec(X̄) = x + dec(EC₁)` for an input of logical value `x`. Composed with the amplitude bound for
   the `M_X̄` exRec: `DiagCirc.MXQ.prob_fail_le` (FT/Noise/BiasedNoise/DiagonalCircuit/MXFail): with
   measurements deferred, the probability that the decoded `X̄` outcome is wrong is at most `κ²`
   times the input norm, `κ` the bound above, for location operators `G + D + O` with `G` acting
   on the bath only and `D` diagonal on the location's qubits. These forms are hypotheses: at `CZ`
   and waits they follow from `location_decomposition`, at `|+⟩` and `M_X` they are assumed
   (`exists_mul_plusProj` is cited, not composed). For the memory exRec no failure event can be read
   from the records alone for arbitrary input, so no such bound is stated there. Not done: the
   other exRecs, the output state, and the concatenated threshold.

17f. **AGP Lemma 10 for local non-Markovian noise — disjoint, overlapping, and multi-level.**
   `AGPLemma10.norm_sum_allBad_le` (FT/ExRec/MalignantPairsAmplitude): Aliferis–Gottesman–
   Preskill (quant-ph/0504218 §11.5, eqs. (78)–(79)) for pairwise disjoint Recs of at most `A`
   locations with at most `B` malignant pairs each (`B q² + (K + 1) C(A, 3) q³`).
   `FT/ExRec/MalignantPairsOverlapping.lean` removes both restrictions by generalizing exact
   Möbius counts to arbitrary monotone local witness criteria on overlapping truncated multi-block
   exRecs (`DagExRec.Wiring.isLocallyBounded_badCrit_of_witness`,
   `AGPLemma10.norm_sum_superset_badMal_le`, `AGPLemma10.isLocallyBounded_badMal`,
   `AGPLemma10.isLocallyBounded_push_malSet`, `AGPLemma10.exists_level_norm_le_of_malSet`): for
   AGP's 7-qubit exRec parameters (`A = 490`, `B = 35235`), `AGPLemma10.steane_agp_overlapConst_lt`
   and `AGPLemma10.exists_level_norm_le_agp35235` prove a multi-level non-Markovian threshold
   `> 1 / 38400 ≈ 2.604 × 10⁻⁵` (within 9% of AGP's nonoverlapping `1 / 35235`, exceeding even the
   proved Pauli-stochastic `1 / 38923` in `AGP.statDist_le`). Also sharpens coherent bit-tower
   thresholds (`CoherentTower.exists_level_wrongProb_three_exact` `< 1 / 521`, `21.5×`;
   `CoherentTower.exists_level_wrongProb_seven_exact` `≤ 1 / 350`, `2×`). Not done: wiring AGP's
   `35235` CNOT-exRec malignant-pair count into a full Hilbert-space universal/adaptive Steane
   decoder.

17g. **Exact-coefficient coherent & continuous-time Hamiltonian thresholds across all Steane,
   Clifford, CSS, 1D line, and 2D/two-line towers (`30×` to `250,000×` gains).**
   - *All-pairs & refined-pair (`badX`) Clifford, channel, feed-forward, distillation, and
     universal coherent towers (`30.45×`–`34.95×`, `1,221×` for amplitude damping):*
     `QCoh.exists_level_wrongProbQ_exact` (`FT/Tower/Coherent/Clifford/Exact.lean`) and
     `QCoh.exists_level_polylog_statDist_clifford_exact` (`FT/Tower/Coherent/Clifford/ExactStatDist.lean`)
     reach `1 / cohX > 1 / 344292` (`30.45×`); using unchanged `badX`'s refined pairs
     (`STower.card_refinedPairs_le`, `B = 295425`, `QCoh.cohRefined_lt`, `cohRefined < 300000`),
     `FT/Hamiltonian/Coherent/UnitaryExactThreshold.lean` lifts all five layers to `1 / 300000 ≈ 3.333 × 10⁻⁶`
     (`34.95×` over `1 / 10484640`, within `1.55%` of Pauli-stochastic `1 / 295425`): random-outcome
     Clifford `statDist` + polylog (`QCoh.exists_level_polylog_statDist_clifford_refined`),
     independent non-stochastic channel noise (`QCoh.exists_level_polylog_statDist_chan_refined`),
     amplitude damping (`QCoh.exists_level_statDist_ampDamp_le_refined`, `2 γ ≤ (1 / 300000)²`,
     `1,221×` gain in `γ`), bath-entangled feed-forward (`QEnt.exists_level_polylog_statDist_ff_ent_refined`,
     `QFF.exists_level_tInj_rot_refined`), in-tower 15-to-1 distillation (`QDistill.exists_distill_ff_le_refined`),
     and universal Clifford+`T` / finite-gate-set independent coherent computation with
     polylogarithmic overhead (`QCohU.threshold_word_polylog_encRaw_refined`,
     `QCohU.threshold_gateSet_polylog_encRaw_refined`).
   - *Concrete malignant-pair coherent towers, dynamical decoupling, and AKP power-law noise
     (`44.4×`–`49.5×` amplitude, `6.65×` DD strength, `> 1,970×` AKP noise strength):*
     `QCoh.SemMal.cohSem_lt`, `QCoh.SemMal.exists_level_wrongProbQ_sem`,
     `QCoh.SemMal.exists_level_polylog_sem`, `QCoh.SemMal.exists_level_wrongProbQ_sem_rot`
     (`FT/Tower/Coherent/CSSSemantic.lean`) wire the kernel-verified Steane CSS semantic malignant
     pairs (`B = 206985`) into `CSSTower.towerQ` up to `1 / 211600 ≈ 4.726 × 10⁻⁶` (within 2.2%
     of Pauli-stochastic `1 / 206985`); `QCoh.Pruned.cohPruned_lt`,
     `QCoh.Pruned.exists_level_wrongProbQ_pruned`,
     `QCoh.Pruned.exists_level_polylog_statDist_det_pruned`,
     `QCoh.Pruned.phaseMinus_rot_statDist_pruned` (`FT/Tower/Coherent/Clifford/Pruned.lean`) wire
     `STower.prunedPairs` (`B = 231681`) for **every Clifford circuit** (`H`, `S`, `S†`) up to
     `1 / 236200 ≈ 4.234 × 10⁻⁶` (within 1.9% of Pauli-stochastic `1 / 231681`); and
     `FT/Tower/Coherent/DDAndAKPExact.lean` wires `QCoh.Pruned` into Eulerian dynamical decoupling
     (`QCohDD.exists_level_wrongProbQ_dd_of_strength_pruned`, `q ≤ 1 / 236200`, `S ≤ 1 / 688`,
     `6.65×` larger decoupling strength) and AKP long-range power-law noise
     (`QCohAKP.exists_level_wrongProbQ_akp_strength_pruned`, `QCohAKP.akpThreshold_pruned_gt_mul_cohS`,
     `> 1,970×` higher noise-strength threshold).
   - *Full Hilbert-space & continuous-time Hamiltonian `Kit` (`> 29.2×` above Gottesman eq. (15.66)):*
     `HilbertMB.Kit.isLocallyBounded_badTow_exact`, `HilbertMB.Kit.exists_level_statDist_exact`,
     `HilbertMB.Kit.exists_level_statDist_of_hamModel_exact`,
     `HilbertMB.SteaneKit.steane_exactThreshold_gt`,
     `HilbertMB.SteaneKit.steane_exactThreshold_gt_mul_bookThreshold`,
     `HilbertMB.SteaneKit.steane_exists_level_statDist_of_hamModel_exact`
     (`FT/Generic/CoherentNoise/SharpRate.lean`) raise the Steane continuous-time Hamiltonian threshold
     to `m η ≤ 1 / 515685` (vs `1 / 15060227` at eq. (15.66) and `1 / 16305440` at
     `steane_cohThreshold`).
   - *Scheduled Clifford & universal injected-magic-state Hamiltonian, coherent, late-magic,
     adversarial CP, and slow-measurement thresholds (`139.6×` Clifford, `> 7.78 × 10¹²×`
     universal):* `FT/Hamiltonian/MagicTower/ExactRates.lean` proves `QHam.cohWExact < 10¹²` (`139.6×` below
     `QHam.cohW`, pure + mixed bath: `QHam.exists_uniformTowerReduction_mixed_refined`,
     `exists_level_statDist_clifford_of_isFaultFamily_refined`) and explicit closed-form
     `QHam.qUnivExact > 1 / (8 · 10¹²)` (`> 7.78 × 10¹²×` above `1 / (6720 a b)`, `2,235×` even
     above `1 / (2 · 16 · rateA)`, eliminating both the `16×` concatenation factor and `MalBound`'s
     spurious `6720 b` factor: `QHam.exists_uniformTowerReduction_univ_ham_mixed_exact`,
     `exists_level_statDist_gateSet_of_isFFFaultFamily_exact`).
     `FT/Hamiltonian/Coherent/InjectExactThreshold.lean` removes `∃ qT > 0` / `∃ pT > 0` across all four
     universal injected-magic-state suites with `quadBound K 29/37` overhead: independent coherent
     / over-rotation (`QCohU.threshold_gateSet_inject_overhead_exact`), late magic states
     (`LateMagic.threshold_word_rot_inject_late_exact`), adversarial local stochastic CP operations
     (`QHam.pCPExact > 1 / (64 · 10²⁴)`, `pCPPrepExact > 1 / (128 · 10²⁴)`,
     `QHam.threshold_gateSet_cpNoisyPrep_exact`), and arbitrary-schedule slow measurements
     (`SlowMeas.slow_gateSet_threshold_cp_exact`, `slow_word_threshold_unoise_exact`).
   - *Nearest-neighbour coherent, diamond-norm, & Hamiltonian towers (`> 125×` to `6.25 × 10¹⁰×`):*
     `BS5Line.cohStepExact_le_half`, `BS5Line.exists_level_norm_sum_cbadLine_le_exact`
     (`FT/NearestNeighbor/Line/LineAmplitudeExact.lean`) and `FT/NearestNeighbor/Line/ExactThreshold.lean` raise the 1D
     `[[25, 1, 5]]` Bacon–Shor line threshold `250,000×` in amplitude (`10⁻⁶⁰ → 2.5 × 10⁻⁵⁵`) and
     `6.25 × 10¹⁰×` in eq. (15.31) diamond norm (`10⁻¹²⁰ / 4 → 1.5625 × 10⁻¹¹⁰`) end-to-end across
     CSS/random-outcome (`BS5Line.exists_level_statDist_line_exact`,
     `exists_level_statDist_diam_memLine_exact`), universal (`BS5Tower.exists_level_wrongProbU_exact`),
     raw-magic-state encoding with explicit `K = 64002` (`BS5Inj.isLocallyBounded_sum_cbadJ_exact`),
     and in-line-distilled Clifford+`T` words (`BS5Fac.threshold_word_coherent_exact`,
     `threshold_word_diamond_exact`, `threshold_word_statDist_exact`, removing all `∃ K`,
     `∃ q₀ > 0`, `∃ ε₁ > 0`); `HilbertMB.MemTower.rHExact_mul_252_lt_rH` and
     `HilbertMB.SteaneKit.threshold_hamiltonian_layout_exact` (`FT/NearestNeighbor/TwoLines/HamiltonianExact.lean`)
     raise routed 2D/two-line Hamiltonian thresholds `> 252×` (`≈ 3.7 × 10⁻²⁹ → 9.3 × 10⁻²⁷`);
     and exact fragile-site Möbius representations (`DagExRec.Wiring.hasRepW_subset_badFrag_exact`,
     `FT/Tower/Coherent/ExactFrag.lean`) yield `> 125×` sharper universal Clifford+`T` safe-SWAP
     CP-fault and continuous-time Hamiltonian thresholds on two offset lines and two rows of the
     2D square lattice (`HilbertMB.MemTower.FProg.safeThresholdExact_gt_mul_safeThreshold`,
     `safeThresholdExact_three`, `safeThresholdExact_four`, `threshold_layers_safeSwap_exact`,
     `threshold_hamiltonian_layers_safeSwap_exact`, `≈ 7.19 × 10⁻²⁷` / `4.05 × 10⁻²⁷`,
     `FT/NearestNeighbor/SafeSwap/ExactThreshold.lean`).

17j. **Preskill's `k`-body correlated-noise threshold (arXiv:1207.6131, Theorem 1), with better
   constants and without his condition on the growth in `k`.** `KBodyThreshold.preskill_theorem1`:
   his statement (if `η̃^{(k)}₁ ≤ f_k α^k` for all `k`, fault paths have rate
   `ε = 2mα exp(Σ_k g_k/(2k!))`), derived from a weighted version of the library's covering bound
   (`isLocallyBounded_coverWeight_weighted`). `kbody_rate_two_m_alpha`: for `f_k = 1` the rate is
   `2mα` (his Corollary 1 gives about `4.72 mα`); `kbody_rate_four_m_alpha`: for `f_k = k!` the rate
   is `4mα`, uniformly in the largest term size, where his Corollary 2 needs `f_k ≤ k!/k^p` with
   `p > 1`. `kbody_threshold`, `kbody_tower`, `kbody_tower_factorial`: the threshold through the
   level-reduction tower, as for `akp_tower` (level reductions a hypothesis). Furthermore,
   `FT/Hamiltonian/NonMarkovian/KBodyContinuumLimit.lean` proves the continuum limit `Δ = 1/K → 0` (Preskill's
   eqs. (18)–(21)) in any `C*`-algebra (`NonMarkovianLimit.preskill_theorem1_collectiveW`,
   `NonMarkovianLimit.kbody_rate_two_m_alpha_collectiveW`,
   `NonMarkovianLimit.kbody_rate_four_m_alpha_collectiveW`) and derives the per-qubit/per-location
   bound directly from Preskill's ordered Hamiltonian `H_SB = ∑_k (1/k!) ∑_{i₁…i_k} H^{(k)}` and
   literal eq. (4) (`KBodyThreshold.sum_ordered_eq_sum_subsets`,
   `KBodyThreshold.sum_subset_norm_le_of_eq4`, `KBodyThreshold.sum_ordered_avg_le_of_eq4`);
   `FT/Generic/Stabilizer/KBody.lean` lifts all three to end-to-end continuous-time universal
   fault-tolerant threshold theorems for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`),
   time-integrable `k`-body Hamiltonians, infinite-dimensional baths, and arbitrary unbounded bath
   dynamics (`HilbertMB.StabKit.threshold_preskill_prep_gateSet`,
   `HilbertMB.StabKit.threshold_kbody_prep_gateSet`,
   `HilbertMB.StabKit.threshold_kbody_factorial_prep_gateSet`). Not found in the
   sources checked. With random Pauli frames around `Z`-type `k`-body terms
   (`KBodyPhases.sum_errorProbK_superset_le`): if `Σ_{T∋a} |J_T| ε^{−#(T∩S)} ≤ 1` on `S`, then
   `P(E ⊇ S) ≤ (eε)^{2#S}`: the rate is squared, only the part of a term inside `S` is charged, and
   no factorials enter; `KBodyPhases.twirl_kUnitary` shows these are the probabilities of the
   twirled channel. Open: square-summable strengths for `k ≥ 3`, a hypergraph analogue of
   `haf² ≤ perm` (exact numerics up to 12 sites find no counterexample,
   `docs/research/baths/kbody_random_frames.md` §6). For an arbitrary finite bath and arbitrary
   couplings (`FrameSquaring.twirled_errorProb_le`, FT/Hamiltonian/Twirling/FrameSquaring*): if the fault paths of one
   period are locally bounded with rate `ε`, random Pauli frames give
   `P(E ⊇ S) ≤ ((3/2)ε)^{2#S}`; `FrameSquaring.ptr_twirl_eq` shows these are the probabilities of
   the twirled channel, for any bath state. This answers, in the twirled setting (ideal frame gates,
   independent frames, Winick et al. 2212.07500), the question of Ng–Preskill (0810.4953) whether
   the rate can be squared for coherent noise with a bath; neither this bound nor the `k`-body one
   contains the other (this one charges every coupling at a site).
   End to end (`FrameSquaring.frame_tower_threshold`, FT/Hamiltonian/Twirling/FrameSquaringCircuit, FrameSquaringThreshold):
   for the Clifford circuits of the library's Steane tower (preparations, `H`, `S`, `CNOT`, waits,
   Pauli measurements), with after each location an arbitrary unitary on its qubits and one bath
   shared by all locations, each conjugated by a fresh ideal random Pauli frame, the Born-rule
   outcome law is the average of the stochastic laws over Pauli histories (`physLaw_eq_out`), and
   if the space-time fault paths are locally bounded with rate `ε < √(2p_th/9) ≈ 8.2·10⁻⁴`, every
   accuracy is reached at high enough levels. Without frames the library's coherent threshold on the
   same tower is about `9.5·10⁻⁸` in amplitude (`thresholdRate_cohS`), so the frames gain a factor
   of about 8600, `ε_th ≈ √p_th`, the "much higher estimate" Ng and Preskill ask for, in the twirled
   setting. With injected magic states (`FrameSquaring.frame_inj_statDist_le`,
   FT/Hamiltonian/Twirling/FrameSquaringMagic): the same framed bath noise on the library's magic-injection tower (ideal
   raw magic states, encoded by noisy encoders), so universal computation, with the injection error
   `37|R|(9/2)ε²` that does not decrease with the level (no distillation inside the tower, as in the
   library's injection theorem). Not covered: noise on qubits outside locations, faulty or
   noise-dependent frames, and the locality of each location's unitary is a hypothesis on its
   coefficients. Not formalized: the continuum limit of the fine-step
   expansion (his eqs. (18)–(21)); the per-location form of his eq. (4) is a hypothesis; the
   corollaries assume the rate is at most `1`.

17i. **Postselection under coherent and correlated noise: a rigorous acceptance bound for one gadget,
   and no guarantee for unbounded postselection without an independence assumption.**
   `CoherentPostselection.infDist_accepted_le_choose`: under Gottesman's locally bounded noise with
   an arbitrary bath, rate `q` on `L` locations, if the fault-free path is accepted, then
   `p_acc ≥ 1 − ((1+q)^L − 1)²` and the normalized accepted vector lies within
   `C(L,t+1)(2eq)^{t+1} / √p_acc` of the good outputs (`markov_acceptProb_ge`: the Hilbert-space
   model of Gottesman's Section 16.3). This makes rigorous, for an arbitrary bath, the sketch of
   Ng–Preskill eq. (73); the CP analogue `p_acc ≥ ∏(1−ε_k)` is in Fujii (1610.03632). Scope: one
   gadget of fixed size; distances between joint vectors, not reduced states.
   `CorrelatedPostselection.exists_fail_given_accept`: for any postselected circuit with at least
   `1/ε` locations where one fault is surely rejected and an undetected failing fault set after
   the last check, some local stochastic law of rate `ε` gives `P(fail | accept) = 1`. AGP
   (0703264, §2–3) say informally that their i.i.d. restriction is needed; we did not find this
   construction written. `CoherentNoThreshold.exists_accepted_fails`, a coherent version in the
   same model (ideal resting locations, contractions, rate `q`, a shared bath holding a fault
   counter): for every `w ≥ 1` and `q > 0`, after `w + ⌈π/(2q)⌉ + 1` locations the accepted part is
   nonzero (amplitude `sin^w θ`) and orthogonal to the correct outputs, so unbounded postselection
   has no threshold in Gottesman's model without a further assumption.
   `exists_hyps_hold_accepted_fails`: the same gadget also satisfies the hypothesis of the
   acceptance bound (paths with fewer than `w` faults give correct accepted outputs); the bound is
   not contradicted because its condition `((1+q)^L − 1)² < 1` fails at `L ≥ π/(2q)`.
   Without a bath, `CoherentLogicalBias.abs_acceptProb_sub_le_choose`: if pairings of fault paths
   with fewer than `d` faults do not depend on the logical input (a Knill–Laflamme-type
   hypothesis), the acceptance probabilities of two inputs differ by at most
   `2 C(2L, d)(eq)^d`, the coherent counterpart, for one gadget, of the Bayes step of AGP Lemma 4;
   numerics (`docs/research/postselection/coherent_postselection.md`, (C)) find no Markovian counterexample for
   the [[4,2,2]] and Steane codes. The hypothesis is shown satisfiable only for `d = 1`. In the
   no-threshold example, code checks are not modelled (the ideal circuit is the identity); locality is described in the
   docstring, not checked.
   `RepeatUntilSuccess.factory_norm`, `cultivation_factory` (FT/Postselection/RepeatUntilSuccess):
   repeating a bounded postselected unit until it succeeds removes the division by the acceptance
   amplitude. If one attempt's rejected branch has norm at most `r < 1` and its accepted branch is
   within `β` of a target (after a decoder, for instance), the whole factory, records kept, is within
   `β/(1−r) + r^N` of the target in operator norm, for every bath state. Instance: the coherent
   cultivation check stage repeated until success, with `β = C(L,t+1)(2eq)^{t+1}`; the rejected
   branch is a hypothesis (from the acceptance bound, `r ≈ √(2((1+q)^L − 1))`). This is the piece
   of AGP's own architecture (only bounded preparations postselected) under coherent noise with a
   bath that unbounded postselection lacks. It does not give AGP's architecture a threshold under
   coherent noise: their postselected unit (a level-`k` C4/C6 simulation of a C2 ancilla encoder)
   grows with `k`, the factory needs `qL ≲ ln 2` inside one attempt, and the resulting bound is no
   better than the library's coherent Steane tower (`docs/research/coherent-noise/coherent_teleportation_scoping.md`).

17k. **A rigorous explicit threshold for coherent non-Markovian leakage (Aliferis–Terhal,
   quant-ph/0511065).** `QCoh.exists_level_wrongProbQ_leaky` (FT/Tower/Coherent/Leakage): if every
   location is an LRU-0-Rec of at most `α` fine operations, each within amplitude `ε` of its ideal
   part, with ideal LRUs that return leaked qubits and gates ideal on non-leaked inputs, then
   `(1+ε)^α − 1 < 1/cohX` gives the coherent tower threshold; `ε < 1/(α(cohX+1))` suffices, about
   `2.2·10⁻⁷` in amplitude for `α = 13`. Aliferis and Terhal prove that a threshold exists, give
   numbers only for probabilistic leakage, and state (footnote 3) that for a coherent
   non-Markovian model their lower bound "has not been rigorously established". No AGP-style
   decoder wave is needed: a fault-free LRU-0-Rec is the ideal location for every input. Leakage
   spaces are modelled in the bath; `QCoh.flagNoise` (FT/Tower/Coherent/LeakageFlags) satisfies all
   hypotheses with leak flags in the bath and a resetting LRU, and returns a leaked input
   (`QCoh.flagNoise_leaked`); their direct-sum qubit space embeds isometrically
   (`QCoh.norm_leakEmbed`), but the register-level lift, noisy instances and a concrete LRU
   circuit are not formalized, and the constant is for the library's Steane–Clifford tower, not
   their `[[7,1,3]]` gadgets. Supporting: the tower theorem for any locally bounded fault weights
   (`QCoh.exists_level_wrongProbQ_exact_weights`) and coarse-graining of blocks
   (`IsLocallyBounded.coarse`).

17h. **Every decoder of the 2D toric code fails with probability at least 1/4 at phase-flip rate
   `p ∈ [1/4, 3/4]`, at every size `L ≥ 2`.** `Toric.one_fourth_le_one_sub_succProb`
   (Codes/Quantum/Toric/MLThreshold): so the maximum-likelihood threshold of the toric code under
   independent phase flips is at most `1/4`. Proof: flips at rate `1/4` are an erasure at rate `1/2`
   with a random fill; by cleaning and the self-duality of the torus at least half of the erasure
   sets support a nontrivial logical, on which any decoder is right at most half the time; larger
   `p` by degradation. Asymptotically `p_c ≤ 1/4` also follows from the erasure threshold `1/2`
   (Stace–Barrett–Doherty 2009, Kesten); the finite-`L`, every-decoder bound was not found in the
   sources checked, and may be folklore. The bound is code-specific: phase-flip noise is degradable
   with positive capacity. With it, DKLP's Nishimori-line facts on the finite torus
   (Codes/Quantum/Toric/Nishimori, formalization): failure as the expected wrong-class ratio of
   random-bond Ising partition functions (`Toric.one_sub_succProb_eq`), `E[Z(e+λ)/Z(e)] = 1`,
   optimality of the Nishimori temperature among all decoders, and Nishimori's 1981 correlation
   inequality (`Toric.abs_nishimori_corr_le`). Not proved: anything below `1/4`, and the phase
   boundary below the Nishimori point. Going below `1/4` by erasure-type decompositions fails
   (`docs/research/surface-memory/dklp_below_quarter.md`): the coordinate decomposition is unique and block
   decompositions give coarse lattices with bond probability at most `2p`; a better bound would need
   a percolation theorem below bond probability `1/2`.

17d. **Ogburn–Preskill's question on solvable groups, in the flux-braiding model (formalization,
   not new).** `FluxToffoli.no_toffoli_of_solvable` (Quantum/FluxToffoli): for a solvable group no
   product of control fluxes, their inverses and fixed ancilla fluxes conjugates the target as
   Toffoli on the encoding `{b, aba⁻¹}`; Mochon (quant-ph/0306063, §V.A) argues this in prose
   (`docs/paper-gaps/mochon04_solvable_toffoli.tex`). `FluxToffoli.a5_toffoli`: an explicit Toffoli
   in `A5` on Ogburn–Preskill's basis (quant-ph/9712048, §7.4), 35 pull-throughs (theirs has 16,
   not read here). Not covered: conjugating elements differing by the centralizer, the target used
   as a source, Kuperberg–Samperton's link-complement model, and quantum universality for
   nilpotent groups (open).

17l. **The third level of the Clifford hierarchy is not all semi-Clifford (formalization, not
   new).** `Clifford.SemiClifford.not_forall_mem_hierarchy_three_isSemiClifford`
   (Clifford/SemiClifford): the conjecture "All gates in C3 are semi-Clifford operations" (Zeng–
   Chen–Chuang, arXiv:0712.2084, as printed in Beigi–Shor, arXiv:0810.5108, §1) fails, by the
   7-qubit gate of Gottesman and Mochon (published in Beigi–Shor §1.1): `gm_not_isSemiClifford`.
   The proof formalizes Beigi–Shor's structural argument: the gate is in `C₃`, its inverse is not
   (kernel `decide` on signed permutations), a semi-Clifford gate is diagonal up to Clifford gates
   (`IsSemiClifford.exists_isDiag`, ZCC Proposition 1), so a semi-Clifford gate of `C₃` has its
   inverse in `C₃` (`inv_mem_hierarchy_three`). Semi-Clifford is taken in its weakest reading (one
   maximal abelian Pauli subgroup mapped into Paulis); Beigi–Shor's Definition 1.2 implies it by an
   order argument (an abelian Pauli subgroup has order at most `4·2ⁿ`) that is not formalized.
   A certificate of a known refutation; the positive cases (`n ≤ 6`) and the
   generalized semi-Clifford conjecture (open only for `n = 4`, `k ≥ 5`) are not treated.

17e. **The cubic code's generalized energy barrier (Temme): logarithmic lower bound, and
   logarithmic walks for a new family of planar logical operators.**
   `RGDecoder.Cubic.logb_lt_genBarrierMax` (FT/Decoding/RG/CubicGenBarrier): Temme's generalized barrier
   (arXiv:1412.2858, eqs. (78)–(79), unit couplings) of Haah's cubic code exceeds `log₂₀ L − 1`
   for `L ≥ 100`, given a nontrivial `Z` logical operator, as a corollary of Bravyi–Haah.
   `RGDecoder.Cubic.planar_upper` (FT/Decoding/RG/CubicPlanar): for `L = 2^n` the planar operators
   `T_c = tr(ω^c (A+ωB)^{L−1})` (from `h = A²+AB+B² = (A+ωB)(A+ω²B)` over `F₄`) and their
   translates are reached by single-qubit walks with at most `48n + 24` violated checks.
   Stengele–Caha–Capel–Warzel (arXiv:2609.39959) state that no upper bound on the generalized
   barrier is known. Numerics (`docs/research/qldpc/cubic_generalized_barrier.md`, not Lean): boxes and
   all tested syndromes decompose into cheap pieces, and the 3D fractals and the planar `T_c`
   span the logical group at `L = 8` and all but one dimension at `L = 16`; this suggests
   `ε = Θ(log L)`, which would give Temme an explicit mixing time `L^{O(β)}`. Not proved: that the
   `T_c` are not stabilizers, generation of the logical group, the decomposition for all
   syndromes, any upper bound on `ε`. The certificate classes are incomplete (a cut planar
   operator lies outside their span, though a direct walk is cheap), so no uniform proof method
   is known; the line is stopped there.

17b. **Measurement-free classical computation under coherent non-Markovian noise.**
   `MFTower.wrongProb_tower_le`, `MFTower.exists_level_wrongProb` (FT/MeasurementFree/
   CoherentNoise.lean, 299 lines): the measurement-free classical tower, with any bath and every
   coherent amplitude `q < 1/532896`, gives a wrong final bit at level `m` with probability
   `≤ (((1+p_m)^T − 1)‖ψ₀‖)²`, `p_m = (532896q)^(2^m)/532896`. The constant is about 47 times
   below the measured tower's `1/11232` because the majority votes are coherent (both are proved
   bounds, not true thresholds). Limits: classical bits and gates mapping basis states to basis states (resets included) only, the guarantee
   is for the final readout, which is read without faults, gates have long range, all bits start
   at 0, resets need a bath that takes up the old values. Refereed correct
   (`referee_measurement_free_nogo.md`). Prior work on measurement-free
   classical towers: arXiv:2601.20818 (Toom-corrected registers in a self-simulating hierarchy).

18. **Minor.** `ArbitraryGates.forgetsInput_two` (two-qubit gates, critical noise at most
    `0.3925`); `two_mul_sq_div_le_of_noise_step` (the χ² method cannot go below about `0.3596`;
    numerics with a side system of dimension 3 put the best one-qubit step coefficient at
    `3λ²/(1+2λ)` for the χ² of the library, the Kubo–Mori metric and the largest monotone metric
    alike, so no such divergence improves `0.3925`, and a paper argument shows that treating the
    noise on both inputs of a gate jointly does not help within the linear recursion either:
    `docs/research/limits/outlook_nogo.md`);
    `StabCode.exists_level_card_ge` and `StabCode.sq_le_of_level_growth` (standard level-set
    bounds, used for the weight-4 conjecture); `TCount.Circuit.tCount_ge_of_pureCubic` (the
    isotropy floor `2n + 1` of Mazumder, arXiv:2610.01024v3, Corollaries 16 and 18, formalized: a
    known result); `BoundMagic.bound_magic` (bound magic on every odd number `n ≥ 3` of qubits, the
    theorem of Kitzinger–Eisert–Kunjwal, arXiv:2611.34872, formalized for single-qubit targets, with
    `BoundMagic.boundSet_unit_eq_stabSet`: `B_1 = STAB_1`);
    `PostselectionCost.attempts_ge` (postselection on bounded checks costs a power of the target
    error, in a simple model); `TCount.cczLayer_numT_ge` (every postselected Clifford+T computation,
    adaptive branches included, preparing `m` CCZ states uses at least `3m` `T` gates: the stabilizer
    nullity bound of Beverland et al., formalized); `FowlerCircuit.injectionFail_le`,
    `FowlerCircuit.tvDist_injectedLaw_le`, `FowlerCircuit.injected_magic_fidelity_ge` (corner
    injection of a magic state into a surface-code patch with the printed Fowler circuit under
    depolarizing noise: the logical X and Z laws are those of the raw state up to
    `430 p + O(p^(3/2)) + O(T d ρ^d)`, uniformly in `d`; linear injection error is well known from
    fault counting and simulation, Li arXiv:1410.7808; the constants are useful only for very small
    `p`; `FowlerCircuit.postselectedFail_le_directCoeff`: discarding the shots in which a check near
    the corner fires in the first two rounds lowers the leading term to `34/5 p` (basis Z) and
    `58/15 p` (basis X), which comes only from single faults on the direct lines at the corner
    (`directLinks_undetected`), at a rejection rate `231 r(r+1) p`; the coefficient is exact
    (`FowlerCircuit.le_postselectedFail`, `FowlerCircuit.tendsto_postselectedFail_div`: the failure
    divided by `p` tends to it as `p → 0` at fixed size, for every minimum-cost decoder with these
    weights); the `p²` term dominates above `p ≈ 3·10⁻⁹`;
    `FowlerCircuit.distilled_injection`: fifteen such states fed into 15-to-1 distillation give
    error at most `35 δ³ + M`, jointly with acceptance, with `M` the logical failure of the Clifford
    part (the inputs are independent copies of a state with the proved expectations, the Clifford
    part is modelled as memory blocks whose failure the library bounds, and the distillation step
    is ideal; `QRM15.logicalZErrProb_le_cube`: `35 ε³` for all `ε ∈ [0, 1]`, known);
    `FowlerCircuit.tvDist_surgeryLaw_le`, `FowlerCircuit.tvDist_preservedLaw_le` (a joint `Z⊗Z` or
    `X⊗X` measurement by merging two patches of the printed circuit: the joint law of the outcome
    and the two measured logical operators is within a time-like term `ρ^(T+1)` and a space-like
    term `ρ^min(k+1, m-k)` of the ideal one, and the conjugate product keeps its law up to
    `ρ'^(m+1)`; explicit thresholds and constants by path counting; the library already had
    circuit-level surgery for the rotated code by cluster bounds; no split rounds, and the two
    sectors are two experiments, so this is not a statement about the output state;
    `FowlerCircuit.tvDist_jointLaw_le`: the conjugate product and the outcome have the right joint
    law in one experiment, so the conjugate product is right given the outcome; no logical Y-type
    operator is measured); `FowlerCircuit.traceDistance_decodedOutput_le`: for the merged rounds
    without data preparation or final data measurement, the decoded state of the outcome register
    and the two logical qubits is within the same space-like, time-like and conjugate terms of the
    ideal measurement of `L1 L2`, in trace distance, Y-type logical operators included; the input is
    error-free (seam qubits included), the split checks are ideal, and the output is a decoded
    logical state; `FowlerCircuit.diamondNorm_logicalMeasurement_sub_le`: encode, noisy merged
    rounds and decode form, for every fault set, the ideal `Z1 Z2` measurement followed by logical
    flips independent of the state, so the logical channel is within twice that bound of the ideal
    measurement in diamond norm; `FowlerCircuit.distilled_injection_surgery`: the distilled
    injection theorem with one joint measurement done by this noisy circuit; composition is at the
    logical level (ideal decoding and re-encoding between operations), the other blocks still use
    the `IsNoisyClifford` model, the factorization of the protocol through this measurement is a
    hypothesis; `FowlerCircuit.seamFail_le`, `FowlerCircuit.diamondNorm_seamMeasurement_sub_le`,
    `FowlerCircuit.distilled_injection_seam`: the same for one circuit of separate rounds, merged
    rounds and separate rounds, with noisy preparation and measurement of the seam qubits and
    truncated checks beside the seam, decoded at once (threshold `p < 1/1150`); still one merge per
    circuit, ideal encoding before and ideal checks after, composition only through ideal decoding
    and re-encoding, an outcome term growing with the rounds before the merge;
    `FowlerCircuit.Strip.stripFail_le`, `FowlerCircuit.Strip.diamondNorm_stripMeasurement_sub_le`:
    a row of any number of patches with every seam merged in its own window (any order, overlaps
    allowed), all in one noisy circuit decoded at once, is the ideal measurement of every
    neighbouring `ZZ` up to an explicitly bounded failure; these products commute and are Clifford,
    so the circuit alone distils nothing, and each seam is merged once;
    `FowlerCircuit.Layout.fail_sum_le`: for any layout of used qubits and checks per round (any
    sequence of merges and splits, any patch shapes), each logical observable fails with
    probability at most a sum over its boundary vertices, `p < 1/2450`; this covers one merge of
    any number of patches but not products on shared patches in sequence, where an error loop
    through several merges can flip an outcome (a counting theorem with loops is missing); `FowlerCircuit.injected_magic_state`, `FowlerCircuit.postselected_magic_state`:
    every qubit state with the two decoded expectations has fidelity at least `1 - δ` with the magic
    state; logical Y is not measured, the two expectations come from two circuits whose
    postselections are not treated jointly, and the trace-distance `2δ` statement models the decoded
    qubit as the input after random logical flips); `CovariantHKS.no_perfect_covariant_code`
    with `CovariantHKS.hS_notMem_krausSpan` (one qubit with dephasing and `H = Z + X`: the
    Hamiltonian is not in the Kraus span, yet no perfect covariant code exists, even with a
    noiseless ancilla; so the HKS condition is not necessary for the nonexistence of perfect
    covariant codes, answering the question of Zhou–Liu–Jiang, arXiv:2005.11918, Conclusion, in
    its literal reading; the example is elementary, and the authors may have meant a narrower
    question); `CovariantHKS.hasPerfectCovariantCode_iff` (for one system with a noiseless ancilla:
    a perfect covariant code exists if and only if there are density matrices supported in two
    eigenspaces of `H` with different eigenvalues that no `K_a†K_b` distinguishes; the HKS theorem
    follows as a corollary; the condition resembles the two-state code construction of Zhou et
    al. in metrology, and its novelty was not checked) and
    `CovariantHKS.NCopy.no_perfect_covariant_code_nCopy` (the counterexample for `n` qubits);
    `StabCode.Copies.exists_copies_placed` (disjoint copies of a code, each in its own square of the
    plane: with good qLDPC codes, cited, this shows that the interaction-length bound of Dai–Li,
    arXiv:2409.15203, cannot be improved for qLDPC codes of linear rate, which answers their
    question in that regime by an elementary construction; sublinear rate is open).

## In progress, nothing proved yet

* **Constant depth overhead (Aharonov–Ben-Or, quant-ph/9906129 §12, conjectured impossible)**
  (`constant_depth_overhead.md`, paper only, not refereed). In their model (no mid-circuit
  measurement, fresh qubits, block-wise decoding of each output from `r ≤ log^(2−δ)(1/ε)` qubits),
  simulating a depth-2 Bell-sampling circuit to error `ε` needs depth `≥ c δ log log(1/ε)`, so
  constant overhead uniform in `ε` fails there. Refereed (`referee_constant_depth.md`): three
  fixable errors (Le Cam instead of the Hellinger step; the Poincaré inequality of
  arXiv:2204.03455, Prop. III.2 and eq. (12), instead of a sub-Gaussian bound they do not prove;
  Efron–Stein instead of McDiarmid), after which the bound is unconditional; it covers
  `Θ(log)`-size blocks but not AB's own recursive scheme (blocks of about `(log 1/ε)^2.8`). The same holds for classical
  circuits, so this does not address the fixed-`ε` reading ABO meant; that stays open. Also: with
  noiseless polynomial-time post-processing, any depth lower bound for a no-input task implies a
  classical sampling lower bound (a barrier).

* **Knill's question whether postselected thresholds are strictly higher (2004)**
  (`knill_postselection.md`, paper only, not refereed). (a) In the model of
  Buhrman–Cleve–Laurent–Linden–Schrijver–Unger (perfect Clifford operations, depolarized
  non-Clifford gates) the standard and postselected thresholds coincide at `(6−2√2)/7`, at every
  acceptance. (b) In the noisy-CNOT model of Virmani–Huelga–Plenio, above the bi-entangling
  point `(8−2√6)/5` postselected circuits produce only mixtures of products over pairings of the
  qubits, so no GHZ₃ fidelity above `1/2` (VHP's simulation argument extended to postselection;
  the standard bound there is KRUW's `1 − 1/√2`, and the window between is open). (c) In the
  model of Aharonov–Ben-Or–Impagliazzo–Nisan without fresh qubits, postselection with acceptance
  `2^(−poly)` gives a positive threshold where the standard one is `0`, a strict separation, but
  by removing entropy rather than by detecting errors. No separation in a model with fresh qubits.

* **Noisy quantum circuits without fresh qubits (Aharonov–Ben-Or–Impagliazzo–Nisan, 1996): a
  complete proof that QNC¹ ⊆ Noisy_p[n^{O(polyloglog n)}]** (`abin_qnc1.md` §3, paper only;
  refereed, `referee_abin_qnc1.md`: correct modulo the unrefereed arXiv:2612.27326 of
  Anshu–Chen–Liu–Nguyen–Pattison, whose mid-circuit initialization, input layer and classical
  decoding are replaced by in-circuit gadgets). ABIN's printed Theorem 4 formula claims this size
  at depth `O(log n)`, but their proof supports only `n^{polylog n}`; two ABIN paper gaps
  (`docs/paper-gaps/abin_input_convention.tex`: one wire per input bit cannot compute parity, which
  also affects their quantum Theorem 4; the misprinted formula). ABIN's question whether the
  class is exactly QNC¹ (polynomial size) stays open. Ahn's 2004 thesis (unread, host blocked)
  claims a related depth blow-up. No Lean planned.
* **The degenerate quantum Hamming bound (Gottesman's thesis §7.3, open since 1997) is settled for
  qubit codes by Zhang–Chen (arXiv:2606.15558, unrefereed):** every qubit code `((n, K, d))`,
  `K > 1`, degenerate or not, satisfies the quantum Hamming bound. Our referee found no error
  (`referee_zhang_chen_qhb.md`). Grishin–Zabokritskiy (arXiv:2610.30088) claim a different proof
  of a more general statement. Lean: `d ≤ 8` is done (item 0c). **A new, shorter proof for every
  `t`, refereed** (`qhb_crude_route.md` §§1–7; `referee_qhb_crude_route.md`, both parts: correct, no
  gap): the crude intersection count `V_t(n) B_t(n,s) ≤ L_t(s)²` holds for every `t ≥ 1`,
  `n ≥ 6t − 1`, `1 ≤ s ≤ 2t` (a log-concavity bound on `B` and a step `E(s+2) ≤ E(s)` certified by
  ball arithmetic for `t ≥ 60`; an exact integer coefficient check for `t ≤ 59`, rerun by the
  referee), so with the Li–Xing reduction (`QCode.hamming_bound_of_lloyd`, in Lean) and Rains's
  length bound (quant-ph/9611001, Thm 15: `n ≥ 6t − 1` for every `((n, K > 1, 2t+1))`) it gives Zhang–Chen's
  Theorem 1 without their supplement S2–S8 (the exact intersection count, the length monotonicity,
  the node–edge charging and the certificates P1–P4). **Lean: for every `t ≥ 1` and every
  `n ≥ 6t − 1`, every qubit code, degenerate or not** (`QCode.hamming_bound_of_six_mul_sub_one_le'`,
  Quantum/Code/HammingBound/All, about 2300 lines: QHBStage2, QHBStep1, the bases, QHBParity and QHBStage4
  for `t ≥ 60` by a purely rational route with the step `E(s+2) ≤ κE(s)` checked on 40 intervals
  by `norm_num`, QHBStage5 for `2 ≤ t ≤ 59` by exact kernel checks); with Rains's length bound,
  in Lean for `t ≤ 9`, this gives every `n` for `t ≤ 9` (`QCode.hamming_bound_of_le_nine` and
  `_even`, Quantum/Code/HammingBound/UpToNine: Zhang–Chen's Theorem 1 in Lean for every distance
  `3 ≤ d ≤ 20`, no length hypothesis). **Now in Lean for every qubit code, every `d` and every
  `n`, with no citation left** (`QCode.hamming_bound_qubit`, Quantum/Code/HammingBound/Every: `K ≥ 2` and
  distance `≥ d` give `K · V_{⌊(d−1)/2⌋}(n) ≤ 2^n`, Zhang–Chen's Theorem 1), from Rains's Thm 15,
  odd distance, for every `t` in Lean (`QCode.six_mul_sub_one_le_card_of_distGE`, Quantum/Code/
  RainsFinal with RainsLift, RainsKernel, RainsLHS, RainsCert and ForMathlib/Algebra/{BinomialSubst,ChangeOfVariables}.lean
  BinomialSubst: one closed-form certificate at `n = 6t − 2` and the lift to shorter lengths). For qudits (`qhb_qudit.md`): the route works for `q ≥ 5`
  with the quantum Singleton bound in place of Rains, is thin for `q = 4` and fails for `q = 3`
  at `t = 25` without a better length bound, but the exact qutrit shadow LP excludes lengths up
  to about `4.5t − 1` (first feasible `n` for `t ≤ 10`), enough numerically (the route needs
  `≈ 4.44t`, a thin asymptotic margin; no all-`t` certificate pattern found, the line is
  stopped); Zhang–Chen (2606.22538) and Grishin–Zabokritskiy claim
  the qudit case, unrefereed. **Our proof for every `q ≥ 5`, uniform in `q`**
  (`qhb_qudit_uniform.md`, paper; **refereed: correct**, `referee_qhb_qudit_uniform.md`, margins
  recomputed independently in 50-digit arithmetic; the Li–Xing LP and two-centre identity for
  `q`-ary codes are standard steps not re-proved; **now in Lean unconditionally for every
  `d ≥ 5`**: `QCode.quditHammingBound` (`K·V_t(n) ≤ dⁿ` for every `((n, K ≥ 2, 2t+1))_d` code,
  degenerate and impure codes included) and `QCode.quditHammingBound'` (any distance `δ`,
  `t = ⌊(δ−1)/2⌋`), Quantum/Code/Qudit/{Step,Chain,Cert}, 1068 lines, one kernel certificate at
  `c₀ = 24` (67 s) transferred to every `c ≥ 24` by monotonicity, using a sharper closed-form
  pairing bound (§10 of the note, margins 0.0087 / 0.0027; §10 refereed correct, margins and
  interval coverage recomputed independently). **Extended to `d = 4`**:
  `QCode.quditHammingBound_four` (and `_four'` for any distance), every `d ≥ 4`, via Lemma 3 with
  `β = 3`, a per-target neighbour-sum pairing (`QuditStep.N_le_nb`) and a certificate at `c = 15`
  with per-cell bounds (Qudit/Cert4, 622 lines; 7 kernel chunks, 31 s; float margins 0.020 and
  0.043; about 900 lines with the generalized Lloyd, chain and step lemmas; refereed correct:
  pairing lemma, per-cell bounds and coverage checked, margins 0.02041 / 0.04276 recomputed).
  For `d = 3` only the short range is in Lean: `QCode.quditHammingBound_three_short`
  (`17n ≤ 72t`, from the Singleton bound and `V_t(n) ≤ 81^t`; Zhang–Chen eq. (8), 109 lines). The
  long range is **proved in Lean**: `QCode.quditHammingBound_three_long` (Quantum/Code/Qudit/
  QutritLong, 699 lines): every qutrit code, degenerate included, with `K ≥ 2`, distance
  `≥ 2t + 1` and `84(n − 1) ≥ 373t` has `K·V_t(n) ≤ 3ⁿ` (Zhang–Chen eq. (8) in this range; the
  crude route with Lemma 3 at `c = 8`, a `γ = 3/5` chain and kernel certificates in two regions,
  not their proof; refereed correct, `referee_qhb_qutrit_long.md`, with an independent exact
  check for `t ≤ 30`). So for `d = 3` only `72t/17 < n < 1 + 373t/84` is open. For the bridge
  between, in Lean (`QutritBridge`, 1141 lines): the exact two-ball count by its generating
  function, Zhang–Chen eq. (12), the termwise ratio bound, the moment identity, `F ≤ 0` beyond
  `2t`, and the reduction `QCode.quditHammingBound_three_of_core` of the bridge bound to an
  explicit inequality `BridgeCore t n`, whose tail half is proved (`core_of_tail`). Open: the
  core half (`1 ≤ s ≤` the split, about `1.85t`); the Lemma 3 chain is too weak at the lower end
  of the bridge (margins down to `−0.05`), so it needs a sharper lower bound on the ratios of
  `L`, not certificate work.
  Not covered: `d = 3` outside the short range, `K = 1` (`qhb_qudit_q34.md`: `d = 3` is blocked by the length
  bound, since the exact qutrit shadow LP for `t ≤ 10` shows no closed-form certificate pattern,
  `qhb_qutrit_certificates.md`). Before that, **in Lean
  conditionally**:
  `QCode.quditHammingBound_of_crude`, Quantum/Code/Qudit/{LiXing,Crude,Lloyd,HammingBound}, 874
  lines, proves the Li–Xing bound and the two-centre identity for qudits, the crude count, Lemma
  3_c, and that the crude inequality implies `K·V_t(n) ≤ dⁿ` for every qudit code; the crude
  inequality itself for `d ≥ 5` is not yet in Lean): the crude count `V·B_q(n,s) ≤ L(s)²` for
  every `q ≥ 5`, `t ≥ 1`, `n ≥ 4t+1` (shorter lengths excluded by Singleton); `s = 1` and the
  reduction of every `s` to one step inequality hold for all `c = q² − 1 ≥ 24`; the remaining
  sufficient condition is monotone in `c` and `n`, closed for `q ≥ 8` at `c = 63`, `n = 4t+1` by
  exact checks for `t ≤ 60` and `t`-uniform interval bounds beyond (worst margin 0.00085), and for
  `q = 5, 6, 7` by a sharper fractional pairing (margins ≥ 0.10). So the qudit QHB holds for every
  `((n, K ≥ 2, d))_q` code with `q ≥ 5`, impure codes included; `q = 3, 4` open. **Open dependency, shared with
  Zhang–Chen and Grishin–Zabokritskiy:** Rains states Thm 15 without proof ("Also from [6]", a
  manuscript on shadow bounds for self-dual codes); v1 had it for pure codes only ("it seems likely
  that this corollary holds for impure codes as well"), and v2 extends it to impure codes without a
  written argument (`rains_thm15.md`, `docs/paper-gaps/rains99_thm15_impure.tex`). The reduction to
  Thm 14 via `(|0⟩|c₀⟩ + |1⟩|c₁⟩)/√2` works exactly for pure codes (`A_Ψ = x A_C + y (B_C − A_C)`).
  Not readable from here: Rains, IEEE TIT 44 (1998), and Nebe–Rains–Sloane Thm 13.4.1. So the
  quantum Hamming bound is unconditional for `n ≥ 6t − 1` (every `t`), for pure codes, and for every
  `n` when `t ≤ 9` (exact Farkas certificates of the general-code shadow LP at `n = 6t − 2`, checked
  in integers, `qhb/rains_certs/`; in Lean for `t ≤ 9`, `QCode.six_mul_sub_one_le_card`,
  Quantum/Code/Rains/{General,GeneralEight,GeneralNine}, the shorter lengths by a padding lift of the
  certificate).
  **New, on paper for every `t`, refereed** (`referee_rains_thm15.md`: correct, no gap)**:** the
  odd-distance part of Rains's Thm 15 for every qubit code, impure and nonadditive included (no
  `((n, K ≥ 2, 2t+1))` code with `n ≤ 6t − 2`; the Hamming bound needs only the odd part).
  **The even-distance part too, on paper for every `t`, refereed** (`referee_rains_even.md`:
  correct, the LP exactly the library's, closed forms and residue computation rechecked
  independently)
  (`rains_thm15_proof.md` §9, matching-growth session): no `((n, K ≥ 2, 2t+2))` code with
  `n ≤ 6t+3`, by a closed-form certificate at `n = 6t+3` simpler than the odd one (product
  `Dm(i) = ∏_{k=t+1}^{3t+1}(i − 2k)`, `Dp(i) = Dm(i−1)`, weights `2^{2t}(3t+1−m)!/(t−m)!`, no
  free constants; at `n = 6t+3` every power of `4+3s` cancels and the residue integrands coincide
  exactly); checks exact for `t ≤ 40`. **In Lean for every `t`**
  (`QCode.six_mul_add_four_le_card_of_distGE_even`, Quantum/Code/Rains/{Even,EvenLHS,EvenFinal}, 459
  lines, no added hypothesis, impure and nonadditive codes included). So the whole length bound
  of Rains's Thm 15 holds for impure codes; its first sentence as printed is
  `QCode.rains_theorem_fifteen`. The "Moreover" part ("any `((6m−1, K, 2m+1))` is the even subcode of a
  `((6m−1, 1, 2m+1))`, in particular `K = 2`"): its count part, no `((6t−1, K ≥ 3, 2t+1))`, is
  certified exactly for `t ≤ 25` by a two-parameter certificate (§10, constants `16t/3` and
  `(76t+30)/15`), first in Lean for `t ≤ 7` (`QCode.not_distGE_of_card_eq_six_mul_sub_one`,
  Quantum/Code/Rains/Moreover, with the shadow LP for codes of any dimension `K`,
  `QCode.not_distGE_of_shadowLPK`), **on paper for every `t`** (`rains_moreover_every_t.md`, not
  refereed: the same family has closed-form weights, quadratic in `m` times a falling factorial,
  and a residue proof with `z = −s/(4+3s)`; exact checks for `t ≤ 60`; refereed,
  `referee_rains_moreover.md`: correct for every `t`, by independent sympy and exact checks up to
  `t = 90`; **in Lean for every `t`**, `QCode.not_distGE_of_card_eq_six_mul_sub_one`,
  Quantum/Code/Rains/MoreoverAll with RainsK3LHS, 744 lines, the `t ≤ 7` kernel certificates
  removed; the structural part by complementary slackness, `rains_moreover_structure.md`: a
  suitable dual forces the enumerators of a `K = 2` code to be pure and even, which for stabilizer
  codes is equivalent to the even-subcode statement, but such a dual is known only for `t ≤ 4`, so
  the structural part holds for stabilizer codes with `t ≤ 4` only, on paper); reduced by averaging over Haar-random 2-dim subcodes
  (Weingarten) to the `K = 2` LP at `6t−1` with one extra row `10A_d ≥ B_d` (exact for `t ≤ 4`;
  the `K = 2` feasible set there is the single extremal enumerator for `t ≤ 3`, the
  enumerator-level form of the structural part); the structural part is not treated. An explicit dual certificate of the general-code shadow LP at
  `n = 6t − 2` in closed form (product polynomials `g_B ± h` with constants `−5t/2`,
  `−(15t−8)/2`; weights by Krawtchouk inversion, `w_{2k} = w_0 C(t−1,k)/C(3t−1,k)` and
  hypergeometric companions), proved valid for every `t` by a residue computation (substitution
  `z = −s/(4+3s)`, then two cubics coincide); the `w` family in `rains_w_family.md` (tcount
  session), the shadow weights twice independently (`rains_w_family.md` and
  `qhb_crude_route.md` §12 (8)); exact step checks for small `t`, the whole certificate exact for
  `t ≤ 80`; the padding lift gives every `n ≤ 6t − 2`; the `w` part refereed by the other session (no
  error), the assembled proof in `rains_thm15_proof.md`. With the crude route this makes the
  quantum Hamming bound unconditional on paper for every `t` and every `n`, with no citation
  left. The reduction to Thm 14 cannot cover impure codes: the
  Bell-form `K = 1` LP is feasible at `6t − 1` once purity is dropped (`qhb_crude_route.md` §12).
* **Steane's 1998 conjecture on BCH codes, proved on paper** (`old_ftqc_open_questions_2.md`,
  outlook-nogo session, not refereed; quant-ph/9809054 §4: "I conjecture that the dual of a BCH
  code of length 2^m −1 is doubly even whenever the code contains its dual", checked there for
  `n ≤ 127` and used for transversal gates of `[[255,143,15]]`). Stronger, five-line proof: every
  self-orthogonal binary cyclic code of odd length is doubly even (the overlaps `c_k` of a word
  with its cyclic shifts sum to wt², are even for `k ≠ 0` and pair up as `c_k = c_{−k}` since
  `n` is odd, so `wt² ≡ wt mod 4`). Probably folklore (it also follows from McEliece's 1972
  divisibility theorem); no source found that makes the connection. **In Lean**
  (`CyclicCode.steane_conjecture`, `CyclicCode.four_dvd_hammingNorm`,
  `CyclicCode.four_dvd_hammingNorm_dual`, Classical/Cyclic/DoublyEvenDual, 200 lines), with the
  use Steane made of it: every CSS code `C_X = C_Z = C⊥` from a dual-containing binary cyclic code
  of odd length is preserved by transversal `H` and `S`, in particular every quantum BCH code of
  his construction (`CyclicCode.dualCSS_transversalS`, `CyclicCode.steane_bch_transversalS`,
  Codes/Quantum/Transversal/CyclicClifford, from the library's Gottesman §12.1 theorems). Not
  done: which logical gate they perform; the parameters of Steane's `[[255,143,15]]`.
* An attempt at Aharonov–Ben-Or–Impagliazzo–Nisan's 1996 question "is the power of noisy quantum
  circuit exactly QNC¹?" (quant-ph/9611028 §7; `abin_noisy_qnc1.md`, paper, not refereed).
  Proved from ABIN's theorems: `NoisyP = QNC¹` (local stochastic noise, no fresh qubits,
  measurement only at the end) iff some measurement-free scheme with fresh qubits has constant
  depth overhead (size `2^{O(depth)}` allowed); ABIN's quasi-polynomial bound comes exactly from
  the polylog depth overhead. Candidate (sketch, a lemma to prove): concatenation with
  measurement-free error correction at level `k` only every `m_k = k²` steps; depth overhead
  `∏(1 + r/k²) < ∞`, and `L_k ≥ 2L_{k−1} − 2k² − O(log k)` still gives doubly exponential
  suppression. Closest known: Anshu et al. 2612.27326 (QNC⁰ only). Open: the full ExRec analysis
  for long windows (five points listed). Independent prior-art check (`abin_prior_art.md`): the
  reduction is ABIN's own remark (§§1, 7 ask verbatim for "a constant blow-up in depth"), so not
  new; Aharonov–Ben-Or (quant-ph/9906129) **conjecture the answer is negative** ("whether it is
  possible to reduce the time cost to a constant ... We conjecture that the answer is negative"),
  so a proof of the sparse schedule would refute a published conjecture; Gottesman (1310.2984
  §8) has constant time overhead with measurements and free classical decoding; no sparse
  cross-level schedule found in the literature. **Status: open; the candidate fails as
  sketched** (`sparse_ec_window_lemma.md`, paper, not refereed). The window level reduction and
  `L_k ≥ 2L_{k−1} − 2m_k log f − …` hold under explicit gadget hypotheses, but (a) lower-level
  clocks must restart before each level-`k` correction, which forces `m_k ≥ 2m_{k−1} − r`;
  (b) the correction depth is not constant: a coherent decoder is nonlinear, so it needs
  Toffolis, and those need their own lower-level corrections, `E_ℓ ≥ 2E_{ℓ−1}` for distance-3
  CSS codes; (c) exact criterion: suitable `m_ℓ` exist iff `Σ_ℓ (E_ℓ/2^ℓ)^{1/2} < ∞`, which
  fails for `E_ℓ ≥ 2^ℓ`. Heuristically this gives `Ω(log log n)` overhead, no better than Anshu
  et al., consistent with Aharonov–Ben-Or's negative conjecture. What would rescue it: an open
  "pair-tolerant gadget" lemma (one bad pair corrupts at most `t` sub-blocks and the footprint
  does not grow through the window; distance-5 codes the candidate). Prior art
  (`abin_prior_art.md` §5): Lemma C (no linear coherent decoder) is folklore, Lemma F (no
  Hadamard from permutation-and-phase gates with ancillas) is known in substance (Shi
  quant-ph/0205115; detection-incoherent operations, Theurer et al. 1806.07332); only their
  combination into the recursive obstruction `E_ℓ ≥ 2^ℓ` appears new, and it is a limit of this
  proof strategy, not an impossibility theorem. **Line closed** (`sparse_ec_window_lemma.md` §9,
  sketches, not refereed): the pair-tolerant Lemma P holds in a Steane-style design (fan-out
  forests, private decoders; one fault corrupts one sub-block position), so Clifford layers can
  get constant overhead if decoders of depth `O(log t)` exist; but each Toffoli layer still costs
  `≈ ρ^K` with `ρ = d+1 ≥ 2`, so `Θ(log n)` Toffoli layers give overhead
  `(log n)^{log ρ/log(t+1)}`, never constant and worse than Anshu et al. No-go in a model
  (Proposition N): self-similar measurement-free schemes whose teleported Toffoli needs a decode
  before its non-Clifford correction (forced by Lemma H; Lemma G: a Clifford online part with any
  offline ancillas, magic states included, gives only logical Cliffords) have overhead
  `≥ (c log n)^{1/log₂(t+1)}`. Not covered: codes with a transversal non-Clifford gate, codes
  growing with the level, non-concatenated schemes. Refereed (`referee_sparse_ec_window.md`,
  §§1–8): Theorem B and Proposition D correct; the verdict "fails as sketched" right, but for the
  data-gate obstruction (Toffoli gadgets), not the EC cost, which is specific to distance 3: a
  code family with an `O(log n)`-depth coherent decoder and `t = n^{Ω(1)}` might evade the EC
  part; the nesting restart is needed only around mixing layers; Lemma C correct and extends to
  every Clifford decoder, but its corollary "Toffoli depth ≥ 2 for every distance-3 CSS code" is
  false (Shor's [[9,1,3]]); Lemma F correct and generalizes (exact unitaries from monomial or
  Clifford gates with ancillas are monomial or Clifford); the step to "a correction at every
  level" becomes a proof under the gadget hypothesis for codes with monomial or Clifford
  transversal groups, up to one gap (an Eastin–Knill statement with entangled ancillas).
* Dennis–Kitaev–Landahl–Preskill's own local rule for the 4D toric code (quant-ph/0110143, compared
  there with a heat bath only through an "effective temperature") has no threshold for local
  stochastic noise (`dklp_no_threshold.md`, paper; refereed, `referee_dklp_no_threshold.md`:
  correct, no gap, rule as in DKLP §X.2, three wording fixes; the class schedule is an added
  assumption; survey of the DKLP, Preskill 1997
  and Kitaev 1997 open points in `dklp_open_questions.md`): for every `p > 0` and `ε > 0`, a noise
  of rate `p` that only creates errors in one plane makes every minimum-weight correction fail
  with probability `≥ 1 − ε` after `T₀(p, ε)` rounds, independent of `L`; by domination of an
  Ising heat bath with positive field, invariance of its box Gibbs measure, and a convexity
  bound on the density. Toom's rule in the same code has a threshold (`threshold_both`), so the
  anisotropy is essential. A short corollary of known facts in infinite volume (Kozlov–Vasiliev,
  Lebowitz–Maes–Speer, cited through Gács 2306.13226); new only for DKLP's rule in the 4D code,
  uniform in `L`. Not covered: independent symmetric noise. **In Lean**
  (`SweepRule.Isotropic.no_threshold`, FT/LocalDecoder/SweepRule/Isotropic/{Plane,Compare,Gibbs,Seeds,
  NoThreshold}, 1693 lines): for `0 < p < 1`, `ε > 0` and a window `w` there are `L₀, T₀`
  depending only on `p, ε, w` such that for every `L ≥ L₀`, every schedule of edge-disjoint
  classes in which each face is updated in every window of `w` steps (weaker than the note's
  schedule), and every `T ≥ T₀`, some noise, local stochastic of rate `p` for every value of the
  coins (it may depend on the schedule), makes every minimum-weight correction leave a logical
  error (odd parity across every position of the plane) with probability `≥ 1 − ε`. Not in
  Lean: independent noise, other final decoders, the dual (`X`) errors. Audited (round 8 of
  `audit_vacuity_2026-12-25.md`): nonvacuous; the noise is genuinely local stochastic at rate `p`,
  `Fails` is satisfiable and not automatic; Lean does not yet prove that an admissible schedule
  exists (a lemma for `w = 21` is recommended); now proved, `SweepRule.Isotropic.exists_schedule`
  (every `L`, edge-disjoint classes, every face in every window of 21 steps).
* DKLP's "we can dispense with measurement" (§X.A) for Toom's rule, both sectors
  (`dklp_measurement_free.md`, paper, not refereed): a local measurement-free circuit (CNOT
  extraction into fresh ancillas, CCZ/CCX updates, ancillas discarded and refreshed; 21 steps per
  round) has a threshold under local stochastic Pauli noise on every location, by an exact
  reduction to the library's `threshold_toomRule`; the CCZ step gives no kickback into the other
  sector. Crude: the reduced rate is `κ p^{1/β}` (`κ = 338`, `β = 102`). The circuit is the one
  simulated by Park–Maskara–Kalinowski–Lukin (2408.09524); no proof found. Not covered: non-Pauli
  noise, DKLP's coin rule. Refereed (`referee_dklp_measurement_free.md`): correct in all parts
  (state-vector test, 255/255 runs equal the frame prediction); sharper constants from the same
  cause sets, `κ = 203`, `β = 24`; channel-level antecedent Drechsler–Oreg–Aharonov 2610.05589
  (Toom in 4D under Pauli faults, without gate-level hooks); novelty of the circuit-level proof
  stands. Revised after the referee: late faults charged to the next round and sectors reduced
  separately give `κ = 55`, `β = 6` on paper (second referee report: correct; exact values `κ = 49`,
  `β = 6`, checked by an independent multi-round simulation). **In Lean for Pauli frames**
  (`SweepRule.Unitary.frame_threshold`, FT/LocalDecoder/SweepRule/Unitary/{Frame,Reduction,Threshold}, 946
  lines, with `β = 7` and a crude cause count): for local stochastic faults of rate `p ≤ r^7` on
  the locations of `T` rounds, except with probability `2(T+1)L⁴(causes·r/θ)^{⌊L/4⌋/c}`, after
  `L + 1` clean rounds the `Z` errors are a boundary and the `X` errors a coboundary, for every
  choice of Pauli errors on the faulty locations. The gate action on frames (CCZ included) is a
  definition in Lean; **part B now proves it on Hilbert space**
  (`SweepRule.Unitary.circuit_threshold`, FT/LocalDecoder/SweepRule/Unitary/{Hilbert,Circuit,Gates}, 848
  lines): with the CNOT and CCZ layers built from the library's `Clifford.cnot`/`Clifford.ccz` and
  the Hadamard layers from `Qubit.hadamard`, except with the same probability, for every choice
  of Pauli errors on the faulty locations and every code state `ψ`, the ancilla outcomes are
  determined and the final data state is `±ψ`. Limits: Pauli noise only (errors given by their
  action on basis states, not linked to the library's Pauli matrices), perfect encoding, `L + 1`
  clean rounds, no reference system; the second half round is the first conjugated by
  Hadamards (same measurement as the note, slightly different gate list). With this, D1 (local
  stochastic noise) and D3 (Toom's rule, Pauli noise) of `dklp_open_questions.md` are Lean
  theorems. The sign is now uniform in `ψ`. **General local noise, as operators**
  (`SweepRule.Unitary.decouples_threshold`, Unitary/{Gadget,Environment}, 492 lines): with the same
  failure bound, outside the bad event, for every finite environment and reference system and
  every choice of operators on the environment plus the faulty qubits of each step, the circuit
  acts as `1 ⊗ V ⊗ 1` on every state whose data part is encoded: the data decouple. Matches
  Aharonov–Ben-Or §2.10 and AGP's adversarial stochastic noise; not covered: their small-rotation
  and Hamiltonian-bath "local noise", coherent action on discarded ancillas. **Channel form**
  (`SweepRule.Unitary.memory_threshold`, Unitary/Mixture, 377 lines): with an isometric adversary
  after each step on the faulty qubits and an environment (it may read the ancillas discarded
  earlier), mixed over fault sets with local stochastic weights, for every unit vector on
  data ⊗ environment ⊗ reference with encoded data, the trace distance between the final state of
  data ⊗ reference and the initial one is at most the failure bound. So the measurement-free 4D
  memory protects entanglement with a reference under this noise; limits: perfect encoded start,
  `L + 1` clean final rounds, a tiny threshold, one fixed finite environment. **Next, under way:**
  a threshold for AGP §11 Hamiltonian-bath ("local") noise, `dklp_measurement_free_next.md`, via
  a crowded-walk lemma (its abstract part in Lean: `LinkedSets.exists_linked_of_walk`,
  FT/Counting/FaultClusters/LinkedWalk, 175 lines; the Toom-specific part refereed correct, `referee_dklp_nonmarkovian.md`,
  including adversarial numerics and the match with the library's Hamiltonian-noise module).
  **Part A in Lean** (`SweepRule.Unitary.memory_threshold_linked`, Unitary/Linked, 391 lines): a
  fault set that is not harmless contains a linked set of `≥ ⌊L/4⌋/3232768 + 1` locations
  (`linked_of_not_harmless`), so `memory_threshold` holds with threshold `p₀ = e^{−477}/45056 ≈
  10^{−212}` (instead of `< 10^{−10⁶}`) and bound `exp(352·T·L⁴(p/p₀)^{n₀}) − 1`; the bound decays
  in `L` only from `L ≈ 1.3·10⁷`, so neither version contains the other. **Part B in Lean**
  (`SweepRule.Unitary.hamiltonian_threshold`, Unitary/{Periods,Hamiltonian}, 619 lines): with
  Hamiltonian noise `1⊗H_B(t) + ∑_l H_l(t)` coupling the qubits to one finite-dimensional
  environment (any continuous self-adjoint `H_B`, `‖H_l‖ ≤ η`), the trace distance from the
  encoded state is `≤ 3(exp(352·T·L⁴(η/p₀)^{n₀}) − 1)`. Restrictions, in the docstring: discarded
  ancillas leave cleanly, the environment starts in a product state, steps are instantaneous,
  perfect start and noiseless final rounds. The product-state restriction is removed by
  `hamiltonian_threshold_correlated` (Unitary/Correlated, 344 lines): any initial state of
  data ⊗ environment ⊗ reference with every component encoded, arbitrarily entangled, with the
  constant 4 instead of 3. **Long-range correlated noise** (Aharonov–Kitaev–Preskill,
  quant-ph/0510231, condition (5); Unitary/LongRange, 434 lines): `many_body_threshold` (terms on
  at most `m` qubits with total strength `≤ ρ^m` at each qubit), `long_range_threshold` (AKP's
  pairs, `∑_{q'} g_{qq'} ≤ η ≤ p₀²`, bound with `√η`) and `power_law_threshold` (couplings
  `λ(1+d)^{−α}`, `α > 4` on the 4D lattice). AKP's noise model for a measurement-free memory, not a
  new answer to an open question; the hypothesis is AKP's (5) at each time (time unit `t₀ = 1`);
  **sharp for this scheme**: `power_law_no_threshold` (Unitary/LongRangeFailure, 450 lines): for
  every `α ≤ 4` and `λ > 0`, for all large `L` there are couplings obeying the same hypotheses and
  two orthogonal encoded states with the same output (fresh ancillas in `|+⟩` add up to a logical
  `X` controlled by one environment qubit), so `α > 4` is exactly the condition for this scheme;
  not a general no-go (no proof that AKP's `z > D` is necessary for every scheme was found);
  refereed correct and sharp (third addendum of `referee_dklp_hamiltonian.md`);
  **logical CNOT between two such memories** (`cnot_frame_threshold`, Unitary/CnotFrame and
  FT/LocalDecoder/SweepRule/HigherDimension/Network, about 740 lines): transversal CNOTs in either direction on any fixed schedule,
  local stochastic Pauli faults of rate `p ≤ linkedRate`; except with probability
  `≤ linkedBound T L p` every joint Pauli error on the faulty locations is corrected in both
  blocks; same threshold and bound as one memory (rate `2p` if the blocks fail separately).
  **on state vectors too** (`cnot_circuit_threshold`, Unitary/CnotCircuit, 499 lines): the CNOT
  acts on the vectors (`cnotVec`), the frame rule is derived from it (`circ2_eq`), and except with
  the same probability the faulty circuit maps every encoded two-block state `ψ` (entangled
  allowed) to `± Vψ`, `V` the ideal CNOTs, with one sign for all `ψ`. Pauli faults, perfect
  encoded start, two blocks, at most one CNOT per round; refereed genuine (the frame rule is
  derived from the gate on vectors; the code condition is exactly `C ⊗ C`); **and under
  Hamiltonian noise** (`cnot_hamiltonian_threshold`, Unitary/{Register,CnotHamiltonian}, about
  1165 lines with the general clocked-register refactor, refereed statement-preserving): two
  blocks, any CNOT schedule, one Hermitian coupling per place of norm `≤ η` acting jointly on both
  blocks, any Hamiltonian of one common environment; for every unit `Ψ` of data, environment and
  reference with encoded data, the output is within `4·linkedBound T L η` in trace distance of
  that of the ideal CNOT circuit (`2η` for couplings on one block each). Not covered: other
  gates, noise during a gate, imperfect encoding, noise in the last `L + 1` rounds, long-range
  couplings for two blocks; refereed faithful (`referee_dklp_cnot.md`). **Limit of the gate
  set** (`MeasurementFree.clifford_ne_tGate`, `mixture_ne_tGate`, `monomial_ne_hadamard`,
  FT/Limits/NoiseThreshold/MeasurementFreeUniversality.lean, 427 lines; folklore after Jozsa–Van den Nest 1305.6190, not
  claimed new): without measurement, no Clifford unitary with any ancilla state, nor a random
  mixture of them, comes within `(1/√2)/2` (resp. `(1 − 1/√2)/2`) of a `T` gate on some input, and
  no monomial unitary within `1/2` of a Hadamard (refereed correct, constants in the usual
  trace distance, `referee_measurement_free_nogo.md`). So magic-state injection needs a decoded
  value to control gates; the unrefereed sketch (Part 8 of `dklp_logical_gates_theorem_a.md`)
  now uses the library's measurement-free classical tower for it, estimated at 1750–3100 lines
  for that gadget. arXiv:2601.20818 has measurement-free universal computation in 2D
  with a concatenated code under a fault-path bound, and notes that the bound holds for weak local
  system-bath couplings (the argument of Aliferis–Gottesman–Preskill); new here are the
  topological code without hierarchy and the formal proof. Ponarovsky
  2610.38847 claims more with measured syndromes, new here are the measurement-free circuit and
  the formal proof; refereed correct (`referee_dklp_cnot.md`: Part 5 as mathematics, the Lean
  statements faithful, the in-place generalizations keep every earlier statement);
  LongRange refereed faithful to
  AKP (addendum in `referee_dklp_hamiltonian.md`). Statement refereed faithful
  (`referee_dklp_hamiltonian.md`: no hidden triviality, `η` is exactly the AGP/AKP noise strength
  with `t₀ = 1`). Prior art
  (`dklp_nonmarkovian_prior_art.md`): no paper combines the 4D code, no measurement,
  non-Markovian bath noise and a trace-distance conclusion; closest is Dünnweber–Styliaris–Trivedi
  2601.20818 (2D concatenated, fault-path bound assumed), and 2610.05589 and 2612.22323 name this
  noise as open.
* A malicious bath for Terhal–Burkard's question (quant-ph/0402104 §6; `malicious_bath.md`, paper
  only, not refereed): a finite-dimensional bath with `H_B = 0` and system-local couplings of
  bounded norm (`λ₀t₀ = 3π/4`, not small) whose flag, shared by all qubits of a step, is `1` with
  probability `p` and then swaps every qubit with fresh junk; every scheme's logical error is at
  least `p/2` per step at every level, while `⟨B⟩ = 0`, the two-point functions, Ng–Preskill's
  `ε² = O(p)` and the state-dependent norms are all small. So no threshold parameter can be
  continuous in the bath state or built from finitely many moments; the noise is a globally
  correlated rare event, which is why. Open: Gaussian-dominated baths. Refereed
  (`referee_malicious_bath.md`): correct in substance but folklore in content (cosmic-ray bursts,
  Clader et al. 2101.11631, Preskill 1207.6131); new only as an explicit instance in TB's
  framework with their norms and NP's `ε²` computed. Two errors to fix: the swap needs idle
  steps (the claim "for any `H_S`" is false), and the corollary holds only for parameters
  continuous and small at `p = 0` (the operator norm on the support is continuous here, `3π/4`).
  Low priority.
  The positive side (`gaussian_dominated_bath.md`, paper, no novelty claimed): domination of all
  correlators by a Gaussian hafnian does not suffice for Ng–Preskill's proof, which also uses an
  exact Gaussian resummation (their eq. (48)); proved only the threshold for mixtures of Gaussian
  baths with a uniform NP parameter (elementary convexity; the sup is needed, as the malicious
  bath shows). Then (`gaussian_domination_question.md`, paper, elementary): for commuting
  (classical) baths, absolute-moment domination by a hafnian does give NP's local noise condition,
  with `ε² = 2E` (better than NP's `2eE`), by a per-realization Duhamel bound and
  `haf(A)² ≤ perm(A) ≤ ∏ row sums`; non-commuting baths under domination remain undecided (no
  counterexample mechanism besides the malicious one, which violates domination). Refereed
  (`referee_gaussian_domination.md`): (i) correct; (ii) only for zero-mean components (random
  displacements are not covered); (iii) the proof is correct, but domination for all tuples
  makes NP's `E` grow with the circuit, nearly vacuous; it must be assumed only for tuples with
  two points per location, then modest and new as far as known; (iv) needs independent spins.
* Not new: the degraded fault distance of magic-state cultivation with real `T` gates
  (Gidney–Shutty–Jones, arXiv:2409.17595). Already published by Chan–Strikis–Sun–Cai,
  arXiv:2609.17706 (Sept. 2026): fault distance 2 (3) for `d = 3` (5) against the `S` proxy's
  3 (5), by the same mechanism (`X` hook errors through the physical `T` gates become `H_±`
  errors), with a flagged-check fix; corroborated by Wan–Zapirain; real-`T` simulations
  (2512.23037, 2604.27058) measure the effect. Our `cultivation_coherent_circuit.md` §§5–7 is an
  independent re-derivation (exact `d = 3` pair, `d = 5` fault distance at most 4 from single
  check faults, consistent with their 3; the `p²` coefficient at `d = 3` is 10–30% of the
  logical error at `p = 10⁻³`), not a finding. Independently confirmed at `d = 3` by the referee
  session (`referee_gsj_hook.md`, own 13-qubit simulation of the repository circuit, exhaustive
  over pairs of single-qubit Pauli faults: 50 accepted wrong-logical pairs with `T`, none with
  `S`).
* Postselected computation under spatially local non-Markovian coherent noise has no threshold
  (`docs/research/postselection/coherent_postselection.md`, section (E); paper only; refereed,
  `referee_postselection_E.md`: no fatal error, two fixable points, the variant (L′) restricted to
  schedules that repeat a pair of qubits). In the
  Terhal–Burkard model (a bath per qubit, baths interacting only when their qubits do), for every
  fixed fault amplitude, a bath that records a minimal top-level logical fault and relays the
  record along the gates can bias the repeated postselected checks so that the accepted output is
  wrong with probability tending to 1 as the depth grows; acceptance is then exponentially small
  (unbounded postselection). This answers negatively the spatially local reading of the question of
  Aliferis–Gottesman–Preskill (quant-ph/0703264, §14) on "(sufficiently local) coherent noise",
  where error correction itself has a threshold (Terhal–Burkard). The construction needs
  unboundedly many checks inside one postselected unit, so it does not apply to the AGP
  architecture, where only ancilla preparations of bounded size are postselected; it concerns
  fully postselected computations and postselected memories of unbounded duration. Open: Markovian
  noise (the
  obstruction is a multiplicative control of acceptance, section (D)) and baths of bounded memory
  time. The global-bath version is in Lean (`CoherentNoThreshold.exists_accepted_fails`, 17i).

* Non-commuting Gaussian bath, local memory (`docs/research/baths/noncommuting_bath_proof.md`, 9 lemmas;
  refereed, `referee_noncommuting_bath.md`: no fatal error, two fixable points). At zero
  temperature the condition coincides with Ng–Preskill's (arXiv:0810.4953, eq. (27)) and with the
  Novais–Mucciolo–Baranger criterion `D + z < 2δ`; the novelty there is only a geometrically
  local, translation-invariant memory in place of concatenation. At positive temperature only the
  vacuum part must be summable and the thermal excess may decay as any power (scale form), where
  Ng–Preskill's sufficient condition does not apply. Lean, done (about 4150 lines in stages 3b
  and 4): `LocalDecoder.Sweep.Circuit.finite_bath_memory` (FT/LocalDecoder/SweepingMachine/Environment/FiniteBathMemory): the
  library's time-ordered circuit on qubits ⊗ `ℂ^d`, each noise period a controlled unitary of the
  bath driven by the qubit history, averaged over the field of `gaussian_memory`, for any bath
  `(ρ, Ω)` that reproduces the vacuum correlations of the couplings on the words of the circuit
  (satisfiable for every coupling, `exists_realizesVacuum`; `Im⟨f_l, f_m⟩` arbitrary), with the
  bound of the commuting case; constant 160 in place of the paper's 96. Also
  `noncommuting_bath_memory` for abstract Weyl systems with a linear quasi-free functional (no
  non-trivial instance built, positivity not used). Not covered: a Fock thermal bath as such
  (only through the realization hypothesis), noise in the idle data period, thermal excess
  outside the scale form. Audited (round 6): nonvacuous but only for astronomically weak noise
  (the constants give `A ≳ 2^423`, couplings `≲ e^{−A}`), so it shows that a threshold exists,
  nothing about its value; dephasing couplings only; every Lean instance of
  `noncommuting_bath_memory` has `f = 0`.

* The sweep rule on the cubic lattice with rough boundaries (arXiv:2004.07247, Supplementary
  Note 2) has no threshold for local stochastic noise once the period `τ ≥ C log(1/p)/p`
  (`docs/research/lake/local_decoders.md`, Statement 36; paper proof and simulation, refereeing in
  progress): an adversarial local stochastic noise of rate `p` builds a wall of columns from a
  rough boundary that the rule can raise but not lower, and after `L` cycles no noiseless sweeps
  return the error to a stabilizer, except with probability `2Lδ^L`. In particular no threshold for
  the period `c log L` that the paper recommends. The paper's evidence is numerical for independent
  noise (`≈ 1.7%`), which this does not contradict. Statement 37 (paper and simulation, refereeing
  and Lean under way) covers constant periods too, on the torus as well: with the eight directions
  in a fixed periodic order, each for `τ` rounds, a planar region with sides `≥ 4τ+1` returns to
  itself after one cycle, so local stochastic noise that adds one tile of side `O(τ)` waits at most
  about `L² p^(−100τ²)` rounds for a logical error. The torus version is now in Lean, stronger
  (item 10d). Statement 35 (the
  rhombic dodecahedral lattice with smooth boundaries) fails for another reason; its referee
  report (`referee_statement35.md`) found no fatal error, and the corrected text was re-read with
  no error found. Statement 37 was refereed (`referee_statement37.md`): no error, confirmed on the
  torus by an independent implementation. Statement 36's referee found the height model and the
  counting correct; the result holds for the reading of the rule in which a vertex with one marked
  edge does nothing, which is a choice of rule, not VBK's Definition 1 read literally.

* Quenched random error rates for the toric code with noisy syndromes (`docs/research/lake/local_decoders.md`,
  Statements 30–31). Proposition 3 (complete paper proof): if each check is broken for
  all time with probability `q > 0` (outcome a uniform bit), every decoder, even one that knows the
  broken checks, fails with probability near `1/2` after `C log L` rounds, so no threshold holds
  for arbitrary fixed rates without changing the checks (consistent with Strikis–Benjamin–Brown,
  arXiv:2111.06432). In Lean for a given chain (`BrokenChecks.successProb_le`,
  `BrokenChecks.toric_memory_time`, FT/LocalDecoder/Automata/BrokenChecks): if the broken checks contain `n` pieces whose
  boundaries close a nontrivial cycle, every decoder succeeds with probability at most
  `1/2 + (n/2)(1 − r^{2K})^T`, `r = p/(1−p)`, so the memory time is `O(log L)` for one broken vertex
  per `K` sites of a row; the random placement (a percolation step) is not in Lean. Statement 31 (an OUTLINE, not a checked proof): with rare bad data qubits
  fixed for all time and all checks of small rate, a decoder that knows the bad edges keeps the
  memory with failure `C T L² exp(-L/(log L)^C)`, by a multiscale scheme with scales
  `λ_{j+1} = λ_j^{3/2}`. The outline has a known gap and the claim is open: the parity estimate
  fails for clusters of more than about `λ_j` parts, which have a small but `L`-independent density;
  the argument works only for `p, r ≤ (log L)^{-C}`, which is not a threshold. Related: Klein (Ann. Probab. 1994, multiscale extinction in a random
  environment, not read), Sriram et al. (arXiv:2409.03325, time-like rare regions).

* Lake's Conjecture 1 (arXiv:2506.03266, eq. (104), in every version v1–v4; earlier notes here
  called it Conjecture 2: his message-passing decoder takes time `O(log L)` below threshold):
  numerical evidence that it fails even for independent noise. A Gerrymandered pattern of extent
  `r = 6^l` with `5^l` errors, placed in independent background noise, takes at least `0.4 r` steps
  in every trial up to `r = 46656`; if this holds at all scales, the expected decoding time is at
  least `c (log L)^(log_5 6)`. The robustness step follows Lake's own argument in arXiv:2510.08056
  at his level of rigor (`docs/research/lake/lake_conjecture2.md`). In Lean, only the deterministic part
  with infinite message speed and no background: `LakeInf.anyons_ne_empty_of_four_mul_lt`, Lake's
  pattern `S^l(X)` of weight `(n-1)^l` is not decoded before time `n^l / 4` (`n ≥ 5`).
  `LakeInf.slow_with_background`: the same for Lake's coarsened pattern beside any background
  whose anyons keep a partner within `s` and that clears by itself in time `T`, with empty zones
  between them; `LakeInf.iterate_eq_empty_of_islands'`: a background that splits into isolated
  islands of levels at most `K` (Gács-type) clears in `2·4^K` steps;
  `LakeInf.Gacs.prob_not_cleared_le`: independent noise of rate `p` on a window `W` alone fails to
  clear within `2·Q^K` steps with probability at most `|W| (13 Q p)^(2^(K+1))` (`Q ≥ 16`), so with
  probability `1 - 1/|W|` it clears in time `O((log |W|)^4)` for `p ≤ 1/416`;
  `LakeInf.background_decoded`: the same in the form the coupling needs (independent rates at most
  `p` on any located set, forced-empty locations allowed; every anyon keeps a partner until the
  background is decoded); `LakeInf.prob_not_decoded`: with the coarsened pattern placed in windows
  with empty zones, the probability that the decoder is not finished at time `t` with
  `4t + 2n^K + 8 ≤ n^l` is at least a second-order Bonferroni sum over the windows, given the
  background bound; `LakeInf.prob_slow`: the two joined, unconditionally: on `N` edges with
  independent noise of small rate, with the parameters in the stated ranges, the decoder still has
  anyons at time `t` with probability at least `1/4` whenever `4t + 2n^K + 8 ≤ n^l`.
  `LakeInf.exists_log_rpow_le_mean_time`: with explicit sizes of the pattern and its zones, for
  independent noise of rate `0 < p ≤ 1/416` on an open chain of `N` edges and all large `N`, every
  stopping time at which the rule has cleared every fault pattern has mean at least
  `(log N)^(21/20)`, the form of `LocalDecoder.Torus.exists_log_le_mean_time`; so Lake's rule at
  infinite speed is not `O(log N)`; `LakeInf.exists_decoding_time`: on the line every pattern is
  decoded (the leftmost anyon always moves right), so this bound is not vacuous. Not proved: an exponent above `21/20` (the heuristic one is
  `log 6 / log 5 ≈ 1.11`), larger `p`. `LakeRing.exists_log_rpow_le_mean_time_cap`: the same on the ring
  `ℤ_N`, Lake's geometry in one dimension, with the rule defined natively by cyclic distances
  (`LakeRing.step_eq_lift` relates it to the line), for the decoding time capped at `N`:
  `E[min(T_dec, N)] ≥ (log N)^(21/20)`. The cap matters: on rings of even length some fault
  patterns are never decoded (two anyons at distance `N/2` are frozen by the no-move-on-tie rule;
  found by exhaustive search, not in Lean), so the mean decoding time is infinite there and the
  uncapped `LakeRing.exists_log_rpow_le_mean_time` is vacuous for even `N`. This is an artefact of
  the tie rule, not a refutation worth claiming. So at infinite speed the only gap to Conjecture 1
  is the finite speed. Numerically (`docs/research/lake/lake_finite_v_turn.md`, "Route (a)"), a two-copy
  family `O_{j+1} = O_j 0^{G_j} O_j` with alternating gap ratios `(0.26, 0.08)` has growth exponent
  `1.116` at infinite speed, its turning gaps sit inside the window that the finite-`v` time
  induction needs (margin `0.42` at every level `5..11`), and at `v ∈ {3,…,20}` and levels `7..10`
  its decoding time equals the infinite-speed time exactly. Paper proof
  (`docs/research/lake/lake_window_proof.md`, reviewed twice by a second session): the speed-`∞` growth
  and the finite-`v` phase induction for this family look sound for `v ≥ v₀ ≈ 95` (an earlier
  `v₀ = 43` was withdrawn). The remaining gate is erosion from the fields reached from trivial
  messages: the natural lemma "no double leak" is false (exhaustive counterexamples,
  `docs/research/lake/lake_nl.md`), and the gate reduces to one statement on ping-pong chains between
  the two frontier anyons of an island. On paper (`lake_nl.md` §5) the erosion lateness is at most
  `W/(v−1) + c₁ S_max/(v−1)` with `S_max = O(W + c₁W/v)`, where `c₁` is how far a stale outer
  reading travelled before the restart; the multi-scale argument tolerates lateness `O(W^a)` with
  `a < 2`, and a term `λτ` is absorbed when the hierarchy ratio exceeds `1 + λ`. On paper
  (`lake_window_proof.md` §15–21, refereed once): chain links shrink geometrically (Lemma LS), the
  interleaving lag is non-increasing, and time spent on one pre-restart world-line is `O(τ)`, and
  a chain switches world-lines at most `(τ+1)(v+2) + 1` times (each switch passes a death point).
  Conditional result on paper (`lake_window_proof.md` §25): if the sustained lag, or the number of
  switches per chain, is bounded by a constant, then at fixed `v ≥ v₀ ≈ 92–95` and noise
  `p ≤ p₀(v)` the expected decoding time of the window family is at least `(log N)^{21/20}`, so
  the conjecture fails. Both assumptions are open on paper; numerically the lag is 1 and the
  switches at most 2. Simpler routes were refuted on the way: "no late
  X-event has a late partner" and "chain length bounded" are false. Nothing is
  proved in Lean for this route. At finite speed `v` (Lake's Definition 3.1 exactly,
  namespace `LakeFin`): `LakeFin.zone_iterate`, an island of width `W` with margins at least
  `W + T + 1` evolves as if alone for `T + 1` steps, provided every anyon of the isolated run
  receives some message; stale messages from outside are covered; `LakeFin.island_clear`: an
  isolated island of width `W` inside any configuration clears within `⌈W/v⌉ + ⌊W/2⌋ + 1` steps,
  unconditionally; `LakeFin.background_decodedV`: the finite-speed analogue of
  `LakeInf.background_decoded`, conditional on erosion from arbitrary messages, a hypothesis that
  is false as stated (`LakeFin.not_erosionV`: for every `v ≥ 2` an island of width `v + 1` with
  stale messages survives as many steps as the messages are large), so that theorem is vacuous;
  Lake's Corollary 4.6 is not contradicted, since it caps messages at `⌈log₂ L⌉` and uses modified
  feedback rules (`docs/research/lake/lake_erosion_stale.md`); numerically, with the cap the lock lives
  about `m_max/(v + 1)` steps, so the stated clearing time `c_v W` needs an additive `O(m_max/v)`
  for small islands (not proved); `LakeFin.pattern_slow_of_perturb`: Lake's pattern at any
  speed still has anyons for `d` more steps once its anyons are within `w` of the two ends of the
  infinite-speed run, with `2(w + d) + 2 ≤ n^l − A_l − C_l`; that the finite-speed run comes that
  close (numerically `w ≈ 0.06·6^l` at `v = 3`) is not proved, and exact decoupling of pattern and
  background fails at every finite speed, so no restriction `v ≥ 11` is claimed. `LakeFin.erosion`: Lake's (40) in
  one dimension, for every `v ≥ 2`: an error set in `[c, d)` run alone from trivial messages has,
  from `t₀ ≥ (d − c)/v` on, all anyons in `[c + (t − t₀), d − (t − t₀)]`, and
  `LakeFin.erosion_decoded` clears it within `t₀ + ⌈(d − c)/2⌉` steps (an outward wobble before
  `t₀` does occur, e.g. `v = 3`, anyons `0, 1, 5, 10`; the missing step, that an edge anyon always
  hears from inside, holds because a zero message between two anyons traces back along a ray of
  slope `v` to time 0; Lake's printed step "`B ⊂ PLF`" omits it, an exposition gap recorded in
  `docs/paper-gaps/lake25_erosion_step.tex`). `LakeFin.decouple`: two error sets whose
  isolated runs stay apart and keep off each other's rays within each anyon's own message range
  evolve together as the union of their isolated runs.
  **Scope.** All of this is for Lake's rule with infinite message speed (every anyon moves toward
  the strictly nearest anyon), which is his automaton with speed `v ≥ L`, not local. Conjecture 1
  is about the decoder at a fixed finite speed (`v = 3` in his numerics, `v > 2` in Theorem 5.1). No formal statement relates the
  two; the result shows that the mechanism, nearest-anyon attraction, is incompatible with
  `O(log L)`, and the finite-speed automaton still needs its own recursion with message delays,
  decoupling and background clearing.
* Two-state probabilistic cellular automata on `ℤ` whose new state depends on a site and its right
  neighbour (Toom et al. 1990 conjecture ergodicity when `p01 = p10`, all rates in `(0,1)`; open
  for about 10% of parameters per Casse, arXiv:2212.02176, quoted, original not read).
  `SimpleAutomaton.forgets_of_additive`: exponential forgetting when `p01 = p10` and `p00 ≤ p11`,
  half of the conjectured cube, by the Leontovitch–Vaserstein criterion with a suitable basis
  (possibly known); `SimpleAutomaton.forgets_of_monotone`: Gray's monotone case. Open here: the
  half `p11 < p00`, in particular near `p11 = 0`, `p01 = 1`.
* The extremal self-dual additive `(24, 2^24, 10)` code over GF(4), i.e. `[[24,0,10]]`, open since
  Calderbank–Rains–Shor–Sloane 1996. Exhaustive computer searches in C: no
  self-dual additive `(24, 2^24, d ≥ 9)` code has an automorphism of prime order `p ≥ 5`
  (orders 5, 7, 11, 23 by exhaustive search over the invariant maximal isotropic subspaces, e.g.
  195,118,127 for order 7; the other cycle types by two Delsarte LP bounds, checked in exact
  rationals; odd-order automorphisms reduce to pure permutations for `p ≥ 5`). Probably already in Huffman, Adv. Math. Commun. 1 (2007), which could not be read here.
  `SelfDual24.exists_weight_le_eight_of_monomial` (Lean, kernel-checked witness table of 2048
  rows): order 23, for every automorphism (permutation with local GL(2,F2) maps). Open: orders 3
  and 2 (order 3 leaves 16 cycle types, too large here), and Lean certificates for 5, 7, 11.
* Magic states: the conjecture on entanglement-breaking Pauli channels of Kitzinger–Eisert–Kunjwal
  (arXiv:2611.34872). That there is no bound magic from PPT Pauli channels on two qubits
  (`B_2 = STAB_2`) was checked by the authors by computer; an independent check with exact
  arithmetic in the final step is in `docs/research/noisy-gates/bound_magic_b2_check.py` (the list of vertices
  comes from floating-point enumeration; not in Lean). The distillation threshold in the T
  direction beyond `0.1727`: Kalra–Prakash (arXiv:2501.10163) searched every code below `n = 20`
  and gave enumerators for `23 ≤ n ≤ 35` that would beat it; no cyclic Hermitian self-orthogonal
  code of length 23, 25, 29 or 31 and no shortened double-circulant code found here does, and
  none of their enumerators is excluded by the integrality, MacWilliams and Gleason tests
  (`docs/research/noisy-gates/bound_magic.md`). T-count lower bounds with internal Hadamard gates (arXiv:2610.01024,
  Open Problem 1).
  Numerically only: two-qubit Pauli channels whose single-qubit stabilizer reductions are
  entanglement-breaking appear to map every state into the stabilizer polytope, which would
  explain why the channel method of arXiv:2611.34872 gives no bound magic in two qubits.
* The general case of the weight-4 conjecture is closed here with negative findings: the growth
  method cannot handle edges with one link partner (products `G × {0,1}` have exponential sphere
  growth, yet `d_X = 2`), and a natural local lemma fails in a search (`docs/research/limits/outlook_nogo.md`).
* The exact exponent of the renormalization group
  decoder; the bivariate bicycle cover conjecture for checks of weight 6 (no violation among the 2- and 3-covers of the four smallest codes of Bravyi et al., by information-set decoding; see `docs/research/limits/conjectures.md`).

---

## Consolidated formalization milestones and enhancements (merged onto `main`)

The items above cover the dedicated open-problem push. The major formalization results and
strengthenings merged from the textbook, constant-overhead, code-zoo, and adaptive surface-code
branches (now all built on `main` across 6,364 modules; see also `docs/strengthenings.md` and
`docs/new-results/README.md`) are summarized below:

* **Circuit-level surface-code thresholds beyond `1/760` (`FTQCLean/FT/Surface/FowlerCircuit/`).**
  Boundary-aware time-edge rates raise the proved threshold directly from Fowler's printed
  eight-step circuit (`1206.0800v2`, Fig. 2) from `1/980` to `1/960 > 1.04 × 10⁻³`
  (`FowlerCircuit.eightStep_tvDist_memoryLaw_le_of_side`, and directly with a fixed `p`-independent
  integer-weighted Edmonds' blossom decoder in
  `FowlerCircuit.eightStep_weightedBlossom_tvDist_memoryLaw_le`) and the six-step circuit from
  `1/760` to `1/740 > 1.35 × 10⁻³` (`FowlerCircuit.sixStep_tvDist_memoryLaw_le_of_side`,
  `FowlerCircuit.sixStep_weightedBlossom_tvDist_memoryLaw_le`). For the repeated-measurement circuit
  without ancilla reset (`1009.3686`, Fig. 1), concrete Edmonds' blossom decoders
  (`MatchingGraph.isMinCost_blossomDecoder`, `MatchingGraph.isMinCost_linkCost_weightedBlossomDecoder`,
  zero decoder-existence assumptions) achieve `1.5 × 10⁻³` unweighted
  (`FowlerCircuit.tvDist_repeatedLaw_blossom_le`), `1.66 × 10⁻³` weighted
  (`FowlerCircuit.tvDist_repeatedLaw_weightedBlossom_le`, matching
  `FowlerCircuit.tvDist_repeatedLaw_weighted_le`), the entire threshold region `OpRates.InRegion`
  containing `1.5 × 10⁻³` (`FowlerCircuit.OpRates.inRegion_standard`), `1.7 × 10⁻³`
  (`FowlerCircuit.OpRates.inRegion_balanced`), and `2.16 × 10⁻³`
  (`FowlerCircuit.OpRates.inRegion_ionTrap`)
  (`FowlerCircuit.OpRates.InRegion.tvDist_repeatedLaw_blossom_le`), and `1.1 × 10⁻³` under
  arbitrary divisions between wrong projections and wrong reports
  (`FowlerCircuit.tvDist_repeatedLaw_misreportBlossom_le`).
* **Adaptive single-pass surface-code threshold and logarithmic decision-window separations
  (`FTQCLean/FT/Surface/Register/Thresholds/Trellis.lean`, `SurfaceTrellis*.lean`, `SurfaceLoad*.lean`,
  `SurfaceRoll*.lean`).** `LatticeSurgery.Seam.Parallel.Register.Factory.Prepared.Streaming.compiled_threshold`
  and `LatticeSurgery.Seam.Parallel.Register.Factory.Prepared.Streaming.iid_threshold` prove a
  uniform single-pass adaptive Clifford+T threshold with readout, reset, live T factories, and a
  shared physical calendar (alongside the unconditional `{H, T, T†, CNOT}` lattice-surgery
  threshold `SurfaceComputation.Src.surface_threshold_words_had`). Matching logarithmic window
  orders and sharp fixed-deadline / private-input converses are proved for `ZZ` merges
  (`LatticeSurgery.Seam.Parallel.Merged.Deadline.Mixed.Circuit.separation`,
  `LatticeSurgery.Seam.Parallel.Merged.Deadline.Mixed.Source.sharp`) and rolling preparations
  (`LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified.logarithmic`,
  `LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution.logarithmic_at_distance`,
  `LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Message.sharp`). Classical memory
  between transitions is exponential in patch area, and the rolling-preparation converse uses
  location-dependent Pauli marks rather than homogeneous depolarizing noise.
* **Constant-overhead fault tolerance on a physical clock register (`FTQCLean/FT/ConstantOverhead/HGP/`,
  `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/ThresholdUniversal.lean`).** `SingleShotCSSFamily.constant_overhead_main` proves
  constant-overhead fault tolerance for quantum expander codes;
  `SingleShotCSSFamily.staggered_overhead_tower_noise` bounds width by `η / R · W` with Steane
  ancilla-tower noise under one joint local stochastic law;
  `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved` expresses the composite law as
  the Born rule of time-ordered products on the physical clock register; and
  `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit` gives an unconditional Clifford+T
  threshold on Gallager hypergraph-product codes (scope restrictions in
  `docs/paper-gaps/gottesman_unencoding.tex` and `docs/paper-gaps/gottesman_threshold_universal.tex`).
  At the paper's exact expansion parameters (`δ < 1/16`, `0 < β < 1 - 16 δ`),
  `HGPSSF.FGL.theorem13_exact_of_expansion` and `HGPSSF.FGL.theorem13_exact_of_expansion_cond`
  (`FTQCLean/FT/ConstantOverhead/SingleShot/FGLTheorem13Exact.lean`) prove FGL18 Theorem 13 in joint and conditional
  form with the exact syndrome-error exponent `p_synd^{1/c₀}` (using qubit-graph cluster covers,
  alongside `FT/ConstantOverhead/SingleShot/FGLTheorem13.lean`), and `HGPSSF.FGL.proposition14_of_expansion`
  (`FTQCLean/FT/ConstantOverhead/SingleShot/ParallelHGP.lean`) proves the full sum bound of Proposition 14. For
  parallel single-shot decoding (FGL18 §4), `HGPSSF.exists_isParColoring_hgp` proves Lemma 28's
  explicit chromatic bound `χ = (c * r)² + 1`, `HGPSSF.FGL.exists_fglMass_of_expansion` and
  `SingleShot.mass_of_key` discharge the mass hypothesis unconditionally (repairing Lemma 32's
  multi-flip-per-generator slip), `HGPSSF.FGL.exists_parallel_fgl_of_expansion`
  (`FTQCLean/FT/ConstantOverhead/SingleShot/ParallelFGL.lean`) proves unconditional `O(log |σ₀|)`-sweep parallel
  single-shot decoding, `HGPSSF.FGL.exists_parallel_percolation_of_expansion`
  (`FTQCLean/FT/ConstantOverhead/SingleShot/ParallelFGLPercolation.lean`, alongside
  `HGPSSF.exists_gallager_parallel_random` in `FT/ConstantOverhead/SingleShot/ParallelPercolation.lean`) proves
  whole-residual percolation, and `HGPSSF.FGL.exists_parallel_residual_synd_of_expansion_cond`
  (alongside `HGPSSF.FGL.exists_parallel_residual_of_expansion_cond` in
  `FTQCLean/FT/ConstantOverhead/SingleShot/ParallelFGLResidual.lean`) proves arbitrary-subset joint and conditional
  local-stochastic residual bounds with rate controlled solely by the syndrome-error rate `p_D` at
  fixed sub-threshold qubit error rate (`docs/paper-gaps/fgl18_parallel_rounds.tex` resolved).
  For FGL17 α-percolation, `SimpleGraph.card_connectedFinset_mem_mul_le_choose` and
  `SimpleGraph.card_connectedFinset_le_fglK_div` (`ForMathlib/Combinatorics/Walks/ConnectedSetCount.lean`)
  prove FGL17 Lemma 27 and Corollary 28 (`K(d) = (d - 1)(1 + 1/(d - 2))^{d - 2}`), and
  `SimpleGraph.prob_maxConnAlpha_ge_le_fglThreshold`, `SimpleGraph.prob_maxConnAlpha_ge_le_iid`,
  and `SimpleGraph.existsUnique_fglIIDThreshold` (`FT/Counting/Percolation/AlphaPercolation.lean`) prove both
  exact local-stochastic (`p_ls`) and exact independent-noise (`p_iid > p_ls`, `2^{-D₂(α ‖ p)}`)
  clauses of FGL17 Theorem 12 (`docs/paper-gaps/fgl17_alpha_percolation.tex` resolved). For
  Gottesman Theorem 3 part 2, `Decoder.IsClusterHalving.isLocalStochastic_residual_cond`,
  `Decoder.IsMinWeight.isLocalStochastic_residual_cond`, `CSSCode.isLocalStochastic_xResidual_cond`,
  and `CSSCode.isLocalStochastic_zResidual_cond` (`FT/Counting/Peierls/PeierlsResidual.lean`) prove literal
  conditional `IsLocalStochastic` residual error bounds with the explicit `(1 - ε)⁻¹` factor.
* **Vizing's edge-colouring theorem, arbitrary-stabilizer interleaved concatenation, general-`t`
  threshold recursions, Bravyi–Haah end-to-end distillation, and Bell-pair distillation yield.**
  `SimpleGraph.exists_edgeColoring_vizing` (`ForMathlib/Combinatorics/Latin/Vizing.lean`, pure Mathlib)
  proves Vizing's `(K + 1)`-edge-colouring theorem (`docs/paper-gaps/yk22_edge_coloring.tex`
  resolved). `StabCode.interleave`, `StabCode.iterate`, and `ConcatRate.hamming_log_tprod_pos`
  (`Stabilizer/Concatenation/StabInterleavedConcatenation.lean`, `Stabilizer/Concatenation/Rate.lean`) prove
  interleaved concatenation `[[∏ n_l, ∏ k_l, ≥ ∏ d_l]]` for arbitrary stabilizer codes and positive
  limiting rate for logarithmic Hamming schedules `r_l = max 3 ⌈β log₂ l⌉`
  (`docs/paper-gaps/yk22_general_rate.tex` resolved). `exists_threshold_of_summable_log_pow` and
  `statDist_out_ideal_le_of_le_two_rpow_mul_pow` (`FT/Threshold/Reduction/LevelDependent.lean`) generalize
  the level-dependent threshold recursion and Nguyen–Pattison `concat-threshold` to arbitrary order
  `r = t + 1 ≥ 2`. For magic-state and entanglement distillation,
  `DistillationCost.pow_card_le_errRate_of_internalRandomness` (`Codes/Quantum/Distillation/CostBound.lean`)
  proves the Bravyi–Haah §6 input-cost lower bound for arbitrary randomized protocols
  (`docs/paper-gaps/bh12_cost_lower_bound.tex` resolved),
  `TriorthogonalMatrix.bravyiHaah_subroutine_magicStateX_of_twirlT`
  (`Codes/Quantum/Distillation/BravyiHaahSubroutine.lean`) composes the Fig. Tgate teleportation end-to-end with
  the Bravyi–Haah §4 subroutine on twirled noisy magic states
  (`docs/paper-gaps/bh12_subroutine_noise.tex` resolved), and
  `BellDistillation.concat_levelError_le`, `BellDistillation.concat_blockErr_le`,
  `BellDistillation.concat_overhead_le_three`, `BellDistillation.concat_yield_ge_one_third`, and
  `BellDistillation.concat_retry_stochDom` (`FT/Magic/Distillation/BellDistillationProtocol.lean`, building on
  `FT/Magic/Distillation/ConcatenatedBellDistillation.lean`) model the quantum `[[2m, 2m - 2, 2]]` iceberg Bell-pair
  protocol with explicit bilateral CNOT unencoding (`BellDistillation.unencodeMat_kronecker_bellDiag`,
  `BellDistillation.unencode_edPostSelState`, `BellDistillation.ed_round_bounds_of_prod`), formalize
  Appendix A subset and `ℕ`-valued stochastic dominance (`BellDistillation.prodBern_stochDom_of_le`,
  `BellDistillation.StochDomNat.{tsum_mul_le, expectation_le, conv, iterConv_dom, compound}`,
  `BellDistillation.attemptProb_stochDomNat`), and prove Theorem `thm:constant-overhead`
  unconditionally (doubly exponential decay, expected overhead `≤ 3` / yield `≥ 1/3`, and memory
  growth, resolving `docs/paper-gaps/pattison24_bell_distillation_scope.tex`).
* **Bosonic codes: qudit binomial codes and GKP lattice constructions (`FTQCLean/Codes/Bosonic/BinomialQudit.lean`,
  `GKPScaledCSS.lean`, `GKPTensorExact.lean`).** Formalizes Michael et al.'s qudit binomial codes,
  Appendix C extended binomial identities (`Fock.extBinom_generating`,
  `Fock.sum_extBinom_root_pow_eq_zero`, `Fock.BinomialQudit.corrects_lossDeph`, `mean_photon`,
  `second_powMoment`), dual basis (`Fock.Binomial.dualWord_apply`), unitary logical `X`
  (`Fock.Binomial.logicalX_unitary`), and Fig. 1 heralding (`Fock.Binomial.heralds_loss_of_two_mul_lt`);
  for GKP codes, proves dual Gram inversion (`GKP.Lattice.dual_gram_eq_neg_inv`), scaled codes
  (`GKP.Code.isLogical_scaled_of_minNorm`), arbitrary-level hexagonal codes (`GKP.hexCodeQudit`),
  CSS lattices (`GKP.cssCode_numLevels`, `GKP.cssCode_dualGen`), cubic phase congruence
  (`GKP.cubic_phase_mod_eight`), distance-3 concatenation (`GKP.distGE_gkp_three`), exact
  concatenation distances (`CSSCode.exists_gkp_logical_of_weight`,
  `StabCode.exists_hexConcat_logical_of_weight`), nearest-dual / minimum-energy decoding
  equivalence and existence (`GKP.isNearestDual_iff_isMinEnergyShift`, `GKP.exists_isNearestDual`),
  glued-lattice determinants (`GKP.Lattice.abs_det_glued`), tensor-product GKP codes
  (`GKP.tensorCode_dualGen`, `GKP.tensorCode_numLevels`), and an unconditional proof of
  Conrad–Eisert–Arzani Theorem 6's upper bound `Δ_⊗ ≤ Δ₁ Δ₂` (`GKP.le_mul_of_distGE_tensorCode`),
  closing the pairing gap in the printed proof via prime-denominator divisibility.
* **Biased-noise, Fibonacci, Hamiltonian, and concatenated tower thresholds.**
  `BiasedRep.thresholdOn_ge` proves `2.53 × 10⁻³` at bias `10⁴` for CSS circuits under adversarial
  local stochastic noise (beating the published `2.50 × 10⁻³`), built on
  `FibonacciScheme.threshold_ge` (`6.7 × 10⁻⁴`);
  `HilbertMB.Kit.ACircuit.StabKit.threshold_hamiltonian_instrument` proves Gottesman's Theorem 15.5
  for adaptive circuits of instruments under regular Hamiltonian noise with arbitrary bath dynamics
  and any stabilizer code; `Distill134.Stab.Branch.isFTPrep` proves Protocol 13.4 for every
  stabilizer code with one logical qubit; and `FTQCLean.Tower.D5.toleratesRate_selLevel` (`[[17, 1, 5]]`)
  and `FTQCLean.Tower.Hamming.Q15.regLevelCompile_toleratesRate` (`[[15, 7, 3]]`) verify explicit
  multi-level concatenated towers.
* **Algorithmic fault tolerance, DKLP circuit audit, complexity, braiding, and the Error Correction Zoo.**
  `TimedCircuit.tvDist_withExtraction_depolarizing_le` proves transversal CSS AFT with one
  syndrome-extraction round per logical step, `AFT.SurfaceMidProgram.tvDist_born_le_adaptive`
  proves adaptive surface-code mid-circuit Born laws, and
  `AFT.SectorCircuit.backProp_zero_of_reliable`, `dist_le_card_of_subChecks_eq_zero`,
  `card_subEnds_le_two`, `card_filter_mem_subEnds_le_seven`,
  `mergedDegree_subEnds_le_five_mul_add_seven`, `AFT.surfaceSector_reliableProductSubgraph`, and
  `AFT.FoldCode.surface_reliableProductSubgraph` (`FT/Decoding/ReliableProductSubgraph.lean`) prove
  Cain et al.'s Lemmas *reliable initialization*, *completeness of the subgraph*, *matchable
  decoding subgraph* (edge degree `≤ 2`), check degree `≤ 7`, and *Reduced number of syndrome
  rounds* (`≤ 5r + 7`) directly from surface-code transversal CNOT, fold-`H`, and fold-`S`
  circuits (`docs/paper-gaps/cain25_reduced_rounds.tex` resolved). `DKLPRates.propagate_printedPair` exposes the
  broken NWSE CNOT schedule in DKLP §7, while `HookPairs.isLocalStochastic_fiberWeight_of_attribution`
  removes "`+ h.o.`" from local-stochastic attribution and
  `Toric.Extraction.DetectorGraph.sectorFailureMass_le_hardware_linear` proves an explicit
  typed-degree threshold on the corrected ENSW toric extraction circuit. Further milestones include
  Cook–Levin and NP-completeness of classical and Pauli syndrome decoding
  (`SyndromeDecoding.isNPComplete_lightError`, `SyndromeDecoding.isNPComplete_lightPauli`),
  universal quantum computation by braiding Fibonacci anyons (`Fibonacci.exists_braid_circuit`),
  catastrophicity of recursive quantum convolutional encoders
  (`Convolutional.Frame.not_recursive_and_not_catastrophic`), the `q`-ary Griesmer bound
  (`LinearCode.griesmer_bound`), and the Error Correction Zoo catalog (`docs/eczoo/eczoo.md`, 176 links to
  141 Zoo entries).
* **Lattice surgery chains, multi-corner patches, phantom interblock permutations, tricycle
  distributivity, sparse IQP bounded-depth divergence, KMM Appendix B refutation, even-overlap
  extraction, and linear light-cone noise propagation.**
  `LatticeSurgery.seamProjX_mulVec_smoothMerge_codeSpace` (`FT/Surface/LatticeSurgery/SmoothMergeSplit.lean`)
  and `LatticeSurgery.surfaceRoughChainState_eq` / `LatticeSurgery.surfaceRoughChainMergeSplit`
  (`FT/Surface/LatticeSurgery/Chain.lean`) complete the physical smooth-split frame theorem and physical
  `(r + 1)`-patch GHZ chains in both bases (`docs/paper-gaps/hfdv12_merge_logical_level.tex`
  resolved). `MultiCornerPatch.isLogicalBasis_combCode`, `MultiCornerPatch.combLogicalFrame`,
  `MultiCornerPatch.logicalHom_xStr`, `MultiCornerPatch.logicalHom_zStr`,
  `MultiCornerPatch.xDistGE_combCode`, and `MultiCornerPatch.zDistance_combCode_eq_one`
  (`FT/Surface/LatticeSurgery/MultiCornerPatchCode.lean`) construct the explicit logical frame and exact distances of the
  `2N + 2`-corner comb patch (identifying the 1-qubit neck `d_Z = d = 1`), and
  `MultiCornerPatch.wideCode`, `MultiCornerPatch.numLogical_wideCode`,
  `MultiCornerPatch.wideLogicalFrame`, `MultiCornerPatch.logicalHom_wideXStr`,
  `MultiCornerPatch.logicalHom_wideZStr`, `MultiCornerPatch.xDistance_wideCode`,
  `MultiCornerPatch.zDistance_wideCode`, and `MultiCornerPatch.distance_wideCode`
  (`FT/Surface/LatticeSurgery/MultiCornerPatchWide.lean`) realize the full-distance rectangular `2(R + 1) + 2`-corner
  planar surface-code patch encoding `R + 1` logical qubits with exact distance `m + 2` in both
  sectors (`docs/paper-gaps/litinski19_multicorner_patch.tex` resolved).
  `CSSCode.MultiBlock.achievable_of_isLogicalPerm` and `CSSCode.MultiBlock.achievable_of_isUnit`
  (`Codes/Phantom/InterblockPerm.lean`) realize every logical permutation in depth `8k` (independent
  of block count, sharpening Remark `remark:phantom_css_interblock_cnot_circuits`'s `8k + 8` by `8`)
  and arbitrary invertible `2^a`-block CNOT circuits without residual permutation in depth
  `4(2^a - 1) + 8k`. `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_of_odd` and
  `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_charTwo` (`Stabilizer/GroupAlgebra/Tricycle/Semisimple.lean`) prove
  tricycle distributivity over semisimple group algebras `𝔽₂[N]` and `𝔽_{2^k}[N]` for all odd-order
  finite abelian `N` via Maschke averaging. `IQP.Sparse.five_eighths_pow_mul_two_pow_le`
  (`FT/Limits/IQP/SparseDivergence.lean`) proves bounded-depth `Ω(2^n)` sparse IQP divergence via Jensen's
  inequality. `CliffordTExact.KMM.normSde_sub_one_le_minHCount`,
  `CliffordTExact.KMM.minHCount_eq_normSde_sub_one`,
  `CliffordTExact.KMM.minHCount_eq_of_unitary`,
  `CliffordTExact.KMM.minHCount_uMat`, `CliffordTExact.KMM.minTCount_uMat`,
  `CliffordTExact.KMM.kmm_appendixB_part2_false`,
  `CliffordTExact.KMM.minHCount_le_minTCount_add_one`,
  `CliffordTExact.KMM.minTCount_eq_corrected`, and
  `CliffordTExact.KMM.kmm_appendixB_part2_corrected` (`FT/Synthesis/Exact/KMMCounterexample.lean`)
  prove KMM Appendix B Part 1 (`h(U) = sde(|U_{ij}|²) - 1` for all `sde ≥ 2`, `h(U) = 0` for
  `sde = 0`, `sde ≠ 1`), refute the printed Part 2 across all admissible `(l, j)` via
  `U = H T H T H` (`h(U) = 3`, `t(U) = 2`), and prove the corrected Part 2 formula
  `t(U) = h(U) + 1 - (l mod 2) - (j mod 2) = sde(|U_{ij}|²) - (l mod 2) - (j mod 2)` for all
  `h(U) ≥ 1` (`sde ≥ 2`) with zero computer search (`docs/paper-gaps/kmm13_tcount_formula.tex`
  resolved). `DephasingStorage.stateEntropy_le_of_unital`,
  `DephasingStorage.storage_bound_unital`, `DephasingStorage.coherence_budget_unital`,
  `DephasingStorage.storage_fidelity_bound_unital`, `DephasingStorage.spacetime_volume_bound`,
  and `DephasingStorage.hilbertSchmidt_gap_example` (`FT/Noise/DephasingStorage/Unital.lean`),
  `DephasingStorage.storage_achievability_exact`,
  `DephasingStorage.storage_achievability_asymptotic`,
  `DephasingStorage.reset_exponential_storage`, and
  `DephasingStorage.reset_exponential_storage_exp`
  (`FT/Noise/DephasingStorage/Achievability.lean`),
  `DephasingStorageQudit.qudit_indefinite_storage_of_nonabelian`,
  `DephasingStorageQudit.qudit_storage_bound_dephasing_cp`,
  `DephasingStorageQudit.qudit_deficit_decay_depolarizing_cp`, and
  `DephasingStorageQudit.qudit_storage_time_lt_log_succ_div_cp`
  (`FT/Noise/DephasingStorage/Qudit.lean`), and
  `UnitalQubitClassification.kingRuskai_normalForm` and
  `UnitalQubitClassification.unitalQubitChannel_classification`
  (`FT/Noise/DephasingStorage/UnitalQubitClassification.lean`, building on
  `PauliThreeWeightDecay.berta_eur_xz`, `PauliThreeWeightDecay.deficit_pauliEvolve_le`,
  `PauliThreeWeightDecay.storage_time_lt_log_div_of_blochContractive`,
  `PauliThreeWeightDecay.storage_forever_one_weight_pauli`,
  `PauliThreeWeightDecay.storage_bound_two_weight_pauli`, and
  `PauliThreeWeightDecay.pauliChannel_classification` in
  `FT/Noise/DephasingStorage/PauliThreeWeightDecay.lean`) complete the Lean formalization of
  `docs/new-results/bgh-dephasing.tex` (up to the Gao–Zhao constant `4p(1-p)` vs `2p`):
  unital `O(n / p)` storage, coherence budget, space-time volume `m (1 + 2 p T) ≤ 5 n`,
  Hilbert–Schmidt gap, matching `Ω(n / (p log(n/ε)))` achievability, `exp(Ω(n))` storage with
  reset, King–Ruskai normal form and full unital qubit channel classification, and all three
  unital qudit cases (`docs/paper-gaps/bgh13_depolarizing_class.tex` resolved).
  `CSSTower.ExtProg.slot_run_zero_x_iff_evenZBeforeX`, `CSSTower.ExtProg.interleaved_counterexample`,
  and `PhysEff.mult_effX_le_of_evenOrder` (`FT/Tower/CSS/Circuits/ExtractionEvenOrder.lean`) generalize
  bare-ancilla syndrome extraction from `XFirst` to the exact `ExtractionSchedule.EvenOrder` parity
  condition. `CircuitNoise.Bipartite.isLocalStochastic_cnot_depolarizing`
  (`FT/CircuitMemory/NoisePropagation.lean`) proves linear `2Δ + 2` light-cone noise propagation
  at rate `c (Δ + 1)² p^{1/(2Δ + 2)}` for unidirectional bipartite bare-ancilla CNOT extraction.
  `FlatCircuit.branchOp_mul_toMatrix_eq_toFaultedQICCircuit_kraus`,
  `FlatCircuit.toMatrix_mul_branchOp_eq_toFaultedQICCircuit_kraus` (`Semantics/CircuitBridge.lean`),
  and `GHZDoubleCheckT.tCheck_full_single_fault` (`Stabilizer/Measurement/GHZDoubleCheckTCode.lean`) unify
  all single faults before `T_D†`, inside the 37-step Clifford core, and after `T_D` for the full
  `T` double-check circuit on `tri7`. `Toric.PolygonCountPlane`,
  `Toric.prob_minCorrection_failure_le_of_polygonCount_numeric` (`p ≤ 0.0373`), and
  `Toric.prob_minCorrection_failure_le_of_polygonCount_three` (`p ≤ 0.02859`)
  (`FT/Counting/SelfAvoidingWalks/Numbers.lean`) lift the 2D plane polygon-count bounds;
  `ShiftResistant.card_correctableShifts_eq_iff`, `ShiftResistant.exists_clifford_fourier_equal`,
  and `ShiftResistant.exists_clifford_phase_equal` (`Codes/Bosonic/ShiftResistant.lean`) complete
  the qudit shift-resistant GKP Clifford and perfectness results; and
  `Real.strictMonoOn_mul_binEntropy_div`, `HGPSSF.ltz_lemma8_printed_bound_insufficient`,
  `HGPSSF.ltz_lemma8_case4_printed_false`, and `HGPSSF.FGL.cond_prob_lt_two_mul_joint` resolve
  `docs/paper-gaps/expander_codes_corrections.tex`.
* **General stabilizer LDPC rate ceilings, correlated flagged erasure strong converses,
  workspace-independent preparation converses, and neutral-atom transport/dephasing bounds.**
  - *General stabilizer and label-sensitive LDPC rate ceilings beating Mergen Theorem 6
    (`Stabilizer/LDPC/Asymptotic.lean`, `GrowingRate.lean`, `CSSRate.lean`, `Corollaries.lean`,
    `Rate.lean`, `docs/research/qldpc/check-weight-rate.md`).* `CheckWeight.generalCeiling_lt_mergen`,
    `CheckWeight.limsup_general`, `CheckWeight.limsup_labels`, `CheckWeight.growing_bound`,
    `CheckWeight.weight_four`, `CheckWeight.limsup_growing`, `CSSCode.ofCheck_weight_four`,
    `CSSCode.ofCheck_limsup_growing`, `CSSCode.ofCheck_limsup_superlog`,
    `CheckWeight.dist_le_log_of_general_rate_gt`, `CheckWeight.dist_le_exp_of_weight_four_twoLabels`,
    `CheckWeight.limsup_general_lt_mergen`, `CheckWeight.tendsto_rate_zero_of_weight_four_twoLabels`,
    `CSSCode.ofCheck_dist_le_exp_of_weight_four`, and
    `CSSCode.ofCheck_tendsto_rate_zero_of_weight_four` (alongside the single-stage `w ≥ 3` bounds
    `CheckWeight.ceiling_lt`, `CheckWeight.rate_le`, `CheckWeight.dist_le_log_of_rate_gt`,
    `CheckWeight.limsup_rate_le`, `CheckWeight.limsup_rate_lt_mergen`,
    `CheckWeight.tendsto_rate_zero_of_weight_three`) prove that for checks of weight `≤ w`
    (`w ≥ 4`) and three-label site density `δ = limsup c/n`, growing distance forces
    `limsup (k / n) ≤ (w - 4 + δ)/w` (giving exact rate limit `k / n → 0` for weight-4 CSS /
    two-label families as `d → ∞`, `(4t + 8)k ≤ 10n` for `3^t < d`, and finite distance ceiling
    `d ≤ 3^(⌊5n/(2k)⌋ - 1)` at `w = 4` with no column-weight bound, removing the column-weight
    factor in Hsieh–Li–Lin Theorem 7.2), while superlogarithmic distance `d / log(n + 2) → ∞`
    forces `limsup (k / n) ≤ min((w - 3)(2w - 3)/(2w² + w + 4), ((w - 4)(w - 2) + (w - 1) δ)/(w² + 2))`
    — strictly improving Mergen Theorem 6's `(w - 3)/(w + 2)` for every `w ≥ 4` (e.g. `1/8` at
    `w = 4`, with finite logarithmic barrier at `generalCeiling w`), recovering Mergen Corollary 2
    and Theorem 5 for CSS / two-label families (`δ = 0`), and giving `k / n → 0` at `w = 3`.
    Redundant generators, arbitrary column degrees, and degenerate codes are allowed. Not proved:
    tightness of the general ceiling, ruling out positive-rate general weight-4 codes at growing
    distance, or `d = O(log n)` for the superlogarithmic bounds.
  - *Correlated flagged erasure optimal decoder, arbitrary-pattern bounded-step concentration,
    local commutation recovery, and finite strong converse beating Delfosse–Zémor Theorem 3.8
    (`FT/Erasure/Capacity/PatternChannel.lean`, `FT/Erasure/Pattern/Moment.lean`, `OptimalDecoder.lean`, `Rate.lean`,
    `StrongConverse.lean`, `ProjectedLoss.lean`, `CommutationProfile.lean`, `RecoveryFloor.lean`,
    `RecoveryRate.lean`, `RecoveryConverse.lean`, `Separation.lean`, `CommStrongConverse.lean`,
    `docs/research/qldpc/erasure-loss-classes.md`).* `StabCode.exists_optimal_flagDecoder`,
    `PatternLoss.fidelity_le`, `PatternLoss.optimal_fidelity`, and `GroupLoss.optimal_fidelity`
    prove the exact universal optimal entanglement fidelity `E[2^(-g(A))]` across all finite
    flagged-erasure pattern laws (even when distinct outcomes share the same erasure flags) via
    scaled transpose recovery for any encoder (Mao–Fang, arXiv:2611.24054, Lemmas 2.1–2.2). For
    arbitrary monotone bounded-step pattern laws (`PatternLoss.Bounded`, each trigger `j` adding
    `≤ b j` lost sites), `PatternLoss.Bounded.inverseClasses_le_product` and
    `PatternLoss.Bounded.inverseClasses_le_exp` prove Bernoulli–Laplace and exponential strong
    converses `≤ exp(-L² / (8 cost b r))` directly from any certified mean-leakage lower bound `L`. Combining local commutation recovery with singleton loss-class nullity,
    `GroupLoss.recoveryBase_lt_delfosseZemor`, `GroupLoss.recoveryBase_two`,
    `GroupLoss.fidelity_le_exp_at_delfosseZemor_all`, and
    `GroupLoss.entFidelity_iid_le_exp_at_delfosseZemor_all` strictly beat `R_DZ(p, w)` and prove
    exponential fidelity decay at `R = R_DZ(p, w)` for **every** `w ≥ 2`, `B ≥ 1`, and `0 < p < 1/2`
    (with no `w p ≥ 1` or distance hypothesis; also `GroupLoss.rateCeiling_lt_delfosseZemor_of_le_mul`,
    `GroupLoss.entFidelity_iid_le_exp_at_delfosseZemor`, and `GroupLoss.fidelity_le_exp_at_delfosseZemor`
    for singleton loss classes alone across `B γ ≤ w p`). At `w = 6`,
    `GroupLoss.weightSix_separation`, `GroupLoss.entFidelity_iid_weightSix`, and
    `GroupLoss.entFidelity_iid_weightSix_distTwo` push `p = 1/5` below `0.4834` with
    `F_e ≤ exp(-n / 46200)` unconditionally and `exp(-n / 11600)` at `d ≥ 2`, while
    `GroupLoss.weightSix_third_separation`, `GroupLoss.entFidelity_iid_weightSix_third`, and
    `GroupLoss.entFidelity_iid_weightSix_third_distTwo` cross `3/10` at `p = 1/3` (requiring both
    corrections simultaneously) with `F_e ≤ exp(-n / 236000000)` unconditionally and
    `exp(-n / 59000000)` at `d ≥ 2`. At `w = 4, p = 1/10`, where `w(1 - R_DZ) < 2` so singleton
    loss classes alone do not improve `R_DZ > 0.5201`, `GroupLoss.weightFour_tenth_separation`,
    `GroupLoss.entFidelity_iid_weightFour_tenth`, `GroupLoss.entFidelity_iid_weightFour_tenth_distTwo`,
    `GroupLoss.entFidelity_iid_weightFour_tenth_rate45`, and
    `GroupLoss.entFidelity_iid_weightFour_tenth_rate45_distTwo` give `recoveryBase = 207/457 < 0.453`
    (`exp(-n / 11000)` / `exp(-n / 2710)` at rate `1/2`) and `recoveryCeiling < 0.4203`
    (`exp(-n / 78000)` / `exp(-n / 19500)` even at rate `9/20 = 0.45`). Beyond disjoint-group
    models, `ShearerMeasure.exists_law` (`ForMathlib/Probability/ShearerMeasure.lean`),
    `FaultCoupling.exists_law` (`FT/Noise/TailBounds/DisjointCoupling.lean`),
    `ErasurePairing.sum_supermodular_le` (`FT/Erasure/Pattern/DisjointPairing.lean`),
    `HazardLoss.Admissible.paired`, `HazardLoss.paired_uniform` (`FT/Erasure/Hazard/Coupling.lean`),
    and `PatternLoss.meanLogical_ge` (`FT/Erasure/Pattern/Rank.lean`) couple arbitrary overlapping
    physical loss triggers via Shearer's hard-core measure with explicit conditional marginal bounds
    `η` to prove supermodular stabilizer-rank leakage lower bounds; `PatternLoss.coherent_le` and
    `PatternLoss.log_le` (`Quantum/Channel/Erasure/Coupled.lean`) extend the paired erasure converse
    to arbitrary trace-preserving quantum encoders (non-stabilizer included), while
    `PatternLoss.Bounded.fidelity_le_exp`, `PatternLoss.Bounded.fidelity_le_of_density`
    (`FT/Erasure/Capacity/PatternConverse.lean`), `HazardLoss.fidelity_le_of_rate`,
    `HazardLoss.fidelity_le_regular` (`FT/Erasure/Hazard/Channel.lean`, `FT/Erasure/Hazard/Check.lean`,
    `FT/Erasure/Hazard/Rate.lean`, `FT/Erasure/Hazard/Converse.lean`), and `HazardLoss.pair_separation`,
    `HazardLoss.fidelity_le_pair_weightSix` (`FT/Erasure/Hazard/PairGateLoss.lean`) prove finite exponential
    strong converses for overlapping hazards—excluding rate `1/2` for weight-6 stabilizer codes
    under two pair-loss triggers per atom at rate `1/8` (`ceiling < 0.463`, `F_e ≤ exp(-n / 3874)`).
    In addition, `PatternLoss.exists_inverseClasses_ge`, `PatternLoss.error_le_exp`,
    `PatternLoss.exists_fidelity_ge`, `PatternLoss.exists_error_le_moment`,
    `PatternLoss.Reads.exists_error_le_exp`, `PatternLoss.Reads.fidelity_le_exp`,
    `PatternLoss.achievable_of_reads`, `PatternLoss.capacity_of_reads`,
    `PatternLoss.stabilizer_capacity_of_reads`, `HazardLoss.Line.capacity`,
    `HazardLoss.Line.eventually_paired_iff`, `HazardLoss.Line.positive_capacity_iff`,
    `HazardLoss.Line.capacity_zero`, `HazardLoss.Line.positive_capacity_iff_margin`,
    `HazardLoss.Line.achievable_pair`, and `HazardLoss.Ring.capacity`
    (`Stabilizer/ErrorStructure/Erasure/ErasureMoment.lean`, `BlockRepetition.lean`, `LogicalRestriction.lean`,
    `FT/Erasure/Capacity/RandomFidelity.lean`, `ReadMoment.lean`, `ReadChannel.lean`,
    `ReadCapacity.lean`, `RestrictionCapacity.lean`, `FT/Erasure/Line/Capacity.lean`, `FT/Erasure/Line/Threshold.lean`,
    `FT/Erasure/Line/Positive.lean`, `FT/Erasure/Line/Zero.lean`, `FT/Erasure/Line/Scaling.lean`, `PairCapacity.lean`,
    `Quantum/Channel/Erasure/PatternCapacity.lean`, `Quantum/Channel/Erasure/Overlap.lean`,
    `FT/Noise/TailBounds/BernoulliTilt.lean`, `SequentialCoupling.lean`, `RunCover.lean`,
    `RunAvoidance.lean`, `docs/research/qldpc/overlapping-erasure-capacity.md`) prove exact
    erasure-moment, dyadic-interpolation, and fractional-footprint random stabilizer coding
    guarantees, variance-sensitive paired converses, exact `1 - 2ρ` quantum capacity across all
    trace-preserving quantum encoders for paired correlated erasures of subquadratic read weight,
    stabilizer capacity for monotone correlated families, and the sharp two-threshold
    characterization of width-`w` sliding erasures on an open line (`2wp ≤ 1` exact capacity
    `2(1-p)^w - 1`, `2wp > 1` disjoint pairing fails, `(w+1)p < 1` strictly positive stabilizer
    rate, `(w+1)p ≥ 1` zero unrestricted quantum capacity, plus `positive_capacity_iff_margin`
    for nonstationary growing bursts), and `BernoulliLaplace.finner`, `BernoulliLaplace.exp_assoc_le`,
    and `BernoulliLaplace.centered_le` (`FT/Noise/TailBounds/Finner.lean`, `HarrisMoment.lean`) prove finite
    Bernoulli Finner's inequality and two-sided centered exponential moment comparison via
    Harris/FKG, while `KrausFamily.bellAdjoint_cross_le`, `ErasedTest.overlap_le`, and
    `PatternLoss.fidelity_cube_le` (`Quantum/Channel/Recovery/DecoderOverlap.lean`, `ErasedTests.lean`,
    `FT/Erasure/Pattern/Cube.lean`) give a direct Kraus proof of the common-survivor decoder-overlap
    principle and a cube-of-erasures entanglement-fidelity bound for arbitrary trace-preserving
    quantum codes and decoders (Kondra et al., arXiv:2608.01308, Lemmas S1–S4). Not proved: matching code
    constructions, efficient decoder implementation, or unheralded/circuit-level faults.
  - *Workspace-independent low-energy preparation, Rydberg pulse-depth dichotomies, block-entanglement
    converses, quadratic/linear distance exponents on basis words and coherent Hamming balls,
    syndrome-band acceptance bounds, closed-walk exact protected dimension, and sharp `Θ(d²/N)`
    vacuum-loss matching (`ForMathlib/Coding/ShellFilter.lean`,
    `ForMathlib/Probability/GaussianDeficit.lean`, `Machine/RydbergPreparation.lean`,
    `RydbergEnergy.lean`, `RydbergBallConverse.lean`, `RydbergBarrier.lean`,
    `Stabilizer/ErrorStructure/Barriers/SyndromeWalk.lean`, `ErrorLoops.lean`, `WalkRefinement.lean`,
    `LogicalBarrier.lean`, `LogicalCentralizer.lean`, `Stabilizer/Hilbert/Preparation/WorkspaceEnergy.lean`,
    `BlockConverse.lean`, `SyndromeBand.lean`, `LoopAction.lean`, `LoopDimension.lean`,
    `LoopConverse.lean`, `ErrorDimension.lean`, `BarrierBand.lean`, `BarrierBounds.lean`,
    `BarrierEnergy.lean`, `Quantum/Code/Locality/CommutingChecks.lean`,
    `LocalCommutant.lean`, `ErrorSpan.lean`, `NoiseBall.lean`, `NoiseActions.lean`,
    `NoiseConverse.lean`, `ProtectedSubcode.lean`, `ProtectedPreparation.lean`,
    `DistanceConverse.lean`,
    `BallTest.lean`, `SpreadMoment.lean`, `LocalDistanceConverse.lean`, `LocalBallConverse.lean`,
    `ProductOverlap.lean`, `OverlapDimension.lean`, `LocalSharpness.lean`, `ChebyshevCode.lean`,
    `PairedGrid.lean`, `VacuumConverse.lean`, `ShellTest.lean`, `SectorCollision.lean`,
    `docs/research/qldpc/qldpc-preparation.md`).* Generalizing conflict-graph factorization and
    entanglement-depth converses (`QCode.CheckedBy`, compare Bravyi–Lee–Li–Yoshida,
    arXiv:2405.01332, Lemma 2(i) and Theorems 1, 3(i); Anshu–Nirkhe, arXiv:2011.02044, Lemma 14 &
    Theorem 20), `AtomArray.Preparation.finrank_mul_prepared_pow_le`,
    `AtomArray.Preparation.distance_or_data_energy`,
    `AtomArray.Preparation.exp_mul_data_syndromeMass_le`,
    `AtomArray.Preparation.data_distance_energy`,
    `StabCode.IsGeneratedBy.mul_data_syndromeMass_pow_le`,
    `StabCode.IsGeneratedBy.data_energy_converse`, and
    `StabCode.IsGeneratedBy.data_distance_energy` prove rate-independent, workspace-size-independent
    preparation converses forcing mean energy `Ω(k + d)` (with depth factor `(h + 1) 2^h`) and
    `≤ 2^(-r)` probability of `≤ b` violations in `k + d`, even for `k = 1`;
    `StabCode.IsGeneratedBy.block_syndrome_converse`,
    `StabCode.IsGeneratedBy.mul_normSq_projector_le_of_blockRankProd`, and
    `StabCode.IsGeneratedBy.mul_syndromeBallMass_le_of_blockRankProd` prove exponential strong converses
    from block Schmidt-rank products across correctable blocks. `QCode.DistGE.exp_mul_prepared_le`,
    `QCode.DistGE.exp_mul_prepared_dataOp_le`, `QCode.DistGE.exp_mul_ball_le`,
    `QCode.DistGE.exp_mul_ball_dataOp_le`, `QCode.LogicalDimensionGE.exp_mul_prepared_dataOp_le`,
    and `QCode.LogicalDimensionGE.exp_mul_ball_dataOp_le` prove prefactor-free quadratic distance
    exponents `exp(-⌊d/s⌋² / (8 t n))` on basis states and `exp(-⌊d/s⌋² / (16 t n)) · 2^(6 R)` on
    arbitrary coherent Hamming balls of radius `R` (even dimension 2, with arbitrary discarded
    workspace, protected logical subsystems, and no ball-volume hypothesis). Combining
    `BallTest.lean` with weighted Hamming-moment transfer (`QCode.CheckedBy.weighted_hammingDist_le`)
    and coherent syndrome-band decomposition (`Pauli.sum_syndromeMass_inl_eq`),
    `QCode.CheckedBy.exp_mul_prepared_le`, `QCode.CheckedBy.exp_mul_prepared_dataOp_le`,
    `QCode.CheckedBy.exp_mul_ball_le`, `QCode.CheckedBy.exp_mul_ball_dataOp_le`,
    `StabCode.IsGeneratedBy.exp_mul_ball_data_syndromeMass_le`,
    `AtomArray.Preparation.exp_mul_ball_data_syndromeMass_le`,
    `StabCode.IsGeneratedBy.exp_mul_ball_data_syndromeBand_le`,
    `StabCode.IsGeneratedBy.exp_mul_ball_data_syndromeBand_quadratic_le`,
    `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_le`, and
    `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_quadratic_le` prove length-free linear
    distance exponents `exp(-ℓ / (80 D))` on basis states and `exp(-ℓ / (640 D)) · 2^(3 R)` on
    arbitrary coherent Hamming balls of radius `R` for arbitrary sparse commuting-projector codes,
    stabilizer syndromes, arbitrary finite syndrome bands `A` (both LDPC linear and locality-free
    quadratic exponents), and `h`-pulse Rydberg preparations with unlimited discarded workspace and
    no sparsity threshold or rate hypothesis. `QCode.DistGE.vacuum_rejection` (`1 - P ≥ 2 m² / (N - 2 + 10 m²)`
    via `QCode.DistGE.two_shell_converse` and `QCode.LogicalDimensionGE.mul_shell_le_moment`) is
    matched up to constants by paired-Dicke binary codes `QCode.exists_pairedCode` (`N (1 - P) ≤ 42 d²`
    for `N ≥ (16 d² + 1)(d + 3)`), establishing optimal `Θ(d²/N)` loss. `QCode.basisOverlap_cover`,
    `QCode.DistGE.basisOverlap_le`, `QCode.DistGE.finrank_le_length_of_basisOverlap_eq`,
    `QCode.exists_degree_one_sharp`, `Dicke.chebyshevCode_bounds`, and
    `QCode.JointTests.sector_collision` prove sharp overlap bounds `m · P + 2 ≤ m`, distance-2
    dimension rigidity (`K ≤ n`), tight `(w - 2) log w` exponent matching at check degree 1, exact
    Chebyshev vacuum-gap codes, and two-copy sector collision bounds; for arbitrary (even
    disconnected) stabilizer syndrome bands `syndromeBand G A` and Gottesman's weight-`e` coherent
    error space under weight-`q` local errors, `Pauli.protects_of_loopSpace`,
    `Pauli.le_of_protects_band`, `Pauli.protects_band_iff`, `StabCode.DistGE.protects_errorSpace`,
    and `StabCode.protects_errorSpace_iff` determine the exact protected dimension from the loop
    centralizer / `shortNormalizer (2 * e + q)`; and for arbitrary (even non-commuting) local
    ground spaces and general quantum codes, `QCode.Protects.noiseInterior`,
    `QCode.protects_noiseBall_iff_interior`, `QCode.LocalGroundSpace.protects_noiseBall_iff`,
    `QCode.Protects.exists_subcode`, `QCode.protects_full_iff`,
    `QCode.LocalGroundSpace.protects_full_noiseBall_iff`, `QCode.exists_protected_interior_iff`,
    `QCode.Protects.prepared_overlap`, `QCode.Protects.ball_overlap`, and
    `QCode.DistGE.noisy_overlap` prove exact `2e` coherent noise transfer, Schur extraction of a
    concrete distance-`(q + 1)` subcode, exact feasibility iff with shifted-distance codes
    `2e + q + 1`, and two-sided coherent preparation error bounds allowing radius-`r` input balls
    and up to `e` coherent output errors simultaneously with unlimited discarded workspace; and
    whenever a protected logical pair survives single-site walks up to barrier height `b`,
    `AtomArray.Preparation.barrier_energy` and `AtomArray.Preparation.depth_of_barrier` prove
    Gaussian low-energy tails and mean energy `≥ b / 2 - O(δ 2^h √N)`, forcing
    `b² ≤ 10 δ² min(8^h n, 4^h m)` (logarithmic Rydberg pulse depth even with unlimited discarded
    workspace and no minimum code-distance or check-weight bound); at bounded check weight `w`,
    `AtomArray.Preparation.depth_of_sparse_barrier`, `depth_of_sparse_barrier_ball`,
    `StabCode.IsGeneratedBy.barrier_le_energy_sqrt`, `QCode.CheckBand.threshold`,
    `Finset.IsUnitXOS.sum_sq_decrease_le`, and `Finset.DeficitBound.le_mean_add_sqrt`
    (`Machine/RydbergSparseBarrier.lean`, `Stabilizer/Hilbert/Preparation/BarrierDeficit.lean`,
    `Quantum/Code/Preparation/CheckThreshold.lean`, `ForMathlib/Probability/BlockDeletion.lean`,
    `ThresholdDeficit.lean`, `docs/research/qldpc/qldpc-barriers.md`) prove width-independent square-root
    barrier deficits and `Ω(log(b + 1))` pulse depth at any sublinear barrier scale; and for
    coherent radius-`e` stabilizer error spaces, `StabCode.errorSpan_le_iff_le_errorSeed`,
    `StabCode.protects_errorSpace_iff_seed`, `StabCode.protects_errorSpace_le`,
    `StabCode.protected_ball_length`, and `StabCode.exists_errorSeparation`
    (`Stabilizer/Hilbert/ProtectedDimension/ErrorSeed.lean`, `ErrorProfile.lean`, `PeriodProtection.lean`,
    `ProtectionGain.lean`, `FlaggedFamily.lean`, `ForMathlib/Matrix/CauchyBinet.lean`,
    `docs/research/qldpc/qldpc-error-spaces.md`) determine the maximal seed code `T_e`, bound protected
    dimension by the input logical dimension `k`, and establish matching `Θ_{e,q}(g 2^{g/e})`
    array-size bounds for prescribed protection gain `g`; and under component confinement,
    `StabCode.IsGeneratedBy.cluster_deficit` and `StabCode.IsGeneratedBy.cluster_tail`
    (`Stabilizer/Hilbert/Preparation/ClusterPreparation.lean`) prove local-defect-density preparation
    obstructions and strong tail converses even at extensive total energy and with discarded
    workspace, while `F2.Boltzmann.shifted_partition_le`, `F2.Boltzmann.local_stochastic`, and
    `F2.Boltzmann.hasLocalMoment` (`Binary/Boltzmann/Weights.lean`, `Stabilizer/ErrorStructure/Barriers/DefectMoments.lean`) prove
    uniform Boltzmann partition comparison and local exponential moment bounds for binary subgroups
    with arbitrary redundancies. Not proved: adaptive
    measurement-and-feedback preparation, or constructing a code family realizing a linear barrier.
  - *Matching neutral-atom syndrome-extraction transport, coherence-limited velocity, temporal-cut
    basis-change budgets, integrated Hadamard-volume and near-unit-rate dephasing bounds, tilted
    dephasing-mask Pauli contraction, conditioned-noise observable tracking, and nonlinear-decoder
    dephasing bounds (`ForMathlib/Combinatorics/Benes.lean`, `Quantum/Channel/Phase/Clock.lean`,
    `Quantum/Channel/Phase/Strong.lean`, `Quantum/Channel/Phase/Interval.lean`, `Quantum/Channel/Phase/Peak.lean`, `Quantum/Channel/Phase/Penalty.lean`,
    `Codes/Quantum/ExtractionLimits/PhaseMask.lean`, `MaskContraction.lean`, `MaskSurvival.lean`, `PairDynamics.lean`,
    `Circuit/PauliSpace.lean`, `RecordPull.lean`, `Machine/Transport/Spatial/Tradeoff.lean`,
    `Time.lean`, `Scaling.lean`, `Robust.lean`, `Exponential.lean`, `Random.lean`, `Velocity.lean`,
    `Good.lean`, `Cumulative.lean`, `Decoder.lean`, `BareStorage.lean`, `CutClocks.lean`,
    `Lifetime.lean`, `Duty.lean`, `HighRate.lean`, `MaskedLayer.lean`, `LabelBoundary.lean`,
    `MaskLaw.lean`, `MaskSample.lean`, `MaskedTransfer.lean`, `ReadoutCost.lean`,
    `ReadoutTail.lean`, `ReadoutDemand.lean`, `ReadoutLog.lean`, `Machine/Transport/Cat/Circuit.lean`).*
    `AtomArray.Transport.Zoned.realize` and `AtomArray.Transport.Zoned.ldpc` construct uniform CSS
    LDPC syndrome-extraction schedules via Beneš routing (`Benes.two_pass`) in `O(Δ log N)` steps,
    `O(N)` sites, and time `O(Δ N^(1/(2e)))` without check-independence hypotheses. Matching converses
    `AtomArray.Transport.Pays.separated_bound`, `Pays.clipped_bound`, `Pays.adaptive_bound`,
    `Pays.work_bound` (`k² d ≤ 27 B n W`), `AtomArray.Transport.syndrome_time_bound`, and
    `AtomArray.Transport.extraction_lower` (`u² k² d ≤ 108 n N v² T^(2e)`) allow arbitrary nonuniform
    ancillas; `AtomArray.Transport.Causal.score_bound`, `AtomArray.Transport.robust_time_bound`,
    `AtomArray.Transport.Causal.exponential`, `AtomArray.Transport.exponential_time_bound`, and
    `AtomArray.Transport.randomized_exponential_time` drop exactness and ancilla-count dependence,
    proving exponential strong converses at arbitrary success scales `q = 2^(-(t+1))` (with extensive
    exponent in `k` at bounded check weight) and arbitrary input-independent randomness (compare
    Chu–Jiang, arXiv:2609.39705v3, App. E.7, Thm. 38 and Baspin–Fawzi–Shayeghi, arXiv:2302.04317,
    Thms. 23–24). Under finite coherence `T₂`, `AtomArray.Transport.PhaseNoise.MovesDephase.linear`,
    `AtomArray.Transport.noisy_time_bound`, `AtomArray.Transport.noisy_readout_time_bound`,
    `AtomArray.Transport.fast_failure`, and `AtomArray.Transport.fast_readout_failure` linearize any
    power-law `t^e` motion cap into an effective velocity limit and prove exponential failure below
    `Ω(√n)` time at fixed atom overhead; `AtomArray.Transport.PhaseNoise.Damped.frame_bound`,
    `Damped.decoder_bound`, `Damped.decoder_demand`, and `Damped.syndrome_bound` charge one bare-qubit
    dephasing penalty per logical qubit beyond any `r`-bit nonlinear decoder budget, independently of
    atom count, attained with exact equality on unencoded registers under arbitrarily subdivided
    storage by `AtomArray.Transport.PhaseNoise.storage_bare` (via `KrausFamily.clockLaw_add`).
    Extending to nonidentical phase rates and schedules with interleaved basis changes,
    `KrausFamily.HasTestBudget.phase_dispersion` and `KrausFamily.HasTestBudget.shannon` prove a
    closed finite-blocklength Shannon/dispersion strong converse against any test budget `1/d`;
    `AtomArray.Transport.PhaseNoise.DephasesFor.cut` concentrates each atom's dephasing between
    adjacent basis changes into a single product phase law at any temporal cut; and
    `AtomArray.Transport.basis_budget` integrates any additive cut constraint over a schedule window
    to bound `(Fintype.card A + basisChanges σ)`. Combining `basis_budget` with the certified peak
    dephasing capacity per interval `KrausFamily.interval_le_peak`, `KrausFamily.phasePeak_bounds`
    (`0.098996 ≤ phasePeak ≤ 0.098997`), and `KrausFamily.phasePeak_seven` (`7 * phasePeak < log 2`),
    `AtomArray.Transport.PhaseNoise.DephasesFor.integrate`, `DephasesFor.duty`,
    `DephasesFor.tangent`, `DephasesFor.high_rate`, and `DephasesFor.crossover` bound the sum of
    atoms plus individual Hadamards in every contiguous schedule window by
    `T * shannonDemand (2 ^ k) η ≤ (|A| + basisChanges σ) * (T₂ * phasePeak)` (plus the full
    supporting-tangent family, near-unit-rate logarithmic redundancy penalty, and fixed-to-growing
    redundancy crossover), with no decoding-complexity or readout restriction; and
    `Symp.mask_contraction`, `Symp.mask_survival`, `FlatCircuit.labelsBack_size`,
    `FlatCircuit.branch_labels`, `FlatCircuit.recordPull_labels`,
    `AtomArray.Transport.MaskedLayer.mix_labels`, `pairs_compress`, `compression_zero`, `lift_mem`,
    `AtomArray.Transport.PhaseNoise.DephasesFor.readout_tail`, `DephasesFor.readout_demand`,
    `DephasesFor.reliable_readout`, `DephasingStorageGeneral.NormalizedFrame.log_time`,
    `AtomArray.Transport.PhaseNoise.MovesDephase.below_cz_threshold`,
    `AtomArray.Transport.PhaseNoise.SiteLaw.Split.below_cz_threshold`,
    `AtomArray.Transport.PhaseNoise.DephasesFor.cz_volume`, `DephasesFor.cz_storage`,
    `DephasesFor.cz_threshold`,
    `AtomArray.Transport.few_pulses_failure`, and `AtomArray.Transport.fast_frame_failure` control
    surviving Pauli pair-count exponential moments via tilted dephasing masks on an information set,
    retain vanishing error at perfect storage, charge logarithmic reliability directly to recorded
    measurement bits and fixed-noise quantum sign frames, track Pauli observable spaces uniformly
    through conditioned noise and arbitrary record-dependent decoders, invert the Poisson
    readout-tail strong converse into a finite Gaussian-corrected measurement-bit requirement
    `(d + 1) T ≤ (R + A₀ + √(2 R A₀)) T₂`, bound entangling-gate volume `Ω(k T / T₂)` and
    short-interval high-rate storage without hardware caps (`Machine/Transport/Network/BoundaryWires.lean`,
    `WireIntervals.lean`, `WireVolume.lean`), and prove exponential failure below `k √d` CZ cost
    (regardless of available atoms, even when only displaced atoms dephase, `SiteCZ.lean`), with too few nonempty Rydberg pulses (even with unlimited local
    controls), and below `√n` time with unlimited records and Pauli frames (complemented by
    multiroot cluster-expansion / complex local-Kraus paired-path local stochasticity, exact
    synthetic Born readout laws, IDLS expected work, sharp Kraus centering, serial infidelity
    accumulation, and diamond-norm
    distance-power bounds for overlapping local channels—including heterogeneous coherent/stochastic
    per-location budgets—and encoded logical circuits
    `SimpleGraph.sum_pow_card_clusterCover_le`, `Finset.norm_sum_biUnion_le_exp`,
    `SyndromeTransfer.Paths.Bounds.isLocalStochasticSet`, `SyndromeTransfer.Paths.Bounds.norm_sum_bad_le`,
    `SyndromeTransfer.Hybrid.isLocalStochasticSet`, `SyndromeTransfer.Hybrid.traceDistance_le`,
    `SyndromeTransfer.LocalChannel.Noise.recovery`, `SyndromeTransfer.LocalChannel.Noise.diamond`,
    `SyndromeTransfer.LocalChannel.MixedNoise.recovery`,
    `SyndromeTransfer.LocalChannel.MixedNoise.diamond`,
    `SyndromeTransfer.LocalChannel.Noise.recovery`,
    `SyndromeTransfer.LocalChannel.models_of_trajectories`,
    `SyndromeTransfer.LocalChannel.MixedNoise.models`,
    `SyndromeTransfer.LocalChannel.Implements.comp`, `SyndromeTransfer.LocalChannel.Implements.protect`,
    `SyndromeTransfer.ReadoutLaw.expected_cost_le`,
    `SyndromeTransfer.Concentration.ArrayCode.born_models_iff`,
    `SyndromeTransfer.Concentration.ArrayCode.metrics_necessary`, `KrausCenter.exists_residual_le_iff`,
    `KrausCenter.abs_infidelity_sub_sum_le`
    in `FT/Counting/Peierls/ClusterExpansion.lean`, `FT/Decoding/SyndromeTransfer/LocalStochasticLaw.lean`, `PauliPairs.lean`,
    `GibbsChannels.lean`, `GibbsTransfer.lean`,
    `LocalChannelRecovery.lean`, `MixedRecovery.lean`, `EncodedRecovery.lean`, `FT/Decoding/SyndromeTransfer/Runtime.lean`,
    `ReadoutConcentration.lean`, `Quantum/Channel/KrausCenter.lean`,
    `docs/research/qldpc/qldpc_syndrome_transfer.md`; finite-width bidirectional expansion of seven
    matchings `PermutationExpansion.seven_good_count`, `PermutationExpansion.exists_seven` in
    `Classical/LDPC/PermutationExpansion.lean`; expander-matching parallel Bell-pair cat
    verification preserving record distance at every fault weight and compiled to cat-assisted CSS
    syndrome-extraction instruments and stochastic/coherent paired-bath memory thresholds (including
    coherent bath-path preservation, explicit coherent gate-strength thresholds, and destructive
    logical-`Z` readout) on the moving atom array in `PermutationCat.exists_verifier`,
    `PermutationCat.Consistent.same_record`, `PermutationCat.Quantum.Design.threshold`,
    `PermutationCat.Quantum.Design.paired_bound`, `PermutationCat.Quantum.Execution.traceDistance_le`,
    `PermutationCat.Quantum.Process.traceDistance_le`, `AmplitudeMasks.dilation`,
    `AtomArray.Transport.Cat.Amplitude.Layer.expands`,
    `AtomArray.Transport.Cat.implements`, `AtomArray.Transport.Cat.branch_cat`,
    `AtomArray.Transport.Cat.Array.realize`, `AtomArray.Transport.Cat.Instrument.projective`,
    `AtomArray.Transport.Cat.Contacts.correct`,
    `AtomArray.Transport.Cat.Perturbations.traceDistance_le_sectors`, and
    `AtomArray.Transport.Cat.Perturbations.destructive_distance` in `FT/Gadget/PermutationCat/Cat.lean`,
    `FT/Gadget/PermutationCat/Memory.lean`, `FT/Gadget/PermutationCat/Pairs.lean`, `FT/Gadget/PermutationCat/Channel.lean`,
    `FT/Gadget/PermutationCat/Bath.lean`, `FT/Gadget/PermutationCat/Destructive.lean`, `FT/Gadget/PermutationCat/Pinching.lean`,
    `FT/Noise/Models/AmplitudeChoice.lean`, `FT/Noise/Models/SharedBath.lean`, `Machine/Transport/Cat/Circuit.lean`,
    `Machine/Transport/Cat/Array.lean`, `Machine/Transport/Cat/Amplitude.lean`, `Machine/Transport/Cat/Instrument.lean`, `Machine/Transport/Cat/Readout.lean`, `Machine/Transport/Cat/Bath.lean`,
    `Machine/Transport/Cat/Perturbations.lean`, `docs/research/rydberg/rydberg-cat.md`; low-temperature Pauli Gibbs preparation
    strong converses, exact independent-to-repetition binary Gibbs moment transition, and `Ω(√n)`
    thermal spread bounds for single-shot Gallager memories in `F2.Boltzmann.isGreatest_moment`,
    `StabCode.IsGeneratedBy.test_cold_rate`, `AtomArray.Preparation.depth_of_gibbs`,
    `SingleShotCSSFamily.test_gibbs`, and `SingleShotCSSFamily.exists_gallager_requiresSqrtSpread`
    in `Binary/Boltzmann/Extremes.lean`, `Stabilizer/Hilbert/Preparation/ThermalRate.lean`,
    `Machine/RydbergThermal.lean`, `FT/ConstantOverhead/SingleShot/Thermal.lean`, `FT/ConstantOverhead/SingleShot/ThermalLimit.lean`,
    `docs/research/qldpc/qldpc-thermal.md`; quadratic all-code erasure converses for product-driven,
    grouped-hazard, and sliding-window line erasures in `PatternLoss.CommonBound.fidelity_sq_le`,
    `HazardLoss.fidelity_le_groups`, and `HazardLoss.Line.fidelity_le_blocks` in
    `FT/Erasure/Pattern/Product.lean`, `FT/Erasure/Hazard/Product.lean`, `FT/Erasure/Line/Exponent.lean`; unified
    check-deficit low-energy tails, adaptive gate-pulse thresholds, and local-work quadratic
    separator bounds in `AtomArray.Transport.CheckDeficit.low_energy`,
    `AtomArray.Transport.CheckDeficit.mean`,
    `AtomArray.Transport.PhaseNoise.SiteLaw.Split.below_pulse_threshold`, and
    `AtomArray.Transport.LinkMeasure.Requires.work_bound` in `Machine/Transport/CodeTests/DefectTail.lean`,
    `GatePulse.lean`, `AdaptiveWork.lean`; plus universal Edmonds' blossom decoding for
    column-weight-`≤ 2` problems and reliable-product subgraph TVD thresholds at `((24 * e) ^ 2)⁻¹`
    for surface-code transversal Clifford circuits in `DistProblem.isMinWeight_blossomMinWeightDecoder`,
    `AFT.FoldCode.surface_singleProduct_blossom_le`, and
    `AFT.FoldCode.surface_exists_blossomSubgraph_tvDist_le` in
    `FT/Decoding/SubgraphBlossomThreshold.lean`, concrete Edmonds' blossom `O(p)`
    local-stochastic transversal-CNOT error propagation on the 3D toric spacetime block in
    `Toric.Spacetime.toricCNOT_blossom_localStochastic` in
    `FT/Decoding/ToricCNOTLocalStochastic.lean`, and Campbell's general homological-product cubic
    soundness (`f(x) = x³/4`), arbitrary 4D homological-product single-shot preparation in both
    sectors, and unconditional multi-round single-shot stability for both `X` and `Z` errors in the
    4D toric code (using `BasedComplex.distance_toric4D_css` from `Stabilizer/ProductCodes/Homological/ToricDistance.lean`)
    in `BasedComplex.isSound_tensor_cubic`, `BasedComplex.isSingleShotPrep_homProd4_X`,
    `BasedComplex.isSingleShotPrep_homProd4_Z`,
    `BasedComplex.toric4D_singleShot_multiRound_bounded_X`, and
    `BasedComplex.toric4D_singleShot_multiRound_bounded_Z` in
    `Stabilizer/ProductCodes/Homological/HomologicalSoundness.lean`; plus exact low-noise minimax risk of arbitrary
    stabilizer codes (`StabCode.tendsto_localRisk`, `StabCode.leadingRisk_eq_count`,
    `StabCode.leadingRisk_ge_choose`), sparse stabilizer capacity and convergence on fixed-width
    erasure lines (`PatternLoss.sparse_rate_of_blocks`, `HazardLoss.Line.sparse_below`,
    `HazardLoss.Line.stabilizer_limit`), worst-case CSS local stochastic threshold bracketing at
    inverse-square check width `1/w²` (`WindowCode.uniform`, `WindowCode.eventually_not_uniform`,
    `CSSCode.Thickening.eq_distanceBalancing`, `docs/research/qldpc/qldpc_window_codes.md`), echoed
    Rydberg array memory and destructive readout bounds with physical projection timing
    (`AtomArray.Transport.Echo.Compiled.traceDistance_le_sectors`,
    `AtomArray.Transport.Echo.Compiled.destructive_distance`), arbitrary-private-outcome and
    rank-bounded-trajectory pulse converses (`AtomArray.Transport.PhaseNoise.Trial.pulses`,
    `AtomArray.Transport.PhaseNoise.Trial.gate_pulses`), DKLP §5.1/§6.3 computable `O(L⁶)` toric
    matching decoder and independent-rate noisy-syndrome thresholds (`Toric.decodeFullC_spec`,
    `Toric.Spacetime.prob_logicalFailure_le_combine_indep`), and Michael et al. 2016 bosonic
    binomial approximate loss recovery and `√17` code (`Fock.Binomial.exists_lossRecovery_exp`,
    `Fock.Sqrt17.corrects_one_loss`, `Fock.Sqrt17.mean_photon`); plus the Cycle 15 milestones:
    completion of the qudit quantum Hamming bound for all `q ≥ 2` via the qutrit middle range
    (`QCode.quditHammingBound_three`, `QCode.quditHammingBound_all'`, `docs/new-results/qutrit-hamming.md`),
    exact certification of Zhao et al. Table A1 `[[1152, 580, 12]]` (`ApmZhaoTableA1.numLogical_eq`,
    `ApmZhaoTableA1.distance_eq_twelve`, `docs/new-results/zhao-1152.md`), unconditional constant-overhead
    linear-distance quantum Tanner codes at every fixed rate `0 < R < 1` via weighted mixing and explicit
    fixed-degree `SL_3(𝔽_p)` Cayley expanders (`QuantumTanner.RatioFamily.constant_overhead`,
    `SLThree.exists_fixed_degree`, `docs/new-results/tanner-ratio.md`), full Nemec–Tansuwannont for all
    lengths and radii (`StabCode.degenerate_hamming`), strong quantum erasure converse and finite sizing
    (`Capacity.erasureChannel_strong_converse`), Fowler first-passage circuit thresholds (`0.001082` 8-step,
    `0.00141` 6-step, `0.00229` ion-trap, `FowlerCircuit.eightStep_tvDist_firstPassage`,
    `FowlerCircuit.sixStep_tvDist_firstPassage`, `FowlerCircuit.short_ionTrap_tvDist`,
    `FowlerCircuit.Sizing.optimal_and_unit_scaling`), sharp `ℓ⁻¹` leakage lifetime scaling and 4× coarse-flag
    wire savings (`Toric.Extraction.Leakage.sideFor`, `docs/new-results/leakage-scaling.md`, `leakage-flags.md`),
    exact minimax decoding LP, iceberg cut gap, and exact unrotated surface-code leading bit-flip counts
    (`StabCode.minimax_local`, `StabCode.minimax_masks`, `Zoo.Iceberg.localRisk_code`, `Zoo.Iceberg.cut_gap`,
    `HGP.criticalLoss_surfaceCode_firstBitFlip`, `criticalLoss_surfaceCode_bitFlip`,
    `StabCode.CriticalLoss.tendsto_iidOptimum`, `docs/paper-gaps/unrotated_surface_leading_count.tex`),
    shallow feedback entropy converses (`Matrix.TestAgainst.feedback_entropy`,
    `StabCode.IsGeneratedBy.energy_feedback`, `SingleShotCSSFamily.feedback_gibbs`,
    `docs/research/qldpc/qldpc-feedback.md`), flat-output simultaneous diamond/entanglement recovery, exact
    diamond-norm quantum capacity equivalence, mean-half-loss zero-capacity classification, tensor-stable
    local separation, wide-pulse continuum stabilizer capacity, and unflagged row-fault decoding
    (`Capacity.recoveryOptimum_of_flat`, `Capacity.recoveryOptimum_exp_coherent`,
    `Capacity.quantumCapacityDiamond_eq`, `PatternLoss.HalfLoss.capacity_zero_iff`,
    `PatternLoss.strictLocal_powers_iff`, `HazardLoss.Line.continuum_limit`,
    `HazardLoss.Line.continuum_uniform`, `StabCode.CorrectsAvoiding.robust_decoder`,
    `StabCode.CorrectsAvoiding.amplify`), predetermined-query local search, stretched-exponential critical-width
    decoding, and distribution-free randomized Pauli table dominance (`SyndromePacking.BinarySearch.wrong_bit`,
    `SyndromePacking.BinarySearch.truncated_fail`, `SyndromePacking.Critical.failProb`,
    `SyndromePacking.Critical.eventually_small`, `StabCode.PauliRecovery.Model.robust_iff`,
    `StabCode.PauliRecovery.Model.optimal`), paired/dual-rail Rydberg transport and signed spatial-gradient
    stencils under coherent bath-controlled fields (`AtomArray.Transport.Rail.Device.traceDistance_le_sectors`,
    `Rail.realize`, `Rail.Stencil.realize`, `Rail.Exposure.branch`, `Rail.Exposure.Smooth.budget`),
    adaptive moving-array extraction converses under arbitrary spatial correlations and unit-score
    check-weight-free bounds (`AtomArray.Transport.PhaseNoise.Protocol.extraction_mean`,
    `extraction_counts`, `extraction_time`, `extraction_marginal`, `extraction_distance`,
    `LinearDemand.counts`), and gate-level adaptive post-selected Clifford circuits for Bravyi–Kitaev
    Theorems 1 & 2 (`DistillationCircuit.bk_theorem1_cliffordCircuit`,
    `DistillationCircuit.bk_theorem1_cliffordCircuit_universal`,
    `DistillationCircuit.bk_theorem2_cliffordCircuit`,
    `DistillationCircuit.bk_theorem2_cliffordCircuit_universal`, resolving
    `docs/paper-gaps/bk05_thresholds_assembly.tex`), plus the Cycle 16 milestones: exact printed
    Gottesman eq. (15.66) rate `C(A, t + 1)(2 e q)^{t + 1}` with constant `1` repairing Lemma 15.7
    via untruncated bad sets and raising the Steane coherent threshold to `> 1 / 15060227`
    (`HilbertMB.Kit.isLocallyBounded_badTow_bookRate`, `HilbertMB.Kit.exists_level_statDist_bookRate`,
    `HilbertMB.SteaneKit.steane_bookThreshold_gt` in `FT/Generic/CoherentNoise/BookRate.lean`, resolving
    `gottesman_errata.tex`, `gottesman_hilbert_tower_scope.tex`, and
    `gottesman_threshold_universal.tex`), Menon et al. Theorem `thm::dzdx` (`d_Z ≤ d_X`), exact
    logical dimension `k = 3 · finrank (ker A ∩ ker B ∩ ker C)`, exact metacheck homology, and the
    non-semisimple `ℤ₂ × ℤ₂` obstruction for abelian tricycle codes
    (`Tricycle.zDistance_le_xDistance_of_odd`, `Tricycle.numLogical_groupCode_of_odd`,
    `Tricycle.ker_hMeta_eq_range_hZ_sup_commonKer_of_odd`,
    `Tricycle.Counterexample.nonsemisimple_xLogical_all_zOfX_trivial` in
    `Stabilizer/GroupAlgebra/Tricycle/Distance.lean`), and closed-form 4-cycle-free plus kernel-checked
    symmetry-reduced finite-memory SAW bounds unconditionally raising the 2D and 3D toric thresholds
    for all `L ≥ 3` to `p ≤ 0.03435` (`μ₂ ≤ 2.745`, `m = 8`) and `p, q ≤ 0.010934` (`μ₃ ≤ 4.808`,
    `m = 6`, with tighter prefactor `(1/2) T L² < (6/5) T L²`, `Toric.polygonCountPlane_memory8`,
    `Toric.prob_minCorrection_failure_le_of_memory8`, `Toric.Spacetime.polygonCount_memory6`,
    `Toric.Spacetime.prob_logicalFailure_le_of_memory6` in
    `FT/Counting/SelfAvoidingWalks/FourCycle.lean`, `FT/Counting/SelfAvoidingWalks/MemoryData.lean`, and
    `FT/Counting/SelfAvoidingWalks/Memory.lean`), plus the Cycle 17 milestones: symmetry-reduced forbidden-offset
    SAW automata (`ForbSAW`) unconditionally pushing 2D (`m = 12`, `1,907` `D₄`-reduced states)
    and 3D (`m = 10`, `3,084` `B₃`-reduced states) toric thresholds for all `L ≥ 3` to
    `p ≤ 0.03523` (`μ₂ = 2.712`) and `p, q ≤ 0.011153` (`μ₃ = 4.761`, prefactor `(2/3) T L²`,
    `Toric.polygonCountPlane_memory12`, `Toric.prob_minCorrection_failure_le_of_memory12`,
    `Toric.Spacetime.polygonCount_memory10`, `Toric.Spacetime.prob_logicalFailure_le_of_memory10`
    in `FT/Counting/SelfAvoidingWalks/Forb.lean`); full formalization of Rains Theorem 14
    (`QCode.rains_theorem_fourteen`, `StabCode.rains_theorem_fourteen`), the complete "Moreover"
    of Rains Theorem 15 for every `m ≥ 1` (purity, evenness, `Sh = B`, `B_{2k} = A_{2k}`, unique
    extremal enumerators for impure/nonadditive `((6m − 1, K ≥ 2, 2m + 1))` codes, plus extremal
    `((6m, 1, 2m + 2))` Type II evenness/uniqueness and `((6m + 5, 1, 2m + 3))` uniqueness, and
    the exact `↔` stabilizer even-subcode theorem `StabCode.distGE_iff_exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one`),
    and exact Bell-pair `↔` equivalences between extremal `((6m − 1, K ≥ 2, 2m + 1))` and pure
    Type II `((6m, 1, 2m + 2))` codes (`QCode.weightCoeff_bellCode_succ`,
    `QCode.exists_six_mul_sub_one_iff_exists_pure_six_mul`,
    `StabCode.odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one`,
    `StabCode.exists_six_mul_sub_one_iff_exists_selfDual_six_mul` in
    `Quantum/Code/Rains/EvenSubcode.lean`, `Quantum/Code/Rains/TheoremFourteen.lean`, and
    `RainsBellCorrespondence.lean`); and coprime CRT Heisenberg–Weyl group isomorphism and
    Kronecker matrix equivalence (`QuditPauli.coprimeEquiv`, `QuditPauli.crtMatrixEquiv`,
    `QuditPauli.toMatrix_reindex_crtEquiv` in `Pauli/CoprimeQudit.lean`), raising Gottesman book
    coverage to `296 done, 6 restricted, 0 open, 18 excluded` with zero restricted rows across
    Chapters 1–13 and 17; plus the Cycle 18 milestones: 100% computable `Costed` polynomial-time
    minimum-weight boundary matching decoder (`BoundaryMatching.decodeFullC`, `decodeFullC_spec` in
    `Binary/Matching/BoundaryRun.lean`), computable `O(L⁶)` bounded surface-code matching decoder
    (`BoundedSurface.Cellulation.runDecoderFullC`, `runDecoderFullC_cost_le_L6` in
    `Codes/Quantum/MatchingRunSteps.lean`), `MatchingGraph` subdivided blossom wiring
    (`MatchingGraph.weightedBlossomRunC`, `weightedBlossomRunDecoder` in
    `FT/Decoding/Matching/GraphBlossomRun.lean`), and end-to-end `Costed` blossom decoding across all
    Fowler reset and repeated-measurement surface-code circuits with uniform polynomial RAM bound
    `≤ 7280000 W² (T + 2)³ (m + 2)⁶` and all 10 TV-distance thresholds proved directly for the
    `Costed` blossom decoders (`FowlerCircuit.eightStep_run_tvDist_firstPassage`,
    `sixStep_run_tvDist_firstPassage`, `standard_run_tvDist_firstPassage`,
    `short_ionTrap_run_tvDist` in `FT/Surface/FowlerCircuit/CostedBlossom.lean`); exact characterization of
    Cain et al. §III weight-3 transversal-CNOT readout hyperedges (full-model bulk pair
    irreducibility, interior arbitrary-sum irreducibility for even-column codes, and both sharp
    boundary converses: `TransversalCNOTDem.not_eq_add_of_order_le_two_control_Z`,
    `not_mem_span_interior_order_le_two_control_Z`, `boundary_readout_decomp_control_Z` in
    `Circuit/TransversalCNOTDemIrreducible.lean`); 100% computable linear-time BFS spanning relative
    forest and single-pass reverse-BFS peeling ML erasure decoders (`Peeling.bfsForestC`,
    `Peeling.decodeLinearC`, `decodeLinearC_spec` `≤ 16 |V| + 15 |E|`, `decodeLinearC_isML` in
    `Binary/UnionFind/PeelingRun.lean`, plus `Toric.decodeErasurePauliLinearC` `≤ 92 L²` and
    `BoundedSurface.Cellulation.decodeErasurePauliLinearC` `≤ 16 |V| + 16 |F| + 30 |E|` in
    `Codes/Quantum/PeelingRunInstances.lean`, closing Delfosse–Zémor Algorithm 1 step 1 and
    Theorems 1–2 linear running time); and 100% computable `O(N log N)` Union–Find decoders via
    union-by-size and `O(1)`-mergeable binary boundary trees (`UnionFind.ufGrowC`,
    `UnionFind.decodeUFC`, `decodeUFC_spec` `≤ 10 N (log₂ N + 1) + 102 N + 2`, `decodeUFC_corrects`
    in `Binary/UnionFind/Run.lean`, plus `Toric.decodeUFPauliC` and
    `BoundedSurface.Cellulation.decodeUFPauliC` in `Codes/Quantum/UnionFindRunInstances.lean`),
    alongside coverage-ledger audits raising Trivedi coverage to `239 done, 1 restricted, 0 open,
    17 excluded` and recording AGP Lemma 10 (`AGPLemma10.norm_sum_allBad_le`) and exact FGL18
    Theorem 13 (`HGPSSF.FGL.theorem13_exact_of_expansion_cond`); plus the Cycle 19 milestones:
    exact-coefficient overlapping multi-level AGP Lemma 10 (`AGPLemma10.isLocallyBounded_push_malSet`,
    `AGPLemma10.exists_level_norm_le_agp35235` reaching `> 1 / 38400 ≈ 2.604 × 10⁻⁵` for
    `A = 490, B = 35235`, and coherent bit-tower thresholds `< 1 / 521` / `≤ 1 / 350` in
    `FT/ExRec/MalignantPairsOverlapping.lean`), exact-coefficient full Hilbert-space and
    continuous-time Hamiltonian `Kit` Lemma 15.7 (`HilbertMB.SteaneKit.steane_exactThreshold_gt`
    `> 1 / 515685`, `> 29.2×` above Gottesman eq. (15.66), `steane_exists_level_statDist_of_hamModel_exact`
    in `FT/Generic/CoherentNoise/SharpRate.lean`), concrete malignant-pair coherent Steane towers
    (`QCoh.SemMal.exists_level_wrongProbQ_sem` / `exists_level_polylog_sem` at `1 / 211600` for
    CSS `B = 206985` in `FT/Tower/Coherent/CSSSemantic.lean`, and `QCoh.Pruned.exists_level_wrongProbQ_pruned`
    / `exists_level_polylog_statDist_det_pruned` at `1 / 236200` for all Clifford circuits `B = 231681`
    in `FT/Tower/Coherent/Clifford/Pruned.lean`), `34.95×` sharper refined-pair (`B = 295425`,
    `1 / 300000`) coherent thresholds across random-outcome Clifford `statDist`, independent
    channels, amplitude damping (`1,221×` in `γ`), bath-entangled feed-forward, in-tower
    magic-state distillation, and universal Clifford+`T` / finite-gate-set circuits with
    polylogarithmic overhead (`QCoh.exists_level_polylog_statDist_clifford_refined`,
    `QCoh.exists_level_statDist_ampDamp_le_refined`, `QDistill.exists_distill_ff_le_refined`,
    `QCohU.threshold_gateSet_polylog_encRaw_refined` in `FT/Hamiltonian/Coherent/UnitaryExactThreshold.lean`,
    extending `FT/Tower/Coherent/Clifford/ExactStatDist.lean`), `6.65×` sharper Eulerian dynamical
    decoupling (`S ≤ 1 / 688`) and `> 1,970×` sharper AKP long-range power-law noise thresholds
    (`QCohDD.exists_level_wrongProbQ_dd_of_strength_pruned`,
    `QCohAKP.exists_level_wrongProbQ_akp_strength_pruned` in `FT/Tower/Coherent/DDAndAKPExact.lean`),
    `250,000×` sharper 1D
    `[[25, 1, 5]]` Bacon–Shor coherent line threshold (`BS5Line.exists_level_norm_sum_cbadLine_le_exact`
    at `2.5 × 10⁻⁵⁵` in `FT/NearestNeighbor/Line/LineAmplitudeExact.lean`), `> 252×` sharper routed 2D/two-line
    Hamiltonian threshold (`HilbertMB.SteaneKit.threshold_hamiltonian_layout_exact` in
    `FT/NearestNeighbor/TwoLines/HamiltonianExact.lean`), and exact fragile-site Möbius representations yielding
    `> 125×` sharper universal Clifford+`T` safe-SWAP CP & continuous-time Hamiltonian thresholds
    on two offset lines and two rows of the 2D square grid (`DagExRec.Wiring.hasRepW_subset_badFrag_exact`,
    `HilbertMB.MemTower.FProg.threshold_hamiltonian_layers_safeSwap_exact` in
    `FT/Tower/Coherent/ExactFrag.lean` and `FT/NearestNeighbor/SafeSwap/ExactThreshold.lean`), together with the
    sharp `3/14` readout-savings law and `O(k^{1/16})` fixed-depth gate gap (`PauliReadout.trial_fits`,
    `PauliReadout.resourceAtPremium_limit`, `PauliReadout.Direct.fine` from PR #308); and the Cycle 20
    milestones: scheduled Clifford (`139.6×`, `QHam.cohWExact < 10¹²`) and explicit closed-form
    universal injected-magic-state (`QHam.qUnivExact > 1 / (8 · 10¹²)`, `> 7.78 × 10¹²×` above
    `1 / (6720 a b)`) Hamiltonian, coherent/over-rotation, late-magic, adversarial CP
    (`QHam.pCPExact > 1 / (64 · 10²⁴)`), and arbitrary-schedule slow-measurement thresholds
    (`FT/Hamiltonian/MagicTower/ExactRates.lean`, `FT/Hamiltonian/Coherent/InjectExactThreshold.lean`), `250,000×`
    amplitude / `6.25 × 10¹⁰×` diamond-norm 1D nearest-neighbour `[[25, 1, 5]]` universal line
    thresholds with explicit `K = 64002` and closed-form in-line magic-state distillation
    (`FT/NearestNeighbor/Line/ExactThreshold.lean`), exact signed logical Pauli and Hilbert-space code-space
    unitary intertwining `U E = E V` for symmetric HGP fold gadgets (`HGPFold.apply_layers_hgpLogicalEmbed`,
    `HGPFold.hgpLayer_encoder`, `HGPFold.hgpLayers_encoder` in `FT/ConstantOverhead/HGP/FoldLogicalSigns.lean`,
    discharging Section 5 of `docs/paper-gaps/xu24_hgp_clifford_generation.tex`), together with the
    PR #309 / #312 / #313 direct-readout advances (`O(k^{1/32})` unequal-panel gate gaps,
    reweighting invariance, three fourth-root peaks, and exact limiting savings frequencies/means);
    and the Cycle 21 milestones: exact sharp anticoncentration phase transition at `ℓ_c = n ln n`
    for sparse random IQP circuits (`IQP.Sparse.sharp_anticoncentration_phase_transition`,
    `two_pow_mul_avgCollisionSparse_le_sharp`, `eventually_two_pow_mul_avgCollisionSparse_le_of_hangleiter_depth`,
    `eventually_two_pow_mul_avgCollisionSparsePhase_le_sharp`, `sharp_lower_bound_pow`,
    `eventually_five_le_at_critical_depth` in `FT/Limits/IQP/SparseSharpThreshold.lean`, beating Hangleiter
    et al.'s `(11/4) n log₂ n` by nearly `4×` and closing the sharp-constant gap in
    `docs/paper-gaps/bluvstein24_iqp_scope.tex`), non-CSS logical bases (qubit permutations realizing
    logical `CZ`) and minimal generating gate sets with sharp optimality lower bounds (`< k` CNOTs /
    `1` generator) for phantom CSS codes (`CSSCode.IsLogicalBasis.nonCSSEncoder`,
    `PhantomIn.exists_permQubits_mul_nonCSSEncoder_eq_cz`, `Cube832.exists_qubitPerm_nonCSS_cz`,
    `phantomIn_of_stronglyConnected`, `phantomIn_iff_cyclePerm_and_cnot`,
    `Matrix.not_all_transvections_of_card_lt`, `Matrix.not_all_transvections_of_single_gen` in
    `Codes/Phantom/NonCSS.lean`, closing all non-numerical gaps in
    `docs/paper-gaps/koh26_phantom_codes_scope.tex`), Hilbert-space measurement-based in-block
    `CNOT` (`1/8` uniform branch probability, CPTP completeness, corner-ancilla pure-`Z`/pure-`X`
    row/column GPPM geometry) packaged with fold-transversal gadgets into full Hilbert-space
    Clifford generation for symmetric HGP codes (`HGPFold.hgp_inBlock_mbCNOT_exact`,
    `hgp_inBlock_mbCNOT_prob`, `hgp_clifford_generators_hilbert` in `FT/ConstantOverhead/HGP/Teleportation/InBlockCNOT.lean`),
    physical mask-code realization of Step 4 of Alg. `alg:HGP_grid_PPMs`, end-to-end 3-block GPPM
    readout, and Step 4 single-round fault distance `≥ d` (`HGPMask.maskCode`, `maskMap`,
    `min_minDist_le_distance_maskCode`, `maskStep_realizes_step4`, `gppm_threeBlock_readout`,
    `le_faultDist_maskStep` in `Codes/HGPMaskCode.lean`, closing the mask-code realization gap in
    `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`), palindromic degree-optimal `EvenOrder`
    HGP bare-ancilla extraction slots of depth `2D + (D % 2) + 2` (`2D + 2` exact degree optimum
    for even `D ≥ 2`, matching Tremblay–Delfosse–Beverland Thm. 1) wired into the full
    constant-overhead physical protocol (`ExtractionSchedule.EvenOrder.row_weight_add_two_le_X`,
    `HGPSSF.exists_evenOrder_hgp_twoD`, `exists_evenOrder_hgp_twoD_of_even`,
    `PhysEff.exists_hgp_eff_twoD`, `SingleShotCSSFamily.constant_overhead_protocol_phys_twoD` in
    `FT/ConstantOverhead/HGP/FastExtraction.lean`), together with PR #315's whole-unit direct-readout ceiling law;
    and the Cycle 23 non-Harrow–Nielsen milestones across 6 new modules (5,583 lines):
    (1) multi-qudit Wigner-negative bound magic for every odd prime `d ≥ 5` (`d ≥ 3` for the
    fidelity gap and pure-stabilizer characterization) and every finite register `κ`
    (`BoundMagicQudit.wigner_negative_not_distillable_prime_all`,
    `wigner_negative_exact_not_distillable_prime_all`, `exists_fidelity_gap_mem_boundSet`,
    `pureProj_mem_boundSet_iff_pureStab` in `Quantum/BoundMagicQudit/MultiQudit.lean`);
    (2) mixed-dimension qudit bias-preserving continuous-path no-go and iff diagonal
    characterization (`BiasNoGoQudit.isBiasPreserving_iff_perm_mul_diag`,
    `isBiasPreserving_propagated_iff`, `exists_biasPreserving_path_iff_isDiag`, `not_path_quditSUM`,
    `not_path_quditSwap`, `not_path_quditToffoli`, `exists_path_quditCZ` in
    `FT/Noise/BiasedNoise/BiasPreservingNoGoQudit.lean`);
    (3) unrestricted all-distance cultivation non-Clifford gate lower bounds (`3d - 4` odd,
    `3d - 2` even, `3d - 3` multi-logical, and quantum Hamming bound:
    `FaultCriterion.card_gates_ge_rains_odd`, `card_gates_ge_rains_even`, `card_gates_ge_rains_all`,
    `card_gates_ge_rains_multiLogical`, `hamming_bound_gates` in `FT/Magic/FaultCriterion/TCountAll.lean`);
    (4) complete exact bi-entangling threshold dichotomy for every two-qubit Clifford gate
    `U : Clifford (Fin 2)` via `Sp(4, F₂)` 4-double-coset decomposition
    (`Clifford.BiEntanglingClifford.symplectic_fin2_decomp`, `clifford_fin2_decomp`,
    `noisyChoiOf_clifford_dichotomy`, `noisyChoiOf_mem_biEnt_of_nonEntangling`,
    `noisyChoiOf_mem_biEnt_iff_of_entangling`, `noisyChoiOf_cz_mem_biEnt_iff`,
    `noisyChoiOf_iSWAP_mem_biEnt_iff`, `noisyChoiOf_cnot10_mem_biEnt_iff` in
    `Clifford/NoisyGates/BiEntanglingClifford.lean`);
    (5) BCLLSU Lemma 2 & Theorem 1 exact depolarizing Clifford-mixture threshold
    `θ̂ = (6 - 2√2)/7` via an elementary 11-Clifford quaternion-Gram SOS decomposition, exact iff
    `Z`-rotation thresholds, the §5 bridge `θ̃ ≤ (3/4) θ̂`, and Reichardt's exact adversarial
    `T`-gate threshold `p_T = (2 - √2)/4` (`Clifford.WorstCaseNoise.thetaHat_eq`,
    `pHat_mem_depolAdmissible`, `isCliffordMixture_depolNoisy_of_ge_pHat`,
    `rzGate_depolNoisy_isCliffordMixture_iff`, `pDep_rzGate_eq`,
    `tGate_depolNoisy_isCliffordMixture_iff`, `pDep_T_eq`, `pU_le_three_fourths_pDep`,
    `thetaTilde_le_three_fourths_thetaHat`, `pU_T_eq` in
    `Clifford/NoisyGates/DepolarizingThreshold.lean`);
    and (6) general qudit (`d ≥ 2`, prime or composite, stabilizer or nonadditive) quantum MDS
    purity, closed-form enumerators, universal MDS/AME length bounds, exact closed-form `Sh_0`
    shadow bounds, dimension lower bounds for `AME(4, d)`/`AME(8, d)`/`AME(12, d)`, and complete
    qubit/qutrit AME shadow+LP classifications (`QCode.isQuditPure_of_mds`,
    `quditWeightCoeff_of_mds`, `quditDualWeightCoeff_of_mds`, `mds_bounds_of_two_le`,
    `card_le_sq_add_sub_one_of_mds`, `ame_even_bounds`, `ame_odd_bounds`,
    `quditShadowCoeff_zero_of_mds_pure`, `quditShadowCoeff_zero_of_ame_even`, `quditShadow_mds_two`,
    `three_le_dim_of_ame_four`, `four_le_dim_of_ame_eight`, `five_le_dim_of_ame_twelve`,
    `not_ame_nine_qubit`, `not_ame_eleven_qubit`, `qubit_ame_card_bounds`,
    `qutrit_ame_even_card_bounds` in `Quantum/Code/AME/QuantumMDSQudit.lean`);
    and the Cycle 24 milestones across 4 new modules (5,433 lines):
    (1) complete qubit AME existence classification `AME(n, 2) ↔ n ∈ {0, 1, 2, 3, 5, 6}` including
    Huber–Gühne–Siewert's `AME(7, 2)` nonexistence (`QCode.isPure_iff_isQuditPure`,
    `QCode.not_ame_seven_qubit`, `QCode.exists_qubit_ame_iff`, `QCode.exists_qubit_ame_isPure_iff`,
    and odd `AME(4, d)` MDS construction `QCode.exists_ame_four_of_odd` in
    `Quantum/Code/AME/QubitClassification.lean`);
    (2) general uniform-marginal characterization and tensor-product closure of pure 1D qudit
    codes, prime-power MDS `AME(4, q)`, kernel-checked real `AME(4, 6)` solving Euler's 36
    entangled officers problem in exact `ℤ[√2]` arithmetic (Pandya arXiv:2610.16673 / Rather et
    al. PRL 2022), `AME(4, d)` for every `d ≥ 3` with `d % 4 ≠ 2 ∨ 3 ∣ d`, and complete iff
    classification for `2 ≤ d ≤ 9` (`QCode.isQuditPure_span_singleton_iff_isUniformMarginal`,
    `QCode.exists_isQuditPure_mul`, `QCode.exists_ame_four_of_primePow`,
    `QCode.exists_ame_four_six`, `QCode.exists_ame_four_of_mod_four_ne_two_or_dvd_three`,
    `QCode.exists_ame_four_iff_of_le_nine` in `Quantum/Code/AME/QuditExistence.lean`);
    (3) Reichardt's multi-qubit stabilizer reduction `|ψ⟩⟨ψ| ∈ B_κ ↔ |ψ⟩⟨ψ| ∈ pureStab κ`,
    compactness of `pptOutputs κ` + uniform fidelity gaps, closing the multi-qubit target scope
    restriction in `BoundMagic/Main.lean` (`BoundMagic.isCompact_pptOutputs`,
    `BoundMagic.pureStab_amp_props`, `BoundMagic.pureProj_mem_boundSet_iff_pureStab`,
    `BoundMagic.exists_fidelity_gap_mem_boundSet`, `BoundMagic.bound_magic_all`,
    `BoundMagic.bound_magic_exact_all` in `Quantum/BoundMagic/MultiQubit.lean`);
    and (4) exact closed-form adversarial noise threshold
    `pU (rzGate θ) = 1 − cos²(π/8) / cos²(π/8 − θ/2) = sin(θ/2) sin(π/4 − θ/2) / cos²(π/8 − θ/2)`
    for every single-qubit `Z`-rotation `θ ∈ [0, π/2]`, Clifford invariance, quarter-turn
    periodicity, `pDep_rzGate_eq_halfPi`, global maximum `(2 − √2)/4` attained at `T`, and strict
    separation from `θ̃` (`Clifford.WorstCaseNoise.pU_clifford_left`, `pU_rzGate_eq`,
    `pU_rzGate_eq_sin`, `pU_rzGate_le_pU_T`, `sSup_pU_rzGate_eq`, `pU_rzGate_lt_thetaTilde`,
    `pDep_rzGate_eq_halfPi` in `Clifford/NoisyGates/AdversarialZRotation.lean`);
    and PR #316 (`Quantum/Code/Subsystem/` and `FT/Reliability/`, 192 modules): one-clean-qubit
    subsystem correction `[[256 d⁴, 1, 256 d⁴ − 2, ≥ d]]` (`Reliability.Majority.arbitrary_distance`)
    with `[[64, 1, 62, ≥ 2]]` (`Reliability.Majority.singleton_fails`) answering Klappenecker–Sarvepalli
    (quant-ph/0703213, §6(i)) negatively for non-Clifford subsystem codes, general subsystem converses
    (`Reliability.SubsystemDistance.one_clean_bound`, `Reliability.SubsystemDistance.fraction`),
    exact Kraus-count recovery into a prescribed target code (`OperatorQEC.canRestore_iff`),
    unitary-controlled quantum memories achieving `T_max(n)/n → 1/2` and width `(2 + o(1))T` beating
    passive Rains storage by every factor `< 3` (`Reliability.ExactMemory.LocalFaults.optimum_limit`,
    `width_limit`, `width_saving`), finite and asymptotic fresh-qubit reset schedule laws
    (`Reliability.ExactMemory.LocalFaults.Supply.duration_sqrt`, `spacing_limit`, `gain_limit`,
    `spacing_small_limit`, `gain_small_limit`), periodic exact-storage finite tests and minimum-cycle-mean
    fresh-qubit rates (`Reliability.ExactMemory.protects_finite_test`, `optimal_period`, `rigidity`,
    `minimum_positive_iff`), and matching exponential amplitude-damping storage bounds
    (`Reliability.Bath.damping_lifetime`, `damping_bit`, `damping_qubit`);
    and the Cycle 25 classical MOLS and qudit AME milestones across 5 new modules:
    (1) the full Bose–Shrikhande–Parker theorem (1960) on mutually orthogonal Latin squares for
    every `n ∉ {2, 6}` (`LatinSquares.HasMOLS.four_mul_add`,
    `LatinSquares.hasMOLS_two_of_linearCyclicStarter`, `LatinSquares.hasMOLS_two_of_ne_two_ne_six`
    in `Classical/Designs/BoseShrikhandeParker.lean`), completing the all-dimensions classification
    `AME(4, d) ↔ 3 ≤ d` for every `d ≥ 2` with zero exceptions in `ℕ` (`QCode.exists_ame_four_of_hasMOLS`,
    `QCode.exists_ame_four`, `QCode.exists_ame_four_iff` in `Quantum/Code/AME/QuditExistence.lean`);
    (2) unified finite-ring graph-state purity, complete all-dimensions classification of
    `AME(n, d)` for all `1 ≤ n ≤ 6` and `d ≥ 2`, and `AME(7, d)` for every `d ≥ 3` with
    `d % 4 ≠ 2` (`QCode.exists_isQuditPure_of_ringGraphState`, `QCode.exists_ame_le_six_iff`,
    `QCode.exists_ame_seven_of_mod_four_ne_two`,
    `QCode.exists_ame_seven_iff_of_eq_two_or_mod_four_ne_two` in `Quantum/Code/AME/QuditGraph.lean`);
    (3) classical MDS → pure qudit state bridge, extended Reed–Solomon `AME(n, q)` for every
    `n : ℕ` and prime power `q ≥ n - 1`, and MacNeish composite existence
    (`QCode.exists_isQuditPure_of_classicalMDS`, `QCode.exists_ame_of_primePow_ge`,
    `QCode.exists_ame_of_primePow_factors_ge`, `QCode.exists_ame_ge` in
    `Quantum/Code/AME/QuditMDS.lean`);
    (4) exact closed-form first higher-weight shadow coefficient `Sh_1` for every odd-party
    `AME(2δ + 1, d)` at arbitrary `d ≥ 2`, universal odd-length dimension lower bounds for
    `n = 9, 13, 17, 21, 25, 29, 33, 37`, and full qutrit and ququart LP+shadow classifications
    (`QCode.quditShadowCoeff_one_of_ame_odd`, `QCode.ame_odd_shadow_one_nonneg`,
    `QCode.three_le_dim_of_ame_nine`, `QCode.four_le_dim_of_ame_thirteen`,
    `QCode.qutrit_ame_card_bounds`, `QCode.ququart_ame_card_bounds` in
    `Quantum/Code/AME/QuditShadow.lean`);
    and (5) self-dual qudit stabilizer purity, stabilizer puncturing, quadratic-extension Hermitian
    unitary MDS bridge, explicit `AME(10, 3)`, `AME(9, 3)`, `AME(8, 5)`, `AME(10, 5)`, `AME(9, 5)`,
    `AME(10, 7)`, and `AME(9, 7)`, the complete `1 ≤ n ≤ 10` qutrit classification
    `AME(n, 3) ↔ n ≠ 8`, `AME(8, d)` for every `d` with prime-power factors `≥ 5`, and
    `AME(9, d)` and `AME(10, d)` for every odd `d ≥ 3` (`QuditStabCode.exists_isQuditPure_of_selfDualSymp`,
    `QuditStabCode.exists_selfDualSymp_pred`, `QCode.exists_ame_ten_qutrit`,
    `QCode.exists_ame_nine_qutrit`, `QCode.exists_ame_qutrit_le_ten_iff`,
    `QCode.exists_ame_eight_ququint`, `QCode.exists_ame_eight_of_primePow_factors_ge_five`,
    `QCode.exists_ame_nine_of_odd`, `QCode.exists_ame_ten_of_odd` in
    `Quantum/Code/AME/QuditStab.lean`);
    and the Cycle 26 milestones (PR #317 `redundant.lean` workflow + 54 redundant declarations
    cleaned across 54 files + 2 new modules `Classical/Designs/Tarry.lean` and
    `Quantum/Code/AME/QuditStabEven.lean`):
    (1) **Tarry's theorem (1900)** `¬ LatinSquares.HasMOLS 6 2` (`LatinSquares.not_hasMOLS_six_two`),
    the **complete classification of pairs of mutually orthogonal Latin squares**
    `HasMOLS n 2 ↔ n ≠ 2 ∧ n ≠ 6` (`LatinSquares.hasMOLS_two_iff`, combining Euler 1782, Tarry
    1900, and Bose–Shrikhande–Parker 1960 via symmetry reduction to the two order-6 derangement
    classes and kernel-checked `decide +kernel` exact-cover refutation certificates in
    `Classical/Designs/Tarry.lean`), and the **sharp classical-vs-quantum separation for Euler's 36
    officers** (`QCode.not_hasMOLS_six_and_exists_ame_four_six` in
    `Quantum/Code/AME/QuditExistence.lean`);
    (2) Steane-paired **`AME(7, 2q)` for every odd `q ≥ 3`** including **`AME(7, 6)`**
    (`QCode.exists_ame_seven_two_mul_of_odd`), completing the **all-dimensions classification of
    `AME(7, d) ↔ 3 ≤ d`** (`QCode.exists_ame_seven`, `QCode.exists_ame_seven_iff`) and the
    **complete all-dimensions classification of `AME(n, d)` for every `1 ≤ n ≤ 7` and every
    `d ≥ 2`** (`QCode.exists_ame_le_seven_iff` in `Quantum/Code/AME/QuditGraph.lean`);
    and (3) even-characteristic self-dual `GF(2^m)` stabilizer purity, puncturing, and
    Artin–Schreier Hermitian-unitary MDS bridge (`EvenFieldStabCode.exists_isQuditPure_of_selfDualSympF`,
    `EvenFieldStabCode.exists_selfDualSympF_pred`,
    `QuditStabAME.exists_selfDualSympF_of_artinSchreierMDS`), giving explicit **`AME(10, 4)`**,
    **`AME(9, 4)`**, and **`AME(10, 8)`** and extending **`AME(9, d)` and `AME(10, d)` to every
    `d ≥ 3` with `d % 4 ≠ 2`** (`QCode.exists_ame_ten_ququart`, `QCode.exists_ame_nine_ququart`,
    `QCode.exists_ame_ten_quooct`, `QCode.exists_ame_nine_of_mod_four_ne_two`,
    `QCode.exists_ame_ten_of_mod_four_ne_two` in `Quantum/Code/AME/QuditStabEven.lean`));
    and **Cycle 27** (`Quantum/BoundMagic/EveryN.lean` and `Quantum/Code/AME/QuditStabHigher.lean`,
    with regression tests `tests/BoundMagic.lean` and `tests/QuditAMEClassification.lean`):
    (1) **all-`n ≥ 3` multi-qubit bound magic (odd and even `n`)** removing the odd-`n` parity
    restriction from `BoundMagic/Main.lean` and `BoundMagic/MultiQubit.lean` via qubit-relabeling
    invariance (`BoundMagic.IsClifford.relabel`, `relabel_mem_pureStab`, `relabel_mem_stabSet`)
    and Gaussian-integer `|0⟩`-projection non-stabilizer preservation of `ρ_B^{(m)} ⊗ |0⟩⟨0|`
    (`BoundMagic.tensorOp_rhoB_zeroState_not_mem_stabSet`, `BoundMagic.rhoBAll`,
    `BoundMagic.rhoBAll_mem_boundSet`, `BoundMagic.rhoBAll_not_mem_stabSet`,
    `BoundMagic.bound_magic_every_n`, `BoundMagic.bound_magic_exact_every_n`); and
    (2) **fraction-free kernel-sound Gaussian elimination** (`QuditStabAME.gaussColRank`,
    `gaussColRank_sound`, `allSubmatrixGaussInv`), **symmetric circulant graph-state AME criterion**
    (`QuditStabAME.exists_selfDualSympF_of_symmCircGraph`), **odd-prime-power stabilizer purity**
    (`FieldStabCode.exists_isQuditPure_of_selfDualSympF`), and **general quadratic-extension &
    Artin–Schreier Hermitian-unitary MDS bridges** (`QuditStabAME.QuadExtF`,
    `exists_selfDualSympF_of_quadExtFMDS`, `exists_selfDualSympF_of_artinSchreierGaussMDS`),
    yielding kernel-verified **`AME(11, 4)`** (`QCode.exists_ame_eleven_ququart`), **`AME(12, 5)`**
    / **`AME(11, 5)`** (`QCode.exists_ame_twelve_ququint`, `exists_ame_eleven_ququint`),
    **`AME(12, 7)`** / **`AME(11, 7)`** (`QCode.exists_ame_twelve_qusept`,
    `exists_ame_eleven_qusept`), **`AME(12, 8)`** / **`AME(11, 8)`**
    (`QCode.exists_ame_twelve_quooct`, `exists_ame_eleven_quooct`), and **`AME(12, 9)`** /
    **`AME(11, 9)`** (`QCode.exists_ame_twelve_qunine`, `exists_ame_eleven_qunine`), the
    **complete prime-power classifications** **`AME(9, q) ↔ 3 ≤ q`**, **`AME(10, q) ↔ 3 ≤ q`**,
    and **`AME(12, q) ↔ 5 ≤ q`** (`QCode.exists_ame_nine_primePow_iff`,
    `exists_ame_ten_primePow_iff`, `exists_ame_twelve_primePow_iff`), **`AME(12, d)`** for every
    `d ≥ 1` with prime-power factors `≥ 5` (`QCode.exists_ame_twelve_of_primePow_factors_ge_five`),
    and **`AME(11, d)`** for every `d ≥ 1` with prime-power factors `≥ 4` and every prime power
    `q ≥ 4` (`QCode.exists_ame_eleven_of_primePow_factors_ge_four`,
    `exists_ame_eleven_of_primePow_ge_four`);
    and **Cycle 28** (`Quantum/Code/AME/QuditPairing.lean` and
    `Quantum/Code/AME/QuditStabFourteen.lean`, extending `tests/QuditAMEClassification.lean`):
    (1) **multi-dimensional uniform-marginal calculus and general tensor-product closure**
    (`QCode.isQuditPure_range_iff_isUniformMarginalIso`, `QCode.exists_isQuditPure_mul_general`),
    **universal AME-to-MDS puncturing** (`QCode.exists_pure_pred_of_ame_even`,
    `exists_ame_pred_of_ame_even`: every `AME(2δ + 2, d)` punctures to a pure
    `((2δ + 1, d, δ + 1))_d` quantum MDS code and `AME(2δ + 1, d)` for arbitrary `d ≥ 1`,
    stabilizer or nonadditive), **universal nested-RS pure quantum MDS codes**
    `((n, d^{n - 2δ}, δ + 1))_d` (`QCode.exists_pure_quantumMDS_of_primePow_ge`,
    `exists_pure_quantumMDS_of_primePow_factors_ge`), and **universal pure-code pairing**
    (`QCode.exists_ame_mul_of_weightCoeff_zero_and_pure`, Huber–Grassl 2020 Prop. 21) combining
    `[[11, 1, 5]]₂` (`Zoo.Dodecacode1115.code`, with `A₁ = … = A₅ = 0` via Rains Thm. 15) and
    `((11, q, 6))_q` to prove **`AME(11, 2q)` for every `q` with prime-power factors `≥ 5`**
    (`AME(11, 10)`, `AME(11, 14)`, `AME(11, 18)`, ...) and **`AME(11, d)` for every `d ≥ 4` whose
    odd prime-power factors are `≥ 5`** (`QCode.exists_ame_eleven_two_mul_of_primePow_factors_ge_five`,
    `exists_ame_eleven_of_odd_primePow_factors_ge_five`); and
    (2) **unitary complementary-minor `7 × 7` circulant MDS verification**
    (`QuditStabAME.circ7_weight_ge_eight_of_unitary_halfDet`,
    `exists_selfDualSympF_fourteen_of_quadExtFCircUnitMDS`,
    `exists_selfDualSympF_fourteen_of_artinSchreierCircUnitMDS`) yielding kernel-verified
    **`AME(14, 5)`**, **`AME(14, 7)`**, **`AME(14, 8)`**, **`AME(14, 9)`**, **`AME(14, 11)`**,
    **`AME(13, 5/7/8/9/11)`**, **`AME(14, d)` / `AME(13, d)` / `((13, d, 7))_d` for every `d ≥ 1`
    with prime-power factors `≥ 5`** (`QCode.exists_ame_fourteen_of_primePow_factors_ge_five`,
    `exists_ame_thirteen_of_primePow_factors_ge_five`,
    `exists_pure_quantumMDS_thirteen_of_primePow_factors_ge_five`), and higher-length shadow Sh₀
    dimension lower bounds **`AME(16, d) ⇒ 5 ≤ d`** and **`AME(20, d) ⇒ 5 ≤ d`**
    (`QCode.five_le_dim_of_ame_sixteen`, `five_le_dim_of_ame_twenty`);
    and **Cycle 29/30** (on top of merged PR `#318` `refactor/one-proof-each`, `8,018` reachable
    modules): deduplicated the three Cycle 28 helper pairs flagged by PR `#318`
    (`sum_phaseChar_dotProduct_eq_zero`, `exists_ame_cast`, and inlined `*_aux` lemmas), fixed
    trailing whitespace and `docs/architecture.md` module-count drift, formalized a 7-generator
    cyclic `[[9, 2]]₂` stabilizer pairing proving **`AME(9, 2q)` for every `q ≥ 4` with
    `q % 4 ≠ 2`** (`QCode.exists_ame_nine_two_mul`) and **nearly complete all-`d` `AME(9, d)`
    for every positive integer `d ≠ 2, 6`** (`QCode.exists_ame_nine_of_ne_two_ne_six`), and
    completed the **`d = 5` ququint LP+shadow classification** (`QCode.ququint_ame_card_bounds`,
    `QCode.six_le_dim_of_ame_twentyEight`..`six_le_dim_of_ame_fortyEight`) and unified Scott
    bounds (`QCode.ame_even_card_le_of_dim`, `QCode.ame_card_le_of_dim`);
    and **Cycle 31** (`8,020` reachable modules, `Quantum/BoundMagicQudit/DiscreteWigner.lean`,
    `Quantum/BoundMagicQudit/CompositeOdd.lean`, and `tests/BoundMagicQudit.lean`): proved the
    sharp `1 / d^n` PPT Weyl channel weight bound (`BoundMagicQudit.IsPPTWeyl.le_inv_pow`), Gross's
    (2006) Clifford covariance and **full iff discrete Hudson theorem**
    (`BoundMagicQudit.phasePoint_conj_clifford`, `wigner_nonneg_of_mem_stabSet`,
    `pureProj_mem_pureStab_iff_wigner_nonneg`), **complete forward VFGE Theorem 2** with explicit
    quantitative fidelity ceiling (`Reach.wigner_nonneg`, `Reach.re_fidelity_le_of_wigner_neg`,
    `Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg`,
    `Reach.exact_not_distillable_of_wigner_nonneg`), the **universal qutrit Wigner-positivity
    barrier `B_n^{(3)} ⊆ W_+^{(3, n)}`** (`wigner_nonneg_of_mem_boundSet_three`,
    `wigner_nonneg_of_reach_three`), the **sharp odd-dimension Wigner-negativity dichotomy**
    `↔ 5 ≤ d` (`exists_wigner_neg_mem_boundSet_iff`), **single-qutrit and all-`n` Wigner-positive
    qutrit bound magic `STAB_n^{(3)} ⊊ B_n^{(3)} ⊆ W_+^{(3, n)}`**
    (`partialTrace_mem_stabSet_unit`, `stabSet_ssubset_boundSet_qutrit`,
    `stabSet_ssubset_boundSet_qutrit_all`, `qutrit_bound_magic_every_n`,
    `qutrit_bound_magic_exact_every_n`), **unified strict inclusion `STAB_n^{(d)} ⊊ B_n^{(d)}`**
    for every odd `d ≥ 3` and every `n ≥ 1` (`stabSet_ssubset_boundSet_odd_all`), the
    **composite odd-dimensional exact squarefree dichotomies** (`wigner_nonneg_of_pureProj_mem_boundSet`,
    `exists_wigner_nonneg_mem_boundSet_not_pureStab_of_not_squarefree`,
    `pureProj_mem_pureStab_iff_wigner_nonneg_of_squarefree`,
    `pureProj_mem_boundSet_iff_pureStab_of_squarefree`,
    `discrete_hudson_pureStab_iff_squarefree`,
    `pureProj_mem_boundSet_iff_pureStab_iff_squarefree`,
    `Reach.exists_fidelity_gap_of_not_pureStab_of_wigner_nonneg_of_squarefree`,
    `Reach.exact_not_distillable_of_wigner_nonneg_of_squarefree`), and **Choi compactness + full
    multi-qudit VFGE converse for every squarefree odd `d ≥ 5`** (`isCompact_pptOutputs`,
    `exists_fidelity_gap_of_pureProj_not_mem_boundSet`,
    `exists_fidelity_gap_mem_boundSet_of_squarefree`,
    `Reach.exists_fidelity_gap_of_not_pureStab_of_squarefree`,
    `wigner_negative_not_distillable_squarefree_all`,
    `wigner_negative_exact_not_distillable_squarefree_all`), and the **all-odd-`d` pure-state
    characterization of `B_n^{(d)}` & Wigner-negative multi-qudit VFGE converse**
    (`wigner_nonneg_iff_exists_lagrangian_stabilizers`, `pureProj_mem_boundSet_iff_wigner_nonneg`,
    `exists_fidelity_gap_of_wigner_neg_mem_boundSet`,
    `wigner_negative_not_distillable_of_wigner_neg_all`,
    `wigner_negative_exact_not_distillable_of_wigner_neg_all`, holding for every odd `d ≥ 1` /
    `d ≥ 5` with no primeness or squarefreeness hypothesis);
    and **Cycle 32** (`8,032` reachable modules, `Stabilizer/GroupAlgebra/Tricycle/Principal.lean`,
    `Stabilizer/GroupAlgebra/Tricycle/DistributivityExact.lean`, `Stabilizer/GroupAlgebra/Tricycle/CharTwo.lean`, and
    `tests/Tricycle.lean`): extended Menon et al. (arXiv:2508.10714v2) Theorem `thm::dzdx`
    (`d_Z ≤ d_X`), `d = d_Z`, exact logical dimension `k = 3 · dim(ker A ∩ ker B ∩ ker C)`, and
    metacheck homology dimension `dim(ker H_meta) = dim(im H_Z) + k` from odd-order semisimple
    groups to **every principal-ideal triple `(a, b, c)`** (`Tricycle.IsPrincipalTriple`,
    `Tricycle.mem_im_hXTranspose_of_all_zOfX_mem_im_hZTranspose`,
    `Tricycle.koszul_im_hZTranspose_iff_of_isPrincipalTriple`,
    `Tricycle.exists_zLogical_of_xLogical_of_isPrincipalTriple`,
    `Tricycle.zDistance_le_xDistance_of_isPrincipalTriple`,
    `Tricycle.numLogical_groupCode_of_isPrincipalTriple`,
    `Tricycle.finrank_ker_hMeta_of_isPrincipalTriple`) and unconditionally via the 2-primary +
    Maschke + Artinian chain-ring decomposition
    (`Tricycle.prop_addMonoidAlgebra_of_twoTorsion_le_two`,
    `Tricycle.prop_addMonoidAlgebra_charTwo_of_twoTorsion_le_two`) to **every finite abelian group
    with cyclic Sylow 2-subgroup `|G[2]| ≤ 2`** (including all even- and odd-order cyclic groups
    `ℤ_n`: `Tricycle.isPrincipalIdealRing_addMonoidAlgebra_of_twoTorsion_le_two`,
    `Tricycle.zDistance_le_xDistance_of_twoTorsion_le_two`,
    `Tricycle.zDistance_le_xDistance_of_isAddCyclic`, `Tricycle.zDistance_le_xDistance_zmod`,
    `Tricycle.distance_toStabCode_eq_zDistance_of_twoTorsion_le_two`,
    `Tricycle.numLogical_groupCode_of_twoTorsion_le_two`,
    `Tricycle.finrank_ker_hMeta_of_twoTorsion_le_two`); proved Smith normal form diagonalization
    and Menon et al.'s distributivity lemma over every commutative chain ring
    (`Tricycle.IsChainRing`, `Tricycle.exists_diagonal_of_isChainRing`,
    `Tricycle.ker_inf_sup_eq_of_isChainRing`,
    `Tricycle.isChainRing_addMonoidAlgebra_of_charTwo_field_twoPower_cyclic`,
    `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_of_twoTorsion_le_two`,
    `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_zmod`); completed the **exact 4-way algebraic
    classification across all finite abelian groups `G` and every characteristic-2 field `K`
    (including all `𝔽_{2^k}`)**: `|G[2]| ≤ 2` `↔` `IsPrincipalIdealRing K[G]` `↔`
    `HasTricycleDistributivity K[G]` (`↔` universal direct `zOfX` `X`-to-`Z` reduction over `𝔽₂`,
    `Tricycle.isPrincipalIdealRing_addMonoidAlgebra_iff_twoTorsion_le_two`,
    `Tricycle.exists_zOfX_nontrivial_iff_twoTorsion_le_two`,
    `Tricycle.Counterexample.not_ker_inf_sup_eq_of_two_lt_twoTorsion`,
    `Tricycle.distributivity_addMonoidAlgebra_iff_twoTorsion_le_two`,
    `Tricycle.distributivity_addMonoidAlgebra_iff_isPrincipalIdealRing`,
    `Tricycle.isPrincipalIdealRing_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two`,
    `Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_twoTorsion_le_two`,
    `Tricycle.distributivity_addMonoidAlgebra_charTwo_iff_isPrincipalIdealRing`), rigorously
    establishing `ℤ₂ × ℤ₂` as the smallest failing intersection subgroup; proved universal
    unit-block and 2-group odd-`d_X` reductions (`Tricycle.isPrincipalTriple_of_ker_hZ_isUnit`,
    `Tricycle.two_le_xDistance_of_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_xDistance_of_xDistance_eq_one`,
    `Tricycle.even_hammingNorm_of_twoGroup_of_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_xDistance_of_twoGroup_of_xDistance_odd`) and **unconditional `d_Z ≤ d_X`
    and `d = d_Z` on `ℤ₂ × ℤ₂` and every finite abelian group of order `≤ 7`**
    (`Tricycle.zDistance_le_two_of_not_isPrincipalTriple_v4`, `Tricycle.zDistance_le_xDistance_v4`,
    `Tricycle.zDistance_le_xDistance_of_card_le_seven`,
    `Tricycle.distance_toStabCode_eq_zDistance_of_card_le_seven`), bypassing both the false
    distributivity lemma and the failing `zOfX` map; proved via 2-periodic cyclic-subgroup
    annihilators (`Tricycle.mem_im_hXTranspose_single_of_periodic_ann`,
    `Tricycle.exists_zLogical_of_single_block_weight_two`) **unconditional `d_X ≤ 2 ⇒ d_Z ≤ d_X`
    across ALL finite abelian groups `G`** (`Tricycle.zDistance_le_xDistance_of_xDistance_le_two`,
    `Tricycle.three_le_xDistance_of_xDistance_lt_zDistance`) and **unconditional `d_X ≤ 3 ⇒
    d_Z ≤ d_X` on ALL finite abelian 2-groups `G`**
    (`Tricycle.zDistance_le_xDistance_of_twoGroup_of_xDistance_le_three`,
    `Tricycle.four_le_xDistance_of_twoGroup_of_xDistance_lt_zDistance`, forcing even `d_X ≥ 4`
    for any hypothetical 2-group counterexample); refuted `d_Z ≤ d_X` for general
    commuting-matrix tricycle codes via a `12`-qubit nilpotent code with `d_X = 1 < 2 = d_Z`
    (`Tricycle.Counterexample.commutingCode4_xDistance`,
    `Tricycle.Counterexample.commutingCode4_zDistance`,
    `Tricycle.Counterexample.commuting_not_zDistance_le_xDistance`); and refuted universal
    `k = 3 · dim(ker A ∩ ker B ∩ ker C)` outside the principal-ideal regime via a `24`-qubit `ℤ₂³`
    code with `dim(commonKer) = 4` and `k = 14 ≠ 12`
    (`Tricycle.Counterexample.nonprincipal_numLogical_ne_three_mul_commonKer`);
    and **Cycle 33** (`8,035` reachable modules, PR #320 merged,
    `Stabilizer/GroupAlgebra/Tricycle/OrderEight.lean`, `Stabilizer/GroupAlgebra/Tricycle/WeightThree.lean`,
    `Stabilizer/GroupAlgebra/Tricycle/Quotient.lean`, and expanded `tests/Tricycle.lean`): advanced Menon et al.
    (arXiv:2508.10714v2) Theorem `thm::dzdx` (`d_Z ≤ d_X` and `d = d_Z`) well into the
    non-principal-ideal regime (`|G[2]| > 2`) via ten new results: (1) universal 2-group socle
    and local-ring Koszul criterion (`Tricycle.socleAlg_mem_ideal_of_ne_zero`,
    `Tricycle.exists_two_ne_zero_ne_socle_of_not_isPrincipalTriple`,
    `Tricycle.isPrincipalTriple_of_two_mem_im_hZTranspose_twoGroup`); (2) universal half-order
    `Z`-distance bound `d_Z ≤ |G| / 2` for every non-principal triple on every elementary abelian
    2-group `ℤ₂^m` (`Tricycle.zDistance_le_half_card_of_elemTwoGroup_of_not_isPrincipalTriple`),
    yielding unconditional `d_Z ≤ d_X` and `d = d_Z` on `ℤ₂³` (`24` qubits, the exact group where
    `k = 3 · dim(commonKer)` fails: `Tricycle.zDistance_le_xDistance_of_elemTwoGroup_of_card_le_eight`,
    `Tricycle.zDistance_le_xDistance_z2Cube`, `Tricycle.distance_toStabCode_eq_zDistance_z2Cube`);
    (3) unconditional `d_Z ≤ 4`, `d_Z ≤ d_X`, and `d = d_Z` on `ℤ₂ × ℤ₄` (`24` qubits) via the
    chain-ring quotient `𝔽₂[ℤ₂ × ℤ₄] → 𝔽₂[ℤ₄]` (`Tricycle.hammingNorm_cube_z2z4`,
    `Tricycle.not_mem_im_hZTranspose_cube_z2z4`,
    `Tricycle.zDistance_le_four_of_not_isPrincipalTriple_z2z4`,
    `Tricycle.zDistance_le_xDistance_z2z4`, `Tricycle.distance_toStabCode_eq_zDistance_z2z4`);
    (4) unconditional `d_Z ≤ d_X` and `d = d_Z` for **every finite abelian group of order `≤ 11`**
    (`Tricycle.zDistance_le_xDistance_of_card_le_eleven`,
    `Tricycle.distance_toStabCode_eq_zDistance_of_card_le_eleven`), pushing the smallest possible
    open order to `|G| = 12` (`ℤ₂ × ℤ₂ × ℤ₃`, and `|G| = 16` among 2-groups); (5) 2-generated
    finite abelian 2-group normal form `ZMod (2^a) × ZMod (2^b) ≃+ H`
    (`Tricycle.exists_addEquiv_zmod_prod_of_twoGen_twoGroup`) and universal 3-term 2-periodic
    annihilators in `K[G₂]` over every characteristic-2 field `K` via formal Weierstrass
    preparation in the `{U^i V^j}` basis (`Tricycle.exists_periodic_ann_threeTerm_twoGroup`);
    (6) universal single-block weight-3 `zOfX` theorem and **unconditional `d_X ≤ 3 ⇒ d_Z ≤ d_X`
    and `d = d_Z` across EVERY finite abelian group `G`** (removing the 2-group restriction
    completely: `Tricycle.HasSingleBlockReduction`,
    `Tricycle.mem_im_hXTranspose_single_weight_three`,
    `Tricycle.exists_zLogical_of_single_block_weight_three`,
    `Tricycle.zDistance_le_xDistance_of_xDistance_le_three`,
    `Tricycle.distance_toStabCode_eq_zDistance_of_xDistance_le_three`, forcing `4 ≤ d_X` for any
    hypothetical abelian counterexample: `Tricycle.four_le_xDistance_of_xDistance_lt_zDistance`);
    (7) universal odd-`d_X` reduction for even-weight triples across all finite abelian
    groups `G` (`Tricycle.zDistance_le_xDistance_of_aug_eq_zero_of_xDistance_odd`);
    (8) universal quotient `Z`-logical criterion under any characteristic-2 ring homomorphism
    (`Tricycle.not_mem_im_hZTranspose_of_ringHom_dvd`, `Tricycle.zDistance_le_of_ringHom_dvd`,
    `Tricycle.zDistance_le_of_ringHom_dvd_one`, `Tricycle.zDistance_le_of_ringHom_dvd_two`);
    (9) **universal half-order `Z`-distance bound `d_Z ≤ |G| / 2` across the entire infinite
    family `E × C` (`ℤ₂^m × ℤ_{2^k}`)** (`Tricycle.zDistance_le_half_card_of_elemProdCyclic_of_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_half_card_of_elemTwoGroup_prod_zmodTwoPow`,
    `Tricycle.zDistance_le_half_card_of_zmodTwo_prod_zmodTwoPow`); and
    (10) universal odd-factor quotient lifting `d_Z(G₁ × G₂) ≤ |G₂| · d_Z(G₁)` and
    `d_X(G₁ × G₂) ≤ |G₂| · d_X(G₁)` (`Tricycle.projOdd`,
    `Tricycle.zDistance_le_card_mul_zDistance_projOdd`,
    `Tricycle.xDistance_le_card_mul_xDistance_projOdd`,
    `Tricycle.zDistance_le_half_card_of_elemProdCyclic_prod_odd_of_proj_not_isPrincipalTriple`);
    and **Cycle 34** (`8,037` reachable modules, `Stabilizer/GroupAlgebra/Tricycle/OrderTwelve.lean`,
    `Stabilizer/GroupAlgebra/Tricycle/TwoGen.lean`, expanded `tests/Tricycle.lean`): (1) resolved Menon et al.
    (arXiv:2508.10714v2) Theorem `thm::dzdx` (`d_Z ≤ d_X` and `d = d_Z`) unconditionally on
    `V₄ × ℤ₃ ≅ ℤ₂ × ℤ₂ × ℤ₃` (`36` qubits) and across **every finite abelian group of order
    `≤ 15`** via the semisimple splitting `𝔽₂[V₄ × ℤ₃] ≃+* 𝔽₂[V₄] × 𝔽₄[V₄]`
    (`Tricycle.zDistance_le_xDistance_v4z3`, `Tricycle.distance_toStabCode_eq_zDistance_v4z3`,
    `Tricycle.zDistance_le_xDistance_z2_z2_z3`,
    `Tricycle.distance_toStabCode_eq_zDistance_z2_z2_z3`,
    `Tricycle.zDistance_le_xDistance_of_card_le_fifteen`,
    `Tricycle.distance_toStabCode_eq_zDistance_of_card_le_fifteen`), pushing the smallest possible
    open abelian group order from `|G| = 12` to `|G| = 16`
    (`Tricycle.sixteen_le_card_of_xDistance_lt_zDistance`); and (2) proved Exact
    Annihilator-Quotient Duality (`Tricycle.exists_ann_mul_ne_zero_of_not_dvd`), Universal
    Single-Block Trimming and 2-Generated Ideal Half-Order Bounds across every finite abelian
    2-group (`Tricycle.zDistance_le_half_card_of_exists_single_block_twoGroup`,
    `Tricycle.zDistance_le_half_card_of_mem_ideal_two_twoGroup`), and the Newton-Weight Valuation
    Theorem on `𝔽₂[ℤ_{2^r} × ℤ_{2^s}]`, yielding universal non-principal **`d_Z ≤ |G| / 2`**
    across **every `ℤ_{2^r} × ℤ_{2^s}`**, **every 2-generated finite abelian 2-group** (including
    `d_Z ≤ 8` on `ℤ₄ × ℤ₄`, `48` qubits, and odd-factor lifting), and **every finite abelian
    2-group of order `≤ 16`** (`Tricycle.zDistance_eq_of_addEquiv`,
    `Tricycle.zDistance_le_half_card_zmodTwoPow_prod`,
    `Tricycle.zDistance_le_half_card_of_twoGen_twoGroup_of_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_eight_z4_prod_z4_of_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_half_card_of_twoGen_twoGroup_prod_odd_of_proj_not_isPrincipalTriple`,
    `Tricycle.zDistance_le_half_card_of_twoGroup_card_le_sixteen_of_not_isPrincipalTriple`);
    and **Cycle 35** (`8,045` reachable modules, `FT/Threshold/Reduction/DeltaReduction.lean`,
    `FT/Threshold/Reduction/PeierlsDeltaReduction.lean`, `ForMathlib/Combinatorics/Walks/SitePercolation.lean`,
    `FT/Counting/Percolation/KovalevPryadkoPercolation.lean`, `FT/Counting/Percolation/KovalevPryadkoTheorem2.lean`,
    `FT/Counting/Percolation/DumerKovalevPryadko.lean`, `FT/Counting/Percolation/StabKovalevPryadko.lean`,
    `FT/Counting/Peierls/StabPeierlsAndDKP.lean`, `tests/DeltaReduction.lean`,
    `tests/SitePercolation.lean`): (1) formalized the
    entire Tamiya–Koashi–Yamasaki (arXiv:2411.03683v2, Appendix A, Definitions 12–13 and
    Lemmas 14–17) partial circuit `δ`-reducibility calculus (closing open unit U16 CO-DELTA and
    rows T6–T10 in `docs/coverage/constant_overhead.md`), including incomplete circuits and
    composition (`IncompleteCircuit`, `NoisyCircuit.toIncompleteCircuit`,
    `IncompleteCircuit.compose`), circuit `δ`-reducibility with binary failure flag
    (`DeltaReduction`, `DeltaReduces`), the unconditional transitive rule (`δ₁ + δ₂`) and
    `L`-step finite chaining (`DeltaReduction.trans`, `DeltaReduces.trans`, `DeltaReduces.chain`),
    the correlated-noise extension rule (right, left, and parallel under arbitrarily correlated
    joint local stochastic noise on `Loc ⊕ Loc₀` via conditioned-and-padded marginals
    `condPadWeight`: `DeltaReduction.extend_of_sim`, `DeltaReduction.extend`,
    `DeltaReduction.extend_left`, `DeltaReduction.parallel`, `DeltaReduces.extend`,
    `DeltaReduces.extend_left`, `DeltaReduces.parallel`), witness, two-rate partitioned, and
    binomial-threshold reducibility criteria (`DeltaReduction.ofWitness`,
    `DeltaReduction.ofPartition`, `DeltaReduction.ofThreshold`), rectangle reducibility
    (`RectangleReduction`, `RectangleReduction.deltaReduces`,
    `RectangleReduction.deltaReduces_twoRate`, `RectangleReduction.deltaReduces_threshold`,
    `RectangleReduction.extend_deltaReduces`), and the exact `δ = 0` equivalence with
    Gottesman's `LevelReduction`/`LevelReduces` plus closed-circuit statistical-distance bounds
    (`LevelReduction.toDeltaReduces`, `DeltaReduces.toLevelReduces`,
    `DeltaReduces.statDist_out_ideal_le`, `DeltaReduces.chain_statDist_out_ideal_le`); (2) built
    three downstream bridges in `FT/Threshold/Reduction/PeierlsDeltaReduction.lean`: simultaneous
    `N`-block correlated partial reduction (`IncompleteCircuit.piCompose`,
    `DeltaReduction.piReduce`, `DeltaReduces.piReduce`, `DeltaReduces.piReduce_extend`),
    unconditional Peierls cluster-halving / minimum-weight `δ`-reduction (U12 → U16, removing
    both the `(1 - ε)⁻¹` conditioning blowup and the single-block isolation restriction of
    `docs/paper-gaps/gottesman14_theorem3_residual.tex`, collapsing to `2 e √p` for
    `2 e Δ √p ≤ 1 / 2` and `≤ p₀ / 3` for `p ≤ (p₀ / (6 e))²`, with arbitrary correlated
    contextual extension, `N`-block simultaneous reduction, and correlated two-sector
    `(r, c)`-LDPC CSS composition: `Decoder.peierlsFailRate`, `Decoder.peierlsResRate`,
    `Decoder.peierlsResRate_eq_two_exp_sqrt`, `Decoder.peierlsResRate_le_div_three`,
    `Decoder.IsClusterHalving.toDeltaReduction`, `deltaReduces_two_exp_sqrt`,
    `deltaReduces_div_three`, `extend_deltaReduces`, `piReduce_deltaReduces`,
    `CSSCode.xResidual_extend_deltaReduces`, `CSSCode.zResidual_extend_deltaReduces`,
    `CSSCode.xzResidual_deltaReduces`), and level-dependent `r = t + 1 ≥ 2` `δ`-reducible
    concatenation chains (`DeltaReduces.chain_levelRatePow`,
    `DeltaReduces.chain_two_rpow_mul_pow`, `DeltaReduces.chain_two_rpow_mul_pow_extend`,
    `DeltaReduces.statDist_out_ideal_le_levelRatePow`,
    `DeltaReduces.statDist_out_ideal_le_two_rpow_mul_pow`,
    `DeltaReduces.exists_threshold_of_summable_log_pow`, `DeltaReduces.chain_piReduce`); (3)
    proved sharp site-percolation cluster tails up to `p < (z - 1)⁻¹` for every finite graph of
    maximum degree `≤ z` (`z ≥ 2`) in pure Mathlib (`ForMathlib/Combinatorics/Walks/SitePercolation.lean`:
    `SimpleGraph.sitePercRate`, `SimpleGraph.sitePercRate_lt_one`,
    `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_of_mul_ge_one`,
    `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_sitePercRate`,
    `SimpleGraph.prob_exists_connectedFinset_subset_le_sitePercRate`,
    `SimpleGraph.prob_exists_connectedFinset_mem_subset_le_degTwo`,
    `SimpleGraph.exists_sitePerc_lt_one_of_lt_inv_pred`) and applied them in
    `FT/Counting/Percolation/KovalevPryadkoPercolation.lean` to upgrade Kovalev–Pryadko (arXiv:1208.2317v2)
    Lemma 2 and Theorem 1 (rows K2 and K3 in `docs/coverage/constant_overhead.md`) from the
    Peierls constant to the exact sharp `(z - 1)⁻¹` threshold
    (`ErasureDecoder.IsClusterHalving.prob_logicalFail_iid_le_sitePercRate`,
    `ErasureDecoder.IsMinWeight.prob_logicalFail_iid_le_sitePercRate`,
    `CSSCode.prob_xErasureLogicalFail_iid_le_of_ldpc_sharp`,
    `CSSCode.prob_zErasureLogicalFail_iid_le_of_ldpc_sharp`,
    `CSSCode.correctsErasure_toStabCode_iff`,
    `CSSCode.prob_not_correctsErasure_iid_le_of_ldpc_sharp`), prove the two-erasure Singleton
    bound (`StabCode.numLogical_le_card_compl_union_of_correctsErasure`,
    `StabCode.numLogical_le_sub_card_of_disjoint_erasure`) and elementary non-asymptotic
    finite-`n` stabilizer erasure capacity converse (`StabCode.numLogical_le_erasure_capacity`,
    `StabCode.rate_le_erasure_capacity`: `k / n ≤ 1 - 2 p + 2 P_fail(S, p)` for all
    `0 ≤ p ≤ 1 / 2`), and close open row K4 (the Kovalev–Pryadko / Delfosse–Zémor `(r, c)`-LDPC
    CSS rate ceiling `limsup (k_m / n_m) ≤ 1 - 2 / ((r - 1) c - 1)` for superlogarithmic
    distance and vanishing rate `k_m / n_m → 0` when `(r - 1) c = 3`:
    `CSSCode.rate_le_one_sub_two_mul_add_sitePercRate`,
    `CSSCode.limsup_rate_le_one_sub_two_div_pred`,
    `CSSCode.limsup_rate_le_one_sub_two_div_pred_of_superlog`,
    `CSSCode.tendsto_rate_zero_of_adjDeg_three`); (4) formalized Kovalev–Pryadko Theorem 2
    (closing row K5 so all five code-capacity rows K1–K5 of arXiv:1208.2317v2 are complete) in
    `FT/Counting/Percolation/KovalevPryadkoTheorem2.lean`: exact sharp threshold identity
    `4 p₁ (1 - p₁) < p₀² (1 - p₀)^{2(z - 2)}` at `p₀ = (z - 1)⁻¹` strictly beating Peierls'
    `(2 e z)⁻²` (`kpPauliRate`, `kpPauliThreshold`, `kpPauliRate_lt_one_iff`,
    `four_mul_kpPauliThreshold_mul_one_sub`, `peierlsThreshold_lt_kpPauliThreshold`), sharp
    i.i.d. decoding bounds for cluster-halving, minimum-weight, and maximum-likelihood decoders
    via ML optimality (`Decoder.IsClusterHalving.prob_logicalFail_iid_le_kp`,
    `Decoder.IsMinWeight.prob_logicalFail_iid_le_kp`, `Decoder.IsML`, `DistProblem.mlDecoder`,
    `DistProblem.isML_mlDecoder`, `Decoder.IsML.prob_logicalFail_le`,
    `Decoder.IsML.prob_logicalFail_iid_le_kp`), and exact i.i.d. depolarizing noise
    `depolWeight p` on `(r, c)`-LDPC CSS codes at marginal rate `2 p / 3` for both independent
    `X`/`Z` and full joint symplectic ML decoding with asymptotic `P_fail → 0` under
    superlogarithmic/power-law distance (`sum_depolWeight_x_marginal`,
    `sum_depolWeight_z_marginal`, `CSSCode.prob_depolFail_le_of_ldpc_kp`, `CSSCode.IsSympML`,
    `CSSCode.sympMLDecoder`, `CSSCode.IsSympML.prob_depolFail_le_of_ldpc_kp`,
    `CSSCode.tendsto_depolMLFail_zero_of_ldpc_kp`,
    `CSSCode.tendsto_depolMLFail_zero_of_superlog_kp`); (5) proved the sharp unified mixed
    heralded-erasure + Pauli threshold (Dumer–Kovalev–Pryadko, arXiv:1412.6172v1) in
    `FT/Counting/Percolation/ErasureTilt.lean`, strictly improving on Peierls'
    `e * Δ * (pE + 2 * √pP) < 1` in all three factors simultaneously via exact 3-state
    Chernoff–Hoeffding tilting `erasurePauliChernoffRate pE pP = pE + (1 - pE) √(4 pP (1 - pP))`
    and `dkpRate z pE pP < 1 ↔ pE + (1 - pE) √(4 pP (1 - pP)) < p₀ (1 - p₀)^{z - 2}`
    (`dkpRate`, `dkpRate_lt_one_iff`, `dkpRate_lt_peierls`, `sum_erasurePauli_halfFaulty_le`,
    `SimpleGraph.prob_exists_erasureHalfFaulty_iid_le_dkp`,
    `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_iid_le_dkp`,
    `ErasureDecoder.IsMinWeight.prob_erasurePauliFail_iid_le_dkp`,
    `ErasureDecoder.IsML`, `DistProblem.mlErasureDecoder`, `DistProblem.isML_mlErasureDecoder`,
    `ErasureDecoder.IsML.prob_erasurePauliFail_le`,
    `ErasureDecoder.IsML.prob_erasurePauliFail_iid_le_dkp`,
    `CSSCode.prob_erasureDepolFail_le_of_ldpc_dkp`,
    `CSSCode.tendsto_erasureDepolFail_zero_of_ldpc_dkp`,
    `CSSCode.tendsto_erasureDepolFail_zero_of_superlog_dkp`); (6) lifted Kovalev–Pryadko
    Lemma 1, Theorem 1, Consequence K4, and Theorem 2 from CSS codes to arbitrary (non-CSS)
    `(r, c)`-LDPC stabilizer codes in `FT/Counting/Percolation/StabKovalevPryadko.lean` (`stabAdjGraph`,
    `degree_stabAdjGraph_le`, `StabCode.exists_connected_logical_component`, `symp_weight_swap`,
    `StabCode.prob_not_correctsErasure_iid_le_of_ldpc_sharp`,
    `StabCode.rate_le_one_sub_two_mul_add_sitePercRate`,
    `StabCode.limsup_rate_le_one_sub_two_div_pred`,
    `StabCode.limsup_rate_le_one_sub_two_div_pred_of_superlog`,
    `StabCode.tendsto_rate_zero_of_adjDeg_three`, `sum_depolWeight_support_marginal`,
    `StabCode.IsMinWeightSyn.isClusterHalvingSyn`, `StabCode.IsMLSyn.prob_fail_le`,
    `StabCode.IsClusterHalvingSyn.prob_depolFail_le_of_ldpc_kp`,
    `StabCode.IsMLSyn.prob_depolFail_le_of_ldpc_kp`,
    `StabCode.tendsto_depolMLFail_zero_of_ldpc_kp`,
    `StabCode.tendsto_depolMLFail_zero_of_superlog_kp`, removing the CSS restriction and CSS
    union-bound factor of 2); (7) lifted Gottesman Theorem 3, the code-capacity residual error
    bound (U12), and the sharp Dumer–Kovalev–Pryadko mixed heralded-erasure + depolarizing
    threshold from CSS codes to arbitrary (non-CSS) `(r, c)`-LDPC stabilizer codes in
    `FT/Counting/Peierls/StabPeierlsAndDKP.lean` (`IsLocalStochasticSymp`, `supportPushforward`,
    `IsLocalStochasticSymp.isLocalStochastic_supportPushforward`,
    `isLocalStochasticSymp_depolWeight`, `StabCode.IsClusterHalvingSyn.prob_logicalFail_le_of_ldpc`,
    `StabCode.IsClusterHalvingSyn.prob_subset_residual_le`, `StabCode.symp_erasure_weight_swap`,
    `StabCode.IsErasureMinWeightSyn.isErasureClusterHalvingSyn`, `StabCode.IsErasureMLSyn.prob_fail_le`,
    `StabCode.IsErasureClusterHalvingSyn.prob_erasureDepolFail_le_of_ldpc_dkp`,
    `StabCode.IsErasureMLSyn.prob_erasureDepolFail_le_of_ldpc_dkp`,
    `StabCode.tendsto_erasureDepolMLFail_zero_of_superlog_dkp`); and (8) synced completed Units 1–5 status
    labels in `docs/coverage/lukin.md` and `docs/paper-gaps/gottesman14_theorem3_residual.tex`
    in `docs/paper-gaps/status.tsv`;
    and **Cycle 36** (`8,048` reachable modules, `FT/Counting/Toric/SpacetimePeierlsResidual.lean`,
    `FT/Threshold/Reduction/UnencodeDeltaReduction.lean`, `FT/Counting/Percolation/SpacetimeDKP.lean`):
    (1) proved the multi-round noisy-syndrome spacetime residual error theorem (second half of
    Gottesman Theorem 4, arXiv:1310.2984v3, closing the open spacetime gap in U12 / U16 and
    `docs/paper-gaps/gottesman14_theorem3_residual.tex`) in both phenomenological and
    circuit-level bounded-depth CNOT extraction models: proved the abstract time-layered
    boundary-cluster local-stochastic theorem (`SpacetimePeierls.sum_boundaryClusters_single_le`,
    `SpacetimePeierls.prob_exists_boundaryClusters_le_of_theta`,
    `SpacetimePeierls.prob_exists_boundaryClusters_le`, `SpacetimePeierls.spacetimeResRate`,
    `SpacetimePeierls.spacetimeResRate_le_div_three`), the open-boundary telescoping identity and
    stabilizer + final-boundary decomposition (`OpenSpacetime.openSpacetime`,
    `OpenSpacetime.sum_openStH_mulVec`,
    `OpenSpacetime.exists_stab_add_finalBoundary_of_not_interiorLarge`), time-uniform
    (`T`-independent) unconditional `IsLocalStochastic` residual bounds at rate
    `(4 e Δ' + 8) √p ≤ p₀ / 3` (`OpenSpacetime.prob_interiorLarge_openSpacetime_le`,
    `OpenSpacetime.prob_subset_finalBoundaryQubits_le`,
    `OpenSpacetime.isLocalStochastic_finalBoundaryDist`), correlated `δ`-reduction and `N`-block
    parallel reduction (`OpenSpacetime.openSpacetime_toDeltaReduction`,
    `OpenSpacetime.openSpacetime_deltaReduces_div_three`,
    `OpenSpacetime.openSpacetime_extend_deltaReduces`,
    `OpenSpacetime.openSpacetime_piReduce_deltaReduces`), and explicit circuit-level open-boundary
    CNOT extraction residual bounds and `δ`-reduction at `extRate r c S p`
    (`OpenSpacetime.openPhysDet_eq`, `OpenSpacetime.openDataAfter_eq`,
    `OpenSpacetime.prob_openExt_subset_finalBoundaryQubits_le`,
    `OpenSpacetime.prob_openExt_interiorLarge_le`,
    `OpenSpacetime.openExt_deltaReduces_div_three`); and (2) bridged unencoding gadgets, general
    `t ≥ 1` wait-complete towers, and the concrete concatenated Steane tower into TKY
    `δ`-reducibility (`FT/Threshold/Reduction/UnencodeDeltaReduction.lean`, closing T11, N3, and the
    U15 → U16 bridge): `CircuitMemory.UnencodeGadget.toDeltaReduction`,
    `CircuitMemory.UnencodeGadget.toDeltaReduction_of_badFamily`,
    `CircuitMemory.UnencodeGadget.extend_deltaReduces`,
    `CircuitMemory.UnencodeGadget.piReduce_extend_deltaReduces`,
    `FTQCLean.Tower.OutCirc.toResidualCircuit`, `FTQCLean.Tower.OutCirc.idealOutputCircuit`,
    `FTQCLean.Tower.Gadgets.Unenc.IsUnencodingSound.toDeltaReduction`,
    `FTQCLean.Tower.Gadgets.Unenc.levW_deltaReduces`,
    `FTQCLean.Tower.Steane.tower_deltaReduces`,
    `FTQCLean.Tower.Steane.tower_exists_level_deltaReduces`,
    `FTQCLean.Tower.Steane.tower_cssState_deltaReduces`,
    `FTQCLean.Tower.Steane.tower_cssState_extend_deltaReduces`, and
    `FTQCLean.Tower.Steane.tower_cssState_piReduce_extend_deltaReduces` (simultaneously reducing
    `N` parallel concatenated Steane CSS ancilla factories inside any surrounding circuit under
    one arbitrarily correlated joint local stochastic noise law with zero independence assumption);
    and (3) proved sharp non-uniform Kovalev–Pryadko (arXiv:1208.2317v2, K6) and full
    Dumer–Kovalev–Pryadko (PRL 115, 050502 / arXiv:1412.6172v1) phenomenological faulty-syndrome
    + heralded data erasure + data Pauli error thresholds (`FT/Counting/Percolation/ErasureTilt.lean`,
       `FT/Counting/Percolation/SpacetimeDKP.lean`):
    master dominated non-uniform 3-state Chernoff–Hoeffding tilting
    (`SpacetimeDKP.sum_erasurePauli_halfFaulty_tilt_le`,
    `SpacetimeDKP.sum_erasurePauli_halfFaulty_nonuniform_le`,
    `SpacetimeDKP.sum_pauli_halfFaulty_nonuniform_le`), non-uniform sharp graph percolation and
    cluster-halving / ML decoder bounds
    (`SimpleGraph.prob_exists_erasureHalfFaulty_nonuniform_le_dkp`,
    `SimpleGraph.prob_exists_halfFaulty_nonuniform_le_kp`,
    `Decoder.IsClusterHalving.prob_logicalFail_nonuniform_le_kp`,
    `Decoder.IsML.prob_logicalFail_nonuniform_le_kp`,
    `ErasureDecoder.IsClusterHalving.prob_erasurePauliFail_nonuniform_le_dkp`,
    `ErasureDecoder.IsML.prob_erasurePauliFail_nonuniform_le_dkp`), sharp spacetime thresholds
    strictly beating Peierls' `peierlsThreshold (spacetimeΔ r c)` for arbitrary unequal data,
    syndrome, and heralded-erasure rates (`SpacetimeDKP.peierlsThreshold_spacetime_lt_kpPauliThreshold`,
    `SpacetimeDKP.spacetime_prob_logicalFail_le_kp`,
    `SpacetimeDKP.spacetime_prob_logicalFail_ml_le_kp`,
    `SpacetimeDKP.spacetime_prob_erasurePauliFail_le_dkp`,
    `SpacetimeDKP.spacetime_prob_erasurePauliFail_ml_le_dkp`), and polynomial-round
    superlogarithmic-distance `P_fail → 0` under full spacetime ML decoding
    (`SpacetimeDKP.tendsto_spacetimeMLFail_zero_of_superlog_kp`,
    `SpacetimeDKP.tendsto_spacetimeErasureMLFail_zero_of_superlog_dkp`).
    **Cycle 37** merged PR #321 (reorganizing all 8,052 modules by topic with max 51 files per
    directory, restoring `Stabilizer/Expander/DHLV/Complex.lean` so `tools/check_modules.py` has
    zero exceptions, reorganizing `docs/` and `tests/`, and removing 5 duplicate paper-gap notes)
    and removed the CSS / single-sector restriction from BOTH multi-round noisy-syndrome
    Gottesman Theorem 4 (`U12 → U16`) AND sharp Kovalev–Pryadko K6 / Dumer–Kovalev–Pryadko
    (PRL 115, 050502) spacetime thresholds (`FT/Counting/Percolation/StabSpacetimeThreshold.lean`,
    bringing the library to 8,053 reachable modules): for arbitrary non-CSS `(r, c)`-LDPC
    stabilizer codes `S : StabCode ι` with symplectic generators `G : ρ → Symp ι F2`, proved
    open-boundary multi-round spacetime decomposition and time-uniform (`T`-independent)
    unconditional `IsLocalStochastic` exiting Pauli residual bounds and correlated `δ`-reductions
    at rate `≤ p₀ / 3` (`StabSpacetime.exists_stab_add_finalBoundary_of_not_interiorLarge`,
    `StabSpacetime.prob_stabInteriorLarge_le`,
    `StabSpacetime.prob_subset_stabFinalBoundaryQubits_le`,
    `StabSpacetime.isLocalStochastic_stabFinalBoundaryDist`,
    `StabSpacetime.openStab_toDeltaReduction`,
    `StabSpacetime.openStab_deltaReduces_div_three`,
    `StabSpacetime.openStab_extend_deltaReduces`,
    `StabSpacetime.openStab_piReduce_deltaReduces`), PLUS closed-boundary sharp KP K6 and full
    DKP (heralded data erasures + symplectic depolarizing data errors + faulty syndrome
    measurements) spacetime thresholds strictly beating Peierls under cluster-halving and full
    spacetime symplectic ML decoding (`StabSpacetime.stabSpacetimeDepolWeight`,
    `StabSpacetime.sum_stabSpacetimeDepolWeight_support_marginal`,
    `StabSpacetime.spacetime_prob_depolFail_le_kp`,
    `StabSpacetime.spacetime_prob_depolFail_ml_le_kp`,
    `StabSpacetime.spacetime_prob_erasureDepolFail_le_dkp`,
    `StabSpacetime.spacetime_prob_erasureDepolFail_ml_le_dkp`,
    `StabSpacetime.tendsto_spacetimeDepolMLFail_zero_of_superlog_kp`,
    `StabSpacetime.tendsto_spacetimeErasureDepolMLFail_zero_of_superlog_dkp`).
    **Cycle 38** ported and merged `origin/claude/affectionate-franklin-3fzvmv` (`152875f7b`, 86
    files, +20.5k lines) onto the 2027-01-01 topic layout (bringing the library to 8,108 reachable
    modules with max 51 files/directory): (1) Gottesman Theorem 15.2 clause (i) proved
    **unconditionally** without `NormEquationHyp` via the circle method and elementary Kloosterman
    fourth-moment bounds over `ℤ[√2]` (`FT/Synthesis/Kloosterman/BoxGeometry.lean`,
    `FT/Synthesis/Kloosterman/CircleMethod.lean`: `CliffordTExact.exists_normEquationHyp`,
    `CliffordTExact.cliffordTLogApprox`, `CliffordTExact.exists_register_approx_log`,
    `CompilingEmbedded.exists_single_compile_log`,
    `CompilingEmbedded.exists_cliffordT_register_approx_log`, `CDist.compiled_distilled_log`);
    (2) universal local thresholds on the 2D grid and two lines matching all four 7-qubit CSS
    values (`FT/Threshold/AGP/Grid/UnivThreshold.lean`: `AGP.Grid.univ_grid_threshold_ge`,
    `AGP.Grid.univ_grid_quiet_threshold_ge`, `AGP.Grid.univ_lines_threshold_ge`,
    `AGP.Grid.univ_lines_quiet_threshold_ge`), plus two-line adaptive circuits of instruments with
    size factor `n³ T` (`FT/Generic/Cuts/TwoLinesInstr.lean`,
    `FT/Universal/Adaptive/InstrumentReuse.lean`:
    `HilbertMB.StabKit.threshold_twoLines_size_instrument`); (3) biased-noise universal threshold
    `3.51 × 10⁻³ / 3.51 × 10⁻⁷` at bias `10⁴` for every `{H, S, T, CNOT}` circuit and `3.6 × 10⁻³`
    for CSS circuits (`FT/Threshold/BiasedDirect/DirectThreshold.lean`, `UniversalThreshold.lean`:
    `BiasedDirect.directFamily_toleratesOn`, `BiasedDirect.thresholdOn_directFamily_ge`,
    `BiasedDirect.univFamily_toleratesOn`, `BiasedDirect.thresholdOn_univFamily_ge`), plus 15-to-1
    distillation retry tolerance (`5.8%`) and local-stochastic `1/15` obstruction
    (`FT/NearestNeighbor/LineMagic/FactoryObstruction.lean`:
    `BS5Fac.exists_isLocalStochastic_syn`); and (4) Kronecker-form Pauli-branch lift and routed
    classically controlled Def 14.1 noise model (`FT/ExRec/Hilbert/Memory/PauliLift.lean`,
    `ViewClassRouted.lean`, `FT/Threshold/CSSCircuit/SelectRouted*.lean`,
    `FT/Threshold/AGP/Attempts/SwitchFirst.lean`,
    `FT/Tower/Codes/BaconShor/BaconShor5CausalLaw.lean`).
    Not proved: adaptive schedules with general collective bath memory or leakage; physical motion
    laws are external hypotheses (`MovesWithin`, see `docs/assumptions.md`); `B_2 = STAB_2` in Lean;
    Wigner-negative `d = 3` bound magic outside `B_n^{(3)}` (Faisal, arXiv:2611.34921);
    non-squarefree odd `d` counterexamples against Wigner-positive non-Clifford subgroup states
    outside `B_n^{(d)}`;
    abelian tricycle `d_Z ≤ d_X` for `|G| ≥ 16` with non-cyclic Sylow 2-subgroup `|G[2]| > 2`,
    non-principal `(a, b, c)`, and `d_X ≥ 4` (even `d_X ≥ 4` on 2-groups and whenever
    `augAlg (toAlg a) = augAlg (toAlg b) = augAlg (toAlg c) = 0`, starting at `|G| = 16`: `ℤ₂⁴`,
    `ℤ₂² × ℤ₄`, `ℤ₂ × ℤ₈`, `ℤ₄²`; plus `thm::dist_lower_bnd`, `thm::ccz_gate`,
    `thm::const_depth_dec`);
    open problem `AME(8, 4)` (and `AME(8, 6)`), `AME(9, 6)`, `AME(10, d)` for `d ≡ 2 (mod 4)`
    (`d ≥ 6`), `AME(11, 3)` / `AME(11, 6)` / `AME(12, 6)` / `AME(13, 4)` / `AME(14, 4)` (and
    composite `d` with prime-power factors `< 5` for `n = 12, 13, 14` or `3 ∥ d` for `n = 11`),
    and open non-stabilizer qutrit cases `n ∈ {11, 14, 15, 19, 23}`.
