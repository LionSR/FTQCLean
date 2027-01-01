# Coverage of the GKP codes

**Sources**, read in full from the TeX sources, December 2026. Equation numbers are the printed ones.

- D. Gottesman, A. Kitaev and J. Preskill, *Encoding a qubit in an oscillator*,
  arXiv:quant-ph/0008040v3, Phys. Rev. A 64, 012310 (2001). [GKP]
- J. Conrad, J. Eisert and F. Arzani, *Gottesman-Kitaev-Preskill codes: A lattice perspective*,
  arXiv:2109.14645v3, Quantum 6, 648 (2022). [CEA]

**Statuses.** *proved*: a Lean theorem states the assertion. *narrower*: a Lean theorem states a
part of it; the part is named. *missing*: a mathematical assertion with no Lean theorem. *source*:
the assertion is wrong or imprecise as printed; the correction is given. *refuted*: a Lean theorem
disproves the assertion. Several sentences that make one assertion have one row. Heuristic
estimates, motivations and definitions have no row. "By hand" means that the assertion was checked
on paper or numerically, not in Lean.

**Setting.** The library treats a GKP code as a lattice in phase space. So "proved" below is about the
lattice, if the row does not say otherwise. There are three exceptions:

- The displacement operators act on `L²(ℝᵐ)`: `GKP.displace`. By `GKP.eq_zero_of_displace_eq_smul` a
  displacement by a nonzero vector has no eigenvector there. So the fixed space of the stabilizer in
  the Hilbert space, (1) of [CEA], is zero, and an ideal code state has to be a distribution.
- The code space is defined for one mode and a rectangular lattice, as a space of tempered
  distributions: `GKP.codeSpace`. For several modes or other lattices it is missing.
- The codes in a qudit of Section II of [GKP] are subspaces of a finite-dimensional space,
  `ShiftResistant.code`.

No channel is defined for the codes in oscillators.

## Gottesman, Kitaev, Preskill

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| **II.** The qudit code with stabilizer `X^6`, `Z^6`, `d = 18` corrects shifts of size 1 | proved | `ShiftResistant.corrects_shifts_eighteen` |
| `X^{r₁n}`, `Z^{r₂n}` with `d = r₁r₂n` stabilize an `n`-dimensional code that corrects `\|a\| < r₁/2`, `\|b\| < r₂/2` | proved | `ShiftResistant.corrects_shifts`, `ShiftResistant.finrank_code`, `ShiftResistant.span_word`, `ShiftResistant.logicalX_word`, `ShiftResistant.logicalZ_word`; perfect (i.e. `r₁ r₂` correctable shifts) iff `r₁, r₂` are odd (`ShiftResistant.card_correctableShifts_eq_iff`) |
| The codes for a rotor | missing | Infinite-dimensional |
| **III.** The code in a Landau level | missing | Infinite-dimensional |
| **IV.** The code with `n` levels in one oscillator, (21) | proved | The code space: `GKP.codeSpace`, `GKP.finrank_codeSpace`. The lattice: `GKP.squareCode`, `GKP.squareCode_numLevels`, `GKP.Code.logicalEquiv` |
| The logical operators `Z̄`, `X̄`, (22) | proved | `GKP.codeWord_logicalZ`, `GKP.codeWord_logicalX` |
| It corrects shifts `\|Δq\| < α/2`, `\|Δp\| < π/nα` | narrower | `GKP.squareCode_distGE`, `GKP.sub_mem_of_distGE`, for `α = √(2π/n)` and the Euclidean norm |
| Codewords as sums of position eigenstates, (27) | proved | `GKP.codeWord`, `GKP.codeBasis`, `GKP.coe_codeBasis` |
| Codewords as sums of momentum eigenstates, (27); Wigner function; coherent states | missing | Distributions |
| **V.** The approximate codewords and their wave functions | missing | Checked by hand |
| Error probability at most `(2Δ/π) e^{-π/4Δ²}`; 1% at `Δ = 0.5`, below `10⁻⁶` at `Δ = 0.25` | missing | Checked numerically |
| `⟨a†a⟩ + 1/2 ≈ Δ⁻²` | source | It is `1/(2Δ²)`: at `Δ = 0.25` the sum is `8.0`, not `16`. Section XI.A repeats the value |
| **VI.** Displacements by a lattice commute if and only if the form is integral on it | proved | `GKP.displace_commute_iff`; the lattice condition: `GKP.Code`, `GKP.Code.form_mem_int` |
| The displacements `U(k)` form a group | source | Up to signs, if the Gram matrix has odd entries; see [CEA], §2 |
| `A = MωMᵀ` is integral and antisymmetric | proved | `GKP.Lattice.gram_transpose`, `GKP.Code.gramInt_transpose` |
| A change of basis takes `A` to `R A Rᵀ` | narrower | For equal lattices and unimodular `R`: `GKP.Code.sympEquiv_iff`, which has it up to a symplectic map |
| Standard form of an antisymmetric integer matrix | proved | `Matrix.exists_mul_mul_transpose_eq_altDiagonal`; unique for a divisor chain: `Matrix.altDiagonal_unique` |
| Dual basis; `M = AM^⊥`; the dual lattice has Gram matrix `(A⁻¹)ᵀ` | proved | `GKP.Lattice.form_dualGen`, `GKP.Lattice.symplecticDual_eq`, `GKP.Code.gen_eq_sum`, `GKP.Lattice.dual_gram_eq_neg_inv`, `GKP.Lattice.dual_gram_eq_inv_transpose` (`GKPScaledCSS.lean`) |
| The code has dimension `n = \|Pf A\|` | narrower | `GKP.Code.relIndex_isSquare`, `GKP.Code.numLevels_sq`, `GKP.Code.numLevels_eq_abs_det`: `n² = \|det A\| = \|L^⊥/L\|`, `n = \|det M\|`. The Pfaffian is missing, and the code space except for one mode and a rectangular lattice: `GKP.finrank_codeSpace` |
| A self-dual lattice has standard form `ω` | proved | `GKP.Code.divisors_of_numLevels_eq_one` |
| CSS lattices `M_q ⊕ M_p` | proved | `GKP.cssCode`, `GKP.cssCode_numLevels`, `GKP.cssCode_dualGen` (`GKPScaledCSS.lean`) |
| The square lattice for one oscillator | proved | `GKP.squareCode`, `GKP.mem_symplecticDual_squareCode` |
| The hexagonal code for `n` levels and its dual basis | proved | `GKP.hexCodeQudit`, `GKP.hexCodeQudit_numLevels`, `GKP.hexCodeQudit_distGE`, `GKP.hexCodeQudit_isLogical`, `GKP.squareCode_dist_lt_hexCodeQudit_dist` (`GKPScaledCSS.lean`; `n = 2` also in `GKP.hexCode`) |
| Its shortest logical shift is longer by the factor `(2/√3)^{1/2} = 1.07457` | proved | `GKP.hexCode_distGE`, `GKP.hexCode_isLogical`, `GKP.squareCode_dist_lt_hexCode_dist` |
| Concatenation with a stabilizer code | narrower | `StabCode.symplecticDual_gkp`, `StabCode.relIndex_gkp`, `StabCode.distGE_gkp`; for the hexagonal and other one-mode codes `GKP.symplecticDual_concat`, `GKP.distGE_concat` |
| **VII.** Every channel has an expansion in displacements; the diffusion equation gives a Gaussian random walk | missing | Checked by hand |
| "Positive and trace preserving" implies `P ≥ 0` | source | Complete positivity is needed |
| Two expressions for `D(γ)`, (83) | source | They differ by `γ → -γ` |
| Expansion of the rotation `U(θ)`, (87) | source | The factor in front is `i e^{-iθ/2}/(2 sin(θ/2))`, with a minus sign. The limits (88), (89) are right |
| **VIII.** `p_e = 0.110` at `σ ≈ 0.555`; for the hexagonal lattice `σ ≈ 0.547` | missing | Checked numerically: 0.1103 and 0.1900 (against 0.1905) |
| For `σ < 0.555` the Gaussian channel has positive capacity | missing | The rate `1 - 2H₂(p)` is in `FTQCLean.Stabilizer.Bounds.HashingBound` |
| **IX.** SUM, Fourier and phase gates act on the code as Clifford gates | narrower | As maps of the lattice, for one value of `α`: `GKP.mem_squareCode_iff_mulVec`, `GKP.mem_symplecticDual_squareCode_iff_mulVec`, `GKP.sumGate_mem`, `GKP.fourierGate_mem`, `GKP.phaseGate_mem`. Unitaries and phases are missing |
| Every encoded Clifford gate of a code in a qudit is a Clifford gate of the qudit | refuted | `ShiftResistant.not_exists_clifford_fourier`, for `d = 4`, `r₁ = 2`, `r₂ = 1`. Proved for `r₁ = r₂`: `ShiftResistant.exists_clifford_fourier_equal` (`ShiftResistant.fourierMat`, `fourierMat_mem_code`) and `ShiftResistant.exists_clifford_phase_equal` (`ShiftResistant.encodedPhaseMat`, valid for all `r, n ≥ 1`) |
| The signs in the action of `F` and SUM on embedded errors | source | They are those of the inverse maps, relative to the convention for the gates |
| **X.** Recovery with an encoded ancilla | missing | |
| **XI.** Measuring `H` gives its eigenstate; `\|ψ_{π/8}⟩` by a phase gate | missing | For qubits: `FTQCLean.FT.Gadget.Hilbert.MagicInjection` |
| The circuit for the gate `S` with `\|ψ_{π/8}⟩` | source | The outcomes 0 and 1 are exchanged: outcome 0 gives `S\|ψ⟩`. The conclusion is right |
| `2x³ + x² - 2x ≡ 0, 1 (mod 8)` for even and odd `x`, (122), and the gate `W` | narrower | Congruence proved: `GKP.cubic_phase_mod_eight` (`GKPScaledCSS.lean`); gate `W` is missing |
| Cubic phase gate from a cubic phase state; accuracy estimates | missing | Checked by hand |
| `Λ²(Z)` with 5 gates `S`, 4 gates `S⁻¹` and 8 CNOT | missing | Checked by hand |
| **XII.** All self-dual lattices are related by symplectic maps `M₁⁻¹M₂` | proved | `GKP.Code.sympEquiv_of_numLevels_eq_one` |
| Encoding by a coupling to an oscillator | missing | |
| **XIII.** The ground states of `H = 2 - [cos p + cos 2πnq]` are the code | missing | |

Quoted from others: the bounds of Holevo and Werner on the capacity, the rate of CSS codes, the
threshold 0.1905 for equally likely Pauli errors, the [[5,1,3]] codes, linear optics, universality
of the Clifford group with `S`. They are not counted.

## Conrad, Eisert, Arzani

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| **2.** Displacements commute up to a phase (5) and compose up to a phase (6) | proved | `GKP.displace_comm`, `GKP.displace_displace`; the form of the library is `-ξᵀJη` |
| Shift of the quadratures (4), metaplectic representation (7), (8), orthogonality and completeness (9), (10), phases (15) to (18), sensor state (19) | missing | (4) needs unbounded operators, (9) is formal |
| Gram matrix (14) of a stabilizer lattice is integral | proved | `GKP.Code`, `GKP.Code.form_mem_int` |
| `\|det L\| = √\|det A\|`, (27) | proved | `GKP.Lattice.det_gram`, `GKP.Lattice.abs_det_gram` |
| Symplectic dual, canonical dual basis, `M = AM^⊥`, (29) to (32) | proved | `GKP.symplecticDual`, `GKP.Lattice.symplecticDual_eq`, `GKP.Code.gen_eq_sum` |
| `d² = \|L^⊥/L\| = \|det A\| = \|det M\|²`, (33) | proved | `GKP.Code.relIndex_eq`, `GKP.Code.relIndex_eq_det_sq`, `GKP.Code.numLevels_eq_abs_det` |
| `A^⊥ = A⁻¹`, (36) | source | `A^⊥ = A^{-T} = -A⁻¹`, proved in `GKP.Lattice.dual_gram_eq_neg_inv`, `GKP.Lattice.dual_gram_eq_inv_transpose` (`GKPScaledCSS.lean`) |
| Scaled codes `√λ M₀`, (39), with `d = λⁿ` | proved | `GKP.Code.scaled`, `GKP.Code.scaled_numLevels`, `GKP.Code.scaled_numLevels_of_selfDual` (`GKPScaledCSS.lean`, `λ = d > 0`) |
| Square and hexagonal codes, (41), (42) | proved | `GKP.squareCode`, `GKP.hexCode`, `GKP.hexCodeQudit` |
| Lattices `L₀` with `λ₁ ≥ 2√(n/πe)` exist | source | Buser and Sarnak prove `√(n/πe)`; the factor 2 contradicts the sphere packing bounds for large `n` |
| Construction A, (43) and (44): symplectically integral, with `d = 2^k` | proved | `StabCode.gkp`, `StabCode.symplecticDual_gkp`, `StabCode.relIndex_gkp`; for odd primes `QuditStabCode.gkp` |
| **3.** CSS lattices, (45), (46) | proved | `GKP.cssCode`, `GKP.cssCode_numLevels`, `GKP.cssCode_dualGen` (`GKPScaledCSS.lean`) |
| Theorem 1: `k ≤ 2n log₂ C` | proved | `GKP.Code.logb_numLevels_le` |
| **3.1.** The completion of a basis stops after `2n - r` steps | refuted | `GKP.two_single_not_mem_allButOne`. The lattice it produces is right |
| **4.** Every `A` has the form `J₂ ⊗ D`, (50) | proved | `Matrix.exists_mul_mul_transpose_eq_altDiagonal` |
| Theorem 2: bases with the same standard form are related by a symplectic map | proved | `GKP.Code.exists_gen_eq_mul_transpose_iff`, for any equal Gram matrices |
| Corollaries 1 and 2: normal forms of `M` | proved | `GKP.Code.sympEquiv_boxCode`, `GKP.Code.divisors_of_prime` |
| The number of classes is the number of factorizations of `d` | refuted | `GKP.exists_unimodular_standardForm`: `3·2` and `6·1` are the same class. Corrected, with divisor chains: `GKP.Code.sympEquiv_iff_divisors_eq`, `GKP.divisors_boxCode`, `GKP.Code.prod_divisors` |
| **5.** Lemma 1: `Δ ≥ λ₁(L^⊥)` | narrower | `GKP.DistGE` is a lower bound on the logical vectors; there is no `λ₁`. By definition (10 lines) |
| Scaled codes: `Δ = λ^{-1/2} λ₁(L₀)`, (63) | proved | `GKP.Code.distGE_scaled_of_selfDual`, `GKP.Code.isLogical_scaled_of_minNorm` (`GKPScaledCSS.lean`) |
| `Δ_conc ≥ √d Δ_loc`, (65) | proved | `StabCode.distGE_gkp`, `GKP.distGE_concat` |
| Equality for CSS codes and for the hexagonal code | proved | `CSSCode.exists_gkp_logical_of_weight` (CSS + square GKP) and `StabCode.exists_hexConcat_logical_of_weight` (any qubit stabilizer code + hexagonal GKP) (`GKPTensorExact.lean`) |
| Surface code [[17,1,3]]: `√(3/2)`, against `1` | proved | `GKP.distGE_gkp_three` (`GKPScaledCSS.lean`, for any distance-3 stabilizer code concatenated with the square GKP code) |
| Theorem 3, lower bounds (68) | proved | `GKP.one_le_mul_pnorm`, `GKP.distGE_of_linearIndependent` |
| Theorem 3, upper bound (69): `Δ ≤ λ_{2n}(L^⊥)` | refuted | `GKP.exists_minima_lt_distance`. The outer bound `Δ ≤ 2n/λ₁(L)` holds, by hand, from Banaszczyk's bound on the covering radius |
| Squeezing (71): `Δ_q → η⁻¹Δ_q`, `Δ_p → ηΔ_p` | source | With `M → MSᵀ` and `S` of (70) the two factors are exchanged |
| Theorem 4: `Δ ≤ sq(S)/√(max D_jj)` | proved | `GKP.le_div_sqrt_of_distGE`, for the operator norm of `S` |
| Bound of the distance by a reduced dual basis | source | The minimum is over the nonzero rows |
| Theta function of the dual; Theorem 5: it determines the distance | missing | Needs the Poisson formula. The dual formula also gives `d` |
| Expansion `Θ_L = 1 + τ q^{λ₁} + …` | source | The exponent is `λ₁²` |
| Theta function of Construction A; Corollary 3 | missing | 150 lines; the weight enumerators are in `FTQCLean.Stabilizer.Bounds.MacWilliams` |
| **6.** Decoding by the nearest dual vector | proved | `GKP.isNearestDual_iff_isMinEnergyShift`, `GKP.exists_isNearestDual`, `GKP.exists_isMinEnergyShift`, `GKP.sub_mem_of_isMinEnergyShift`, `GKP.sub_mem_of_isNearestDual` (`GKPTensorExact.lean`, alongside `GKP.sub_mem_of_distGE_of_le`) |
| Maximum-likelihood decoding by theta functions | missing | For stabilizer codes: `FTQCLean.Stabilizer.Decoding.MLDecoding` |
| Normalization `(2πσ̃^{2n})^{-1/2}`, the exponents of the factorized sum and the phase in the syndrome | source | `(2πσ̃²)^{-n}`; the exponents lack a factor `1/2`; the phase is `e^{-2πi M_iJe}` |
| **7.1.** Determinant of a glued lattice | proved | `GKP.Lattice.abs_det_eq_mul_relIndex`, `GKP.Lattice.abs_det_glued`, `GKP.Code.numLevels_mul_relIndex_eq` (`GKPTensorExact.lean`, for any finite abelian glue group `L₂ / L₁`) |
| **7.2.** Gram matrix `A₁ ⊗ G₂`, dual and `k` of a tensor product code | proved | `GKP.tensorCode`, `GKP.form_tensorGen`, `GKP.tensorCode_carrier`, `GKP.tensorCode_dualGen`, `GKP.tensorCode_symplecticDual`, `GKP.tensorCode_numLevels` (`GKPTensorExact.lean`, alongside `GKP.form_tensor`, `GKP.tensor_mem_symplecticDual`) |
| Theorem 6, upper bound on `Δ_⊗` | proved | `GKP.le_mul_of_distGE_tensorCode` (`GKPTensorExact.lean`, unconditional for any shortest `w ∈ L₂* \ L₂` and any `x ∈ L₁^⊥ \ L₁`, closing the pairing gap in the printed proof via prime-denominator divisibility; pairing-hypothesis version `GKP.le_mul_of_distGE_tensorLattice_of_pairing`) |
| Theorem 6, lower bound `Δ₁/λ_n(L₂) ≤ Δ_⊗` | proved | `GKP.distGE_tensorLattice_left`. The printed proof has two gaps |
| Theorem 6, lower bound `Δ₂/λ₂(L₁) ≤ Δ_⊗` | refuted | `GKP.TensorExample.tensor_lower_bound_false`. Corrected: `GKP.distGE_tensorLattice_right`, `λ₁(L₂*)/λ₂(L₁)` |
| **A.** Projector, Dirac comb (Lemma 2), Wigner function, Poisson formula (Lemma 3) | missing | Distributions |
| The regularized Wigner function | source | A factor `π` is missing in `B`, and with the factor `(ε/π)ⁿ` the limit `ε → 0` is not the delta comb |
| **B.** Codes from degenerate lattices | missing | Checked by hand. `D(s)\|A⟩ = \|A⟩` holds up to the sign `(-1)^{s₁s₂}` |

Quoted from others: the transference theorem (66), uniqueness of the Hermite normal form, lattice
reduction, the functional equation of the theta function, hardness of the closest vector problem,
the Bloch–Messiah decomposition, achievable rates, the enumerators of Shor, Laflamme and Rains. They
are not counted.

## Not in the sources

`GKP.Code.le_of_distGE` and `GKP.hexCode_distGE_optimal`: the hexagonal code has the largest
distance among codes with two levels on one mode.
