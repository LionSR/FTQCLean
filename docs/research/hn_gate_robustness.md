# Harrow–Nielsen: gate robustness versus state robustness

## Source

Harrow and Nielsen, arXiv:quant-ph/0301108, §V.B. Quotes are verbatim from the arXiv PDF.

Definitions:

> The separable robustness, Rs (E), is defined to be the minimum relative robustness R(E‖F) over
> all separable, trace-preserving quantum operations F. […] The global robustness, Rg (E), is
> defined to be the minimum relative robustness R(E‖F) over all trace-preserving quantum
> operations F.

> R(ρ(E)) ≤ Rs (E),   (73)
> R(ρ(U)) ≤ Rg (U).   (74)

> Do the inequalities (73) and (74) hold with equality? We do not know the answer to this
> question, but suspect that the answer is, in general, "no", in both cases.

Other conventions used here:

- `R(ρ‖σ)` is the least `t ≥ 0` such that `ρ + tσ` is separable (§IV).
- `R(ρ)` is the minimum of `R(ρ‖σ)` over separable `σ`.
- `R(E‖F) = R_{R_A A : B R_B}(ρ(E)‖ρ(F))` (eq. (51)).
- HN's Theorem 5 gives equality when `U` has a Schmidt decomposition with operators proportional
  to unitaries; this covers every two-qubit gate.

## Literature

Harrow and Lowe, "Optimal quantum circuit cuts with application to clustered Hamiltonian
simulation" (arXiv:2403.01018, PRX Quantum 6, 010316 (2025)), eq. (31), use the same
`Z₄`-phase averaging identity and define `R_c(U) = 1 + 2R(J_U)`, without settling HN's question
(per the referee; not rechecked here).

No other answer after 2003 was found. A search (Dec 2026) turned up only the paper itself and slides
of the talk.

## Result (numerical, with an analytic upper bound)

Take the qubit–qutrit gate `U = I − 2|1,2⟩⟨1,2|` on `ℂ² ⊗ ℂ³`: a qubit-controlled
`diag(1, 1, −1)`.

### State robustness

The Choi vector has Schmidt coefficients `√(2/3)`, `√(1/3)` across `R_A A : R_B B`. The
Vidal–Tarrach formula then gives

`R(ρ(U)) = (√(2/3) + √(1/3))² − 1 = 2√2/3 ≈ 0.9428`.

### Global robustness, lower bound

The PPT relaxation (SDP, SCS, eps 1e-9) of `min t` subject to

- `ρ(U) + tσ` separable,
- `σ ⪰ 0`,
- `tr_out σ = I/6` (trace preservation)

gives `1.0000000`. Without the trace-preservation constraint the relaxation returns
`2√2/3`, as it should.

The dual certificate has a decomposable witness `W = Q^Γ + R` with `Q, R ⪰ 0`, and
`Y ⊗ I − W ⪰ 0` with `Y = diag(3/4, 3/4, 3/2, 3/4, 3/4, 3/2)`, `tr Y = 6`. It shows
`R_g(U) ≥ 1`.

### Separable robustness, upper bound (analytic)

Write `√6·ψ = g⊗e + h⊗f`, with `g = |00⟩+|11⟩`, `h = |00⟩−|11⟩` on `R_A A`, and `e = |00⟩+|11⟩`,
`f = |22⟩` on `R_B B`.

Averaging `(u₀ + φu₁) ⊗ (v₀ + φ̄v₁)` over `φ ∈ {±1, ±i}`, with `u_a = |aa⟩`, `v₀ = e + f`,
`v₁ = e − f`, gives

`ρ(U) + 1·ρ(F)` separable, with `ρ(F) = (u₀u₀† ⊗ v₁v₁† + u₁u₁† ⊗ v₀v₀†)/6`.

Here `ρ(F)` is a product mixture with reference marginal `I/6`. So `F` is a separable
trace-preserving operation, and `R_s(U) ≤ 1`.

### Conclusion

`R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)`.

Both inequalities (73) and (74) are strict for this `U`, as HN suspected. Random qubit–qutrit
unitaries also give gaps of 0.08 to 0.23 (PPT lower bound for `R_g` against the exact `R(ρ(U))`).
The qubit-controlled qutrit shift and `Z₃`, and the qutrit SUM gate, give equality numerically.
Correction (from the referee's review): the controlled shift and controlled `Z₃` do not satisfy
the hypothesis of Theorem 5. In the operator Schmidt decomposition
`U = I ⊗ (I+V)/2 + Z ⊗ (I−V)/2` the operators `(I±V)/2` are not proportional to unitaries. For a
qubit-controlled `V` on `ℂ^d`, the Choi vector has Schmidt coefficients `(1 ± |c|)/2` with
`c = tr V/d`. So `R(ρ(U)) = √(1 − |c|²)`, and the four-phase construction above gives
`R_s(U) ≤ 1`. The two agree, so equality holds, exactly when `tr V = 0`. For `V = diag(1, 1, −1)` this gives `c = 1/3` and `R(ρ(U)) = 2√2/3`. As the referee notes (§5),
for `d = 2` Theorem 5 forces equality even when `tr V ≠ 0`, while for `d ≥ 3` a gap can appear;
`FTQCLean/Quantum/GateRobustness/Controlled.lean` now proves the general invariant-subspace
compression bound `R(ρ(C-V')) ≤ R_g(C-V)` and spectral-diameter bound `‖λ − μ‖ / 2 ≤ R_g(C-V)`,
yielding exact strict separation `R(ρ(C-V)) < 1 = R_g(C-V) = R_s(C-V)` for every non-traceless
unitary with opposite eigenvalues (covering all three `d = 3` examples and every non-traceless
reflection in every `d ≥ 3`) as well as strict separation `R(ρ(C-V)) < ‖1 − λ‖ / 2 ≤ R_g(C-V)`
for every nontrivial controlled-phase gate `V = diag(λ, 1, …, 1)` in every `d ≥ 3`. The qudit SUM
gate `|a, b⟩ ↦ |a, b + a mod d⟩` does satisfy Theorem 5 for every `d ≥ 1` (both even and odd)
via the discrete chirp unitary Schmidt decomposition proved in
`FTQCLean/Quantum/GateRobustness/Thm5.lean`, giving `R(ρ(SUM_d)) = R_g(SUM_d) = R_s(SUM_d) = d − 1`.

Status: proved in Lean across `FTQCLean/Quantum/GateRobustness/ChoiStateBound.lean`,
`FTQCLean/Quantum/GateRobustness/VidalTarrach.lean`, `FTQCLean/Quantum/GateRobustness/Ops.lean`,
`FTQCLean/Quantum/GateRobustness/Thm5.lean`, `FTQCLean/Quantum/GateRobustness/Controlled.lean`,
`FTQCLean/Quantum/GateRobustness/TwoQubitCartan.lean`, `FTQCLean/Quantum/GateRobustness/ControlledExact.lean`,
`FTQCLean/Quantum/GateRobustness/MultiControlled.lean`, `FTQCLean/Quantum/GateRobustness/QuditSwap.lean`,
`FTQCLean/Quantum/GateRobustness/UniversalBound.lean`,
`FTQCLean/Quantum/GateRobustness/Composition.lean`, and
`FTQCLean/Quantum/GateRobustness/RandomRob.lean`:
- `GateRobustness.stateRob_lt_globalRob_eq_sepRob` (`R(ρ(U)) ≤ 379/400 < 1 = R_g(U) = R_s(U)`) and
  `GateRobustness.stateRob_eq` / `GateRobustness.stateRob_exact_lt_globalRob_eq_sepRob`
  (`R(ρ(U)) = 2√2/3 < 1 = R_g(U) = R_s(U)`).
- `VidalTarrach.stateRob_pure_eq`, `VidalTarrach.globalStateRob_pure_eq`,
  `VidalTarrach.stateRob_pure_eq_sum_sqrt_eigenvalues`, and
  `VidalTarrach.globalStateRob_pure_eq_stateRob`: the general Vidal–Tarrach formula
  `R(|ψ⟩⟨ψ|) = R_g(|ψ⟩⟨ψ|) = (∑ s_k)² − 1` for every finite-dimensional pure bipartite state.
- `HarrowNielsen.isCP_iff_choiState_posSemidef`, `HarrowNielsen.isCPTP_iff_isChoiTP`,
  `HarrowNielsen.isSepCPTP_iff_mem_sep_and_refMarg`,
  `HarrowNielsen.isSepCP_add_smul_iff_mix_mem_sep`, `HarrowNielsen.stateRob_le_opSepRob`,
  `HarrowNielsen.globalStateRob_le_opGlobalRob`, and
  `HarrowNielsen.opStateRob_exact_lt_opGlobalRob_eq_opSepRob`: HN's Theorems 1–3, eq. (51),
  eqs. (73)–(74), and the strict separation `2√2/3 < 1 = R_g(U) = R_s(U)` directly on operational
  Kraus-operator quantum operations.
- `HarrowNielsen.stateRob_choiState_cGate`, `HarrowNielsen.opSepRob_cGate_le_one`, and
  `HarrowNielsen.cGate_robustness_eq_one_of_trace_zero`: for every qubit-controlled unitary `C-V`
  on `ℂ² ⊗ ℂ^d`, `R(ρ(C-V)) = √(1 − (‖tr V‖/d)²)`, `R_s(C-V) ≤ 1`, and equality
  `R = R_g = R_s = 1` whenever `tr V = 0`.
- `HarrowNielsen.localUnitary_equiv_robustness`, `HarrowNielsen.robustness_eq_of_unitary_schmidt`,
  `HarrowNielsen.quditSUM_robustness_eq`, `HarrowNielsen.pauliDiag2_robustness_eq`,
  `HarrowNielsen.pauliDiag2_localUnitary_robustness_eq`, and `HarrowNielsen.swap2_robustness_eq`:
  local-unitary invariance, HN Theorem 5, exact robustness `d − 1` for qudit SUM gates
  `HarrowNielsen.quditSUM` for every `d ≥ 1` (both even and odd), exact robustness
  `(∑ ‖c_μ‖)² − 1` for Pauli-diagonal two-qubit gates and all locally equivalent gates, and
  `R = R_g = R_s = 3` for two-qubit SWAP.
- `HarrowNielsen.exists_cartan_decomp`, `HarrowNielsen.twoQubit_robustness_eq`, and
  `HarrowNielsen.twoQubit_robustness_le_three` (`TwoQubitCartan.lean`): full Cartan (KAK /
  Kraus–Cirac) decomposition of every `U ∈ U(4)` via the magic basis and `S³ × S³ → SO(4)`
  surjectivity, giving unconditional HN Theorem 5 `R(ρ(U)) = R_g(U) = R_s(U) ≤ 3` for **every**
  two-qubit unitary `U ∈ U(4)`.
- `HarrowNielsen.stateRob_choiState_cGate_le_opGlobalRob_of_isometry`,
  `HarrowNielsen.half_norm_sub_eigenvalue_le_opGlobalRob_cGate`,
  `HarrowNielsen.cGate_opRob_eq_one_of_opposite_eigenvalues`,
  `HarrowNielsen.cGate_strict_sep_of_opposite_eigenvalues`,
  `HarrowNielsen.cGate_strict_sep_of_diag_opposite`,
  `HarrowNielsen.cGate_strict_sep_of_single_phase`, and
  `HarrowNielsen.cGate_twoQubit_robustness_eq` (`Quantum/GateRobustness/Controlled.lean`), now superseded and
  completed for **every** qubit-controlled unitary `C-V` in every finite dimension `d = |B| ≥ 1` by
  `Quantum/GateRobustness/ControlledExact.lean`:
  - `HarrowNielsen.cGate_opRob_eq` and `HarrowNielsen.cGate_opGlobalRob_eq_opSepRob`: exact
    operational robustness `R_g(C-V) = R_s(C-V) = √(1 − (numRangeDistZero V)²)`, where
    `HarrowNielsen.numRangeDistZero V = inf {‖⟨x|V|x⟩‖ : ‖x‖ = 1} = dist(0, conv(spec V))`.
  - `HarrowNielsen.cGate_stateRob_eq_opGlobalRob_iff` and `HarrowNielsen.cGate_strict_sep_iff`:
    complete coordinate-free characterization of equality (`z = tr(V) / |B|`):
    `R(ρ(C-V)) = R_g(C-V) ↔ star z • V + z • Vᴴ = (2 * ‖z‖²) • 1`.
  - `HarrowNielsen.cGate_strict_sep_of_odd_card` and `HarrowNielsen.cGate_single_phase_exact_rob`:
    for every odd `|B|`, every non-scalar, non-traceless `V ∈ U(B)` gives strict separation
    `R(ρ(C-V)) < R_g(C-V) = R_s(C-V)`; for every single-phase gate `V = diag(λ, 1, …, 1)` (`d ≥ 2`),
    `R_g(C-V) = R_s(C-V) = ‖1 − λ‖ / 2` exactly.
- `HarrowNielsen.stateRob_pure_two_branch_general`, `HarrowNielsen.stateRob_choiState_multiCGate`,
  `HarrowNielsen.multiCGate_opRob_eq`, `HarrowNielsen.multiCGate_strict_sep_of_three_le`,
  `HarrowNielsen.toffoli_strict_sep`, `HarrowNielsen.ccz_strict_sep`,
  `HarrowNielsen.multiCNOT_exponential_sep`, and
  `HarrowNielsen.exists_unitary_stateRob_lt_and_opRob_eq_one`
  (`Quantum/GateRobustness/MultiControlled.lean`): complete solution for arbitrary multi-controlled unitaries
  `multiCGate a₀ V = (1 − |a₀⟩⟨a₀|) ⊗ I_B + |a₀⟩⟨a₀| ⊗ V` on `ℂ^A ⊗ ℂ^B` (`|A| ≥ 2`):
  `R(ρ(C_A-V)) = (2 √(|A| − 1) / |A|) √(1 − (‖tr V‖ / |B|)²)` and
  `R_g(C_A-V) = R_s(C_A-V) = √(1 − (numRangeDistZero V)²)`. For every `|A| ≥ 3` and every
  non-scalar `V ∈ U(B)` (even qubit target `|B| = 2` and `tr V = 0`), strict separation holds;
  already on 3 qubits, both Toffoli (`CCX`) and `CCZ` give `R(ρ) = √3 / 2 < 1 = R_g = R_s`; and
  for `C^k-X` (`k ≥ 2`), `R(ρ(C^k-X)) = 2 √(2^k − 1) / 2^k → 0` exponentially while
  `R_g = R_s = 1`, proving that the separation ratio `R_g(U) / R(ρ(U))` is unbounded.
- `HarrowNielsen.weylDiag_robustness_eq`, `HarrowNielsen.quditSwap_robustness_eq`,
  `HarrowNielsen.quditFracSwap_robustness_eq`,
  `HarrowNielsen.parallelProd_unitary_schmidt_robustness_eq`, and
  `HarrowNielsen.twoQubit_parallelProd_robustness_eq` (`Quantum/GateRobustness/QuditSwap.lean`): exact
  robustness `(∑ ‖c_p‖)² − 1` for Weyl–Heisenberg diagonal unitaries in every dimension `d ≥ 1`,
  exact `R(ρ) = R_g = R_s = d² − 1` for `d`-dimensional `HarrowNielsen.quditSwap`, exact continuous curve
  `(√(cos² θ + sin² θ / d²) + ((d² − 1) / d) |sin θ|)² − 1` for fractional `SWAP` / exchange
  `HarrowNielsen.quditFracSwap` (`e^{i θ SWAP_d}`), and unconditional exact multiplicativity
  `1 + R_s(U₁ ⊗_par U₂) = (1 + R_s(U₁)) (1 + R_s(U₂))` (with `R(ρ) = R_g = R_s`) for parallel
  products of unitary-Schmidt gates and for **every** pair of arbitrary two-qubit unitaries
  `U₁, U₂ ∈ U(4)`.
- `HarrowNielsen.multi_four_phase_polarization`,
  `HarrowNielsen.unitary_robustness_chain_and_universal_bound`,
  `HarrowNielsen.opSepRob_blockDiagGate_le`, `HarrowNielsen.blockDiagGate_orth_robustness_eq`,
  and `HarrowNielsen.opSepRob_diagGate_le` (`Quantum/GateRobustness/UniversalBound.lean`): general
  `4^{|ι|}`-phase polarization identity; unconditional universal feasibility and sharp upper bound
  `0 ≤ R(ρ(U)) ≤ R_g(U) ≤ R_s(U) ≤ min(|A|², |B|²) − 1` for **every** bipartite unitary
  `U ∈ U(A × B)` in every finite dimension (attained by `HarrowNielsen.quditSwap`); universal upper bound
  `R_s(blockDiagGate V) ≤ |A| − 1` for every quantum multiplexor (with exact equality `|A| − 1`
  when the branches are mutually trace-orthogonal); and universal upper bound
  `R_s(diagonal φ) ≤ min(|A|, |B|) − 1` for every bipartite diagonal unitary.
- `HarrowNielsen.cptp_robustness_chain_and_universal_bound`,
  `HarrowNielsen.opGlobalRob_eq_zero_of_isSepCPTP`, `HarrowNielsen.opSepRob_eq_zero_of_isSepCPTP`,
  `HarrowNielsen.opGlobalRob_convex`, `HarrowNielsen.opSepRob_convex`,
  `HarrowNielsen.opGlobalRob_comp_sep_le`, `HarrowNielsen.opSepRob_comp_sep_le`,
  `HarrowNielsen.one_add_opGlobalRob_comp_le`, `HarrowNielsen.one_add_two_mul_opSepRob_comp_le`,
  `HarrowNielsen.one_add_opGlobalRob_compList_le`,
  `HarrowNielsen.one_add_two_mul_opSepRob_compList_le`,
  `HarrowNielsen.not_isSepCP_convex_of_lt_opGlobalRob`,
  `HarrowNielsen.not_isSepCP_convex_of_lt_opSepRob`,
  `HarrowNielsen.exists_cptp_isSepCPTP_convex_of_gt_opGlobalRob`, and
  `HarrowNielsen.exists_sepCPTP_isSepCPTP_convex_of_gt_opSepRob`
  (`Quantum/GateRobustness/Composition.lean`): full operational calculus for **arbitrary** (including
  non-unitary) bipartite CPTP quantum operations `E : OpMap A B`: unconditional feasibility and
  sharp universal bound `0 ≤ R(ρ(E)) ≤ R_s(E) ≤ min(|A|², |B|²) − 1` and
  `0 ≤ R_g(ρ(E)) ≤ R_g(E) ≤ R_s(E) ≤ min(|A|², |B|²) − 1`; zero robustness for separable CPTP
  operations; convexity; separable-CPTP data-processing monotonicity; serial composition
  submultiplicativity `1 + R_g(E₂ ∘ E₁) ≤ (1 + R_g(E₁))(1 + R_g(E₂))` and
  `1 + 2 R_s(E₂ ∘ E₁) ≤ (1 + 2 R_s(E₁))(1 + 2 R_s(E₂))` (plus arbitrary finite-circuit `compList`
  products); and exact adversarial noise thresholds `R_g(E) / (1 + R_g(E))` and
  `R_s(E) / (1 + R_s(E))` (both impossibility below threshold and explicit achievability above
  threshold).
- `HarrowNielsen.randomStateRob_pure_eq`,
  `HarrowNielsen.randomStateRob_pure_attained_and_le_half_card`,
  `HarrowNielsen.opRandomRob_eq_randomStateRob_choiState`,
  `HarrowNielsen.opRandomRob_unitary_attained_and_le`,
  `HarrowNielsen.opRandomRob_twoQubit_le_eight`,
  `HarrowNielsen.opRandomRob_cnot_eq_eight`,
  `HarrowNielsen.opRandomRob_swap2_eq_four`,
  `HarrowNielsen.opRandomRob_quditSwap_eq`,
  `HarrowNielsen.opRandomRob_quditSUM_eq`,
  `HarrowNielsen.opRandomRob_quditFracSwap_eq`,
  `HarrowNielsen.opRandomRob_cGate_eq`,
  `HarrowNielsen.isSepCPTP_depolMix_unitary_iff`,
  `HarrowNielsen.isSepCPTP_depolMix_twoQubit_of_ge_eight_ninths`, and
  `HarrowNielsen.isSepCPTP_iff_forall_ancilla_preserves_sep`
  (`Quantum/GateRobustness/RandomRob.lean`): exact Vidal–Tarrach (1999) eq. (27) pure-state random
  robustness `R_r(|ψ⟩⟨ψ|) = |A| |B| max_{i ≠ j} (s_i s_j) ≤ |A| |B| / 2`; operational random
  robustness `R_r(E) = R_r(ρ(E))` (no state-versus-operation gap for random robustness);
  universal unitary bound `R_r(U) ≤ |A|² |B|² / 2`; Harrow–Nielsen §V.A Proposition 3
  (optimality of `CNOT`: `R_r(U) ≤ 8 = R_r(CNOT)` for every `U ∈ U(4)`, contrasting with
  `R_r(SWAP) = 4`); exact qudit and controlled formulas (`d²` for `HarrowNielsen.quditSwap`, `d³`
  for `HarrowNielsen.quditSUM`, `d³ |sin θ| √(cos² θ + sin² θ / d²)` for
  `HarrowNielsen.quditFracSwap`, and `2 |B|² √(1 − (‖tr V‖ / |B|)²)` for `C-V`); exact
  global-depolarizing operation-separability iff threshold `p ≥ R_r(U) / (1 + R_r(U))` (`≥ 8/9`
  uniformly for every `U ∈ U(4)`); and the Harrow–Nielsen §II / Theorem 3 operation-separability
  theorem with arbitrary finite local ancillas (`IsSepCPTP E` iff `I_{RA} ⊗ E_{AB} ⊗ I_{RB}`
  preserves `VidalTarrach.Sep (RA × A) (RB × B)` for all finite nonempty ancillas `RA, RB`).

Not proved in Lean: whether `R_g(U) < R_s(U)` can ever occur for a general non-controlled
bipartite unitary `U`, exact closed-form formulas for arbitrary non-unitary channels `E` or
generic non-controlled, non-unitary-Schmidt unitaries in local dimension `d ≥ 3`, and the
finite-precision bit-complexity part of Harrow–Nielsen Theorem 4.
