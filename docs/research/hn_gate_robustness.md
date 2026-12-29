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
`FTQCLean/Quantum/HarrowNielsenControlled.lean` now proves the general invariant-subspace
compression bound `R(ρ(C-V')) ≤ R_g(C-V)` and spectral-diameter bound `‖λ − μ‖ / 2 ≤ R_g(C-V)`,
yielding exact strict separation `R(ρ(C-V)) < 1 = R_g(C-V) = R_s(C-V)` for every non-traceless
unitary with opposite eigenvalues (covering all three `d = 3` examples and every non-traceless
reflection in every `d ≥ 3`) as well as strict separation `R(ρ(C-V)) < ‖1 − λ‖ / 2 ≤ R_g(C-V)`
for every nontrivial controlled-phase gate `V = diag(λ, 1, …, 1)` in every `d ≥ 3`. The qudit SUM
gate `|a, b⟩ ↦ |a, b + a mod d⟩` does satisfy Theorem 5 for every `d ≥ 1` (both even and odd)
via the discrete chirp unitary Schmidt decomposition proved in
`FTQCLean/Quantum/HarrowNielsenThm5.lean`, giving `R(ρ(SUM_d)) = R_g(SUM_d) = R_s(SUM_d) = d − 1`.

Status: proved in Lean across `FTQCLean/Quantum/GateRobustness.lean`,
`FTQCLean/Quantum/VidalTarrach.lean`, `FTQCLean/Quantum/HarrowNielsenOps.lean`,
`FTQCLean/Quantum/HarrowNielsenThm5.lean`, and `FTQCLean/Quantum/HarrowNielsenControlled.lean`:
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
- `HarrowNielsen.stateRob_choiState_cGate_le_opGlobalRob_of_isometry`,
  `HarrowNielsen.half_norm_sub_eigenvalue_le_opGlobalRob_cGate`,
  `HarrowNielsen.cGate_opRob_eq_one_of_opposite_eigenvalues`,
  `HarrowNielsen.cGate_strict_sep_of_opposite_eigenvalues`,
  `HarrowNielsen.cGate_strict_sep_of_diag_opposite`,
  `HarrowNielsen.cGate_strict_sep_of_single_phase`, and
  `HarrowNielsen.cGate_twoQubit_robustness_eq`: invariant-subspace compression bound,
  spectral-diameter lower bound `‖λ − μ‖ / 2 ≤ R_g(C-V)`, conceptual (certificate-free) exact
  strict separation `√(1 − (‖tr V‖/d)²) < 1 = R_g(C-V) = R_s(C-V)` for every non-traceless
  unitary with opposite eigenvalues, strict separation `R(ρ(C-V)) < ‖1 − λ‖ / 2 ≤ R_g(C-V)`
  for every nontrivial controlled-phase gate `V = diag(λ, 1, …, 1)` in every `d ≥ 3`, and
  sharpness at `d = 2` (`R = R_g = R_s = √(1 − (‖tr V‖/2)²)` for every `V ∈ U(2)`), establishing
  `d = 3` (`ℂ² ⊗ ℂ³`) as the exact minimal target dimension for strict separation among
  qubit-controlled unitaries.
Not proved in Lean: exact `R_g(C-V)` for general `V` outside the opposite-eigenvalue and
single-phase families; the Cartan decomposition of arbitrary `U ∈ U(4)` into Pauli-diagonal form.
