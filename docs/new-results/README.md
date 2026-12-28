# New results

Notes on results that answer questions left open in early papers on fault tolerance. Each note
states its theorems with all hypotheses, compares them with prior work and lists what is not
proved. None has been refereed. The notes and the Lean files were written in December 2026 by AI
agents working for the owner of the repository; the Lean files they cite build without `sorry` and depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

| Note | Question | Lean | What is proved in Lean |
| --- | --- | --- | --- |
| [bgh-dephasing.tex](bgh-dephasing.tex) | Ben-Or, Gottesman, Hassidim (arXiv:1301.1995): can the `O(n^3)` storage time under dephasing without fresh qubits be improved? | `FT/Assumptions/DephasingStorage*.lean`, `PauliThreeWeightDecay.lean`, `UnitalQubitClassification.lean` | `(1 + 2pT) I_c ≤ n log 2 - S(ρ₀)` for arbitrary unital operations (`storage_bound_unital`), coherence budget (`coherence_budget_unital`), entanglement-fidelity and space-time volume bounds `m(1 + 2pT) ≤ 5n` (`storage_fidelity_bound_unital`, `spacetime_volume_bound`), the Hilbert–Schmidt gap example (`hilbertSchmidt_gap_example`), matching achievability `T = Ω(n / (p log(n/ε)))` (`storage_achievability_asymptotic`), exponential storage with reset (`reset_exponential_storage_exp`), the King–Ruskai normal form and complete classification of all unital qubit channels (`kingRuskai_normalForm`, `unitalQubitChannel_classification`), and all three qudit cases (`qudit_indefinite_storage_of_nonabelian`, `qudit_storage_bound_dephasing_cp`, `qudit_storage_time_lt_log_succ_div_cp`). Only the sharp constant `4p(1-p)` (via Gao–Zhao) is on paper. |
| [twirled-hamiltonian.tex](twirled-hamiltonian.tex) | Aliferis–Gottesman–Preskill §11, Ng–Preskill: thresholds for Hamiltonian noise are conditions on amplitudes, not probabilities | `FT/Assumptions/TwirledHamiltonian*.lean` | With ideal Pauli twirls, `P(S ⊆ faults) ≤ ∏ ε²` for any bath with memory (constant 1, optimal); Steane-tower amplitude threshold `1/573`; a counterexample for Pauli-dependent twirl noise. |
| [percolation-upper-bounds.tex](percolation-upper-bounds.tex) | Aharonov (quant-ph/9910081): upper bounds on the threshold from percolation, with measurement and feedforward | `FT/PercolationUpperBound*.lean` | Non-backtracking cluster bound, entanglement-breaking splits of Pauli channels (weight `2 p_err`), the fidelity bound, assembled with the coupling as a hypothesis. |
| [leakage-surface.tex](leakage-surface.tex) | Aliferis–Terhal (quant-ph/0511065), Fowler: no threshold theorem for topological codes with leakage; DKLP: the region `p ≠ q` | `FT/Counting/LeakageThreshold.lean` | A memory threshold for the toric extraction circuit with leakage of bounded lifetime `ℓ`, for Pauli-mixture leakage, degrading as `ℓ⁻⁴`. The anisotropic region is on paper. |
| [postselection-local-stochastic.tex](postselection-local-stochastic.tex) | Aliferis–Gottesman–Preskill (quant-ph/0703264): postselection under correlated noise; Knill: are postselected thresholds higher? | `FT/Threshold/Postselection*.lean` | Global postselection fails under local stochastic noise; witnessed retries stay local stochastic at rate `p/(1-q)`; a threshold for gap postselection. |
| [knill-c4c6-threshold.tex](knill-c4c6-threshold.tex) | Knill (quant-ph/0410199): can the thresholds of the C4/C6 scheme be proven? | `FT/KnillCounted*.lean` | The library's adversarial threshold for the scheme improves from `10⁻⁴²` to `10⁻¹³`; this counting method cannot exceed `1.29 × 10⁻⁴`. |
| [bgh-log-clifford.tex](bgh-log-clifford.tex) | Can the `log(n/ε)` gap between the storage bound `O(n / p)` and the construction be closed, for Clifford protocols? | `FT/Assumptions/DephasingStorageClifford.lean` | Not closed. The product rules for the frame law (`δ(P∗Q) ≤ δ(P)δ(Q)`, `β(P∗Q) ≤ β(P)β(Q)`, one column exactly) and the telescoping `T log(cpT/8ε) ≤ CE/p` from a per-step entropy–damage inequality, which is a hypothesis. On paper: the frame reduction, a counterexample to the Λ form of that inequality, and the conditional `Θ(n / (p log(n/ε)))`. |
| [bgh-log-general.tex](bgh-log-general.tex) | The same gap for general quantum protocols | `FT/Assumptions/DephasingStorageGeneral.lean` | Not closed. The Pauli–Helstrom functional (monotone under channels, exact under logical mixing, `Λ_X + Λ_Y + Λ_Z ≤ 2(1 - F)`) and `T log(cpT/2ε) ≤ C((n+1) log 2 - S(ρ₀))/p` from a windowed entropy–damage inequality, which is a hypothesis. On paper: a computer-assisted counterexample to the per-step form as `p → 0`, the spin-coherent erasure formula, and the conditional `Θ(n / (p log(n/ε)))`. |

The main theorems of the BGH storage bound, the twirled Hamiltonian noise and the leakage
threshold are also stated as comparator challenges in
[`comparator/`](../../comparator/README.md): `lake comparator` checks that each library theorem
proves a statement written against definitions only, with the three standard axioms.

For library theorems that strengthen their cited source statements (and counterexamples to
published conjectures), see [`docs/strengthenings.md`](../strengthenings.md) and
[`docs/research/results_by_importance.md`](../research/results_by_importance.md).
