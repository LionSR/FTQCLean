# The bi-entangling threshold of the noisy CNOT: numerics

Setting (VHP, arXiv:quant-ph/0408076, §III): a CNOT followed by independent depolarizing noise
`p` on each output qubit. VHP call an operation bi-entangling when its Choi state is a convex
combination of states that are separable across the cuts `A1A2|B1B2` (separable operations),
`A1B2|A2B1` (separable after swap) and `A1B1|A2B2` (entanglement breaking). They show the noisy
CNOT is bi-entangling for `p ≥ 2/3` and leave the optimal `p` open (quote in
`threshold_simulability_survey.md`).

Scripts: `docs/research/scripts/vhp_cnot/`.

## Result (numerical): `p_B = (8 − 2√6)/5 ≈ 0.6202041`

### Lower bound: witness

A decomposable witness from the dual of the PPT-mixture SDP (SCS, eps 1e-10). In the Pauli basis,
up to scale,

`W = ½ Π − |ψ⟩⟨ψ|`, with `Π = (1 + Z_{A2} X_{B2} Z_{A1} X_{B1})/2`,

where `ψ` is the Choi state of the CNOT. The operator `Z_{A2} X_{B2} Z_{A1} X_{B1}` is one of its
stabilizers.

`tr(W J_p)` is proportional to `p² − (16/5)p + 8/5`. Its root in `[0, 1]` is `(8 − 2√6)/5`.
Below that root, `tr(W J_p) < 0`, while `tr(Wσ) ≥ 0` for every `σ` that is separable (indeed PPT)
across any of the three cuts.

Pen-and-paper proof idea for `tr(Wσ) ≥ 0` on product states `a ⊗ b` across a cut:

1. Split `a` and `b` into the ±1 eigenspaces of the local parts of the stabilizer, `g_X` and
   `g_Y`. Then `tr(Π a⊗b)` equals `|a₊|²|b₊|² + |a₋|²|b₋|²`.
2. `|⟨ψ|ab⟩| ≤ s₊|a₊||b₊| + s₋|a₋||b₋|`, where `s_±` are the largest Schmidt coefficients of the
   blocks of `ψ`.
3. By Cauchy–Schwarz it suffices that `s₊² + s₋² ≤ ½`.

This has to be checked cut by cut; the EB cut gives `s₊ = s₋ = 1/2`.

### Upper bound: explicit decomposition

An LP over products of the 60 two-qubit stabilizer states across the three cuts is feasible for
all `p ≥ 0.62020` (bisection: infeasible at 0.6201937, feasible at 0.6202051).

After twirling over the stabilizer group of `ψ`, the decomposition at `p*` uses 12 twirled
stabilizer-product atoms:

- 8 for the separable cut,
- 1 for the swap cut,
- 3 for the entanglement-breaking cut.

The weights are in `ℚ(√6)`. The target coefficients are `tr(g J_p) = ε_g (1 − p)^w`, with
`w ∈ {0, 1, 2}` the weight of `g` on the output qubits.

### Interval

The two bounds agree to `10⁻⁵`. This settles numerically VHP's question:

`p_B = (8 − 2√6)/5 ≈ 62.02%`, against VHP's 2/3.

Monotonicity holds: local depolarizing on the output qubits preserves each separability cone, so
the noisy CNOT is bi-entangling exactly for `p ≥ p_B`.

## Not established

All of the above is numerical. The exact certificates (the witness proof cut by cut, and the
exact weights in `ℚ(√6)`) are to be written and proved in Lean.

Bi-entangling is VHP's sufficient condition for classical simulability. Below `p_B` the noisy
CNOT may still be classically simulable by other methods; this is not addressed.
