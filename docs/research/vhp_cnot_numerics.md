# The bi-entangling threshold of the noisy CNOT: numerics (now proved)

Setting (VHP, arXiv:quant-ph/0408076, §III): a CNOT followed by independent depolarizing noise
`p` on each output qubit. VHP call an operation bi-entangling when its Choi state is a convex
combination of states that are separable across the cuts `A1A2|B1B2` (separable operations),
`A1B2|A2B1` (separable after swap) and `A1B1|A2B2` (entanglement breaking). They show the noisy
CNOT is bi-entangling for `p ≥ 2/3` and leave the optimal `p` open (quote in
`threshold_simulability_survey.md`).

Scripts: `docs/research/scripts/vhp_cnot/`.

## Result: `p_B = (8 − 2√6)/5 ≈ 0.6202041`

**Proved in Lean:** `Clifford.BiEntanglingCNOT.noisyChoi_mem_biEnt_iff` in
`FTQCLean/Clifford/NoisyGates/BiEntanglingCNOT.lean`. For every `p ≤ 1`, the Jamiołkowski state
of the noisy CNOT (VHP eq. (17)) is bi-entangling (VHP eq. (2)) exactly when `p ≥ (8 − 2√6)/5`.
The numerics below led to the certificates used in the proof.

### Lower bound: witness

A decomposable witness from the dual of the PPT-mixture SDP (SCS, eps 1e-10). In the Pauli basis,
up to scale,

`W = ½ Π − |ψ⟩⟨ψ|`, with `Π = (1 + Z_{A2} X_{B2} Z_{A1} X_{B1})/2`,

where `ψ` is the Choi state of the CNOT. The operator `Z_{A2} X_{B2} Z_{A1} X_{B1}` is one of its
stabilizers.

`tr(W J_p) = −(5p² − 16p + 8)/16` exactly, which is proportional to `p² − (16/5)p + 8/5`. Its root in `[0, 1]` is `(8 − 2√6)/5`.
Below that root, `tr(W J_p) < 0`, while `tr(Wσ) ≥ 0` for every `σ` that is separable (indeed PPT)
across any of the three cuts.

Pen-and-paper proof idea for `tr(Wσ) ≥ 0` on product states `a ⊗ b` across a cut:

1. Split `a` and `b` into the ±1 eigenspaces of the local parts of the stabilizer, `g_X` and
   `g_Y`. Then `tr(Π a⊗b)` equals `|a₊|²|b₊|² + |a₋|²|b₋|²`.
2. `|⟨ψ|ab⟩| ≤ s₊|a₊||b₊| + s₋|a₋||b₋|`, where `s_±` are the largest Schmidt coefficients of the
   blocks of `ψ`.
3. By Cauchy–Schwarz it suffices that `s₊² + s₋² ≤ ½`.

On each cut `s₊² + s₋² = ½` exactly, with `(s₊, s₋) = (1/√2, 0)` for the separable cut and
`(½, ½)` for the swap and EB cuts. There are no cross terms between the ± blocks.

The Lean proof uses an equivalent decomposable form instead: `4W = uu† + Γ_c(Σ vv†)` with
integer vectors for each cut.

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

Each twirled atom has reference marginal `I/4` (checked numerically for the 10 atoms of the
Lean certificate). So each part of the decomposition is the Jamiołkowski state of a
trace-preserving map of its class: separable, separable after a swap, or entanglement breaking.
The definition in eq. (2) does not require this, but it holds.

The decomposition is not unique. An independent LP (referee report, on another branch) found a
9-atom decomposition at `p_B` (5 separable, 2 swap, 2 EB) with weights in `ℚ(√6)`.

### Interval

The two bounds agree to `10⁻⁵`. This settles numerically VHP's question:

`p_B = (8 − 2√6)/5 ≈ 62.02%`, against VHP's 2/3.

Monotonicity holds: local depolarizing on the output qubits preserves each separability cone, so
the noisy CNOT is bi-entangling exactly for `p ≥ p_B`.

## Not established

Bi-entangling is VHP's sufficient condition for classical simulability. Below `p_B` the noisy
CNOT may still be classically simulable by other methods; this is not addressed.
