# Referee report (statement level): `FTQCLean/FT/MeasurementFreeNoGo.lean`

Date: 2026-12-25. Reviewed: `exists_pauli`, `exists_state`, `clifford_ne_tGate`,
`mixture_ne_tGate` and `monomial_ne_hadamard`, on `claude/eager-pasteur-1slsni`, with the
definitions they use:
- `anc`, `gate`, `Preserves`;
- `Clifford` (`Clifford/Matrix/Group.lean`);
- `partialTrace`, `tensorOp` (`Quantum/BoundMagic`);
- `traceDistance` (QICLean).

**Verdict: correct as stated.** The definitions are the standard ones, the constants mean what the
docstrings say, and the mixture covers measurement-free schemes with classical randomness that
does not depend on the data. The attribution to Jozsa–Van den Nest is fair as "the mechanism",
with one nuance on what their paper actually states.

## The definitions

- **`anc U σ`** is `ρ ↦ partialTrace (U · tensorOp ρ σ · U†)`.
  - `tensorOp A B` is `A ⊗ B` on the joint register `ι ⊕ κ`.
  - `partialTrace` sums `ρ((a, s), (b, s))` over the ancilla configurations `s`, that is
    `Tr_κ`.
  - So `anc U σ` is the channel `ρ ↦ Tr_anc U(ρ ⊗ σ)U†`.
  - `σ` is any state (`PosSemidef`, trace 1) of the ancilla register. It may be mixed, entangled
    among the ancillas, or contain magic states. It is in a product with the data, as it must be
    for a channel on the data.
  - `preserves_anc` shows that the map preserves trace and Hermiticity for unitary `U`.
- **`Clifford (ι ⊕ κ)`** is `Subgroup.normalizer` of the range of `Pauli.toUnitary` in the
  unitary group of the **joint** register (Gottesman, Def. 6.1). This is the real Clifford group,
  phases included. Every circuit of `H`, `S` and CNOT gates on data and ancillas lies in it.
- **`traceDistance ρ σ = Re tr |ρ − σ| / 2`**, the usual `½‖ρ − σ‖₁`. The constants
  `1/(2√2) ≈ 0.354`, `(1 − 1/√2)/2 ≈ 0.146` and `1/2` are therefore trace distances in the usual
  normalization, where the maximum is 1.

## The statements

- **`exists_pauli`.** In the Heisenberg picture `tr(P_v · anc U σ ρ) = μ tr(P_w ρ)`, with
  `‖μ‖ ≤ 1`. That is: `U† (P_v ⊗ 1) U` is a single Pauli `P_w ⊗ P_u` up to phase, and
  `μ = tr(P_u σ)` up to phase. This is the standard Clifford propagation, and it holds for every
  ancilla state.
- **`exists_state`** turns a gap in the expectation of an observable `Q` with `Q² = 1` into a
  trace distance, through `|tr(Q(ρ − ρ′))| ≤ 2 δ(ρ, ρ′)`. Its normalization `δ · 2^n` is the usual
  one for `M/2^n`.
- **`clifford_ne_tGate`.** The `T` gate maps `X` to `(X ± Y)/√2`, which is not a multiple of one
  Pauli. A short computation confirms that the bound is plausible: the best a single `μ P_w` can
  do leaves a distance of at least about 0.38 for the worst `P_w`. The proved `1/(2√2)` is
  consistent with that and is stated for an explicit state. Correct.
- **`mixture_ne_tGate`.** Any convex combination `Σ_k p_k anc(U_k, σ_k)`, with Clifford `U_k`,
  ancilla states `σ_k` and probabilities independent of the data, keeps a distance of at least
  `(1 − 1/√2)/2`.
  - This covers every measurement-free scheme of Clifford gates with any ancilla preparation and
    classical randomness.
  - Coherent "quantum control" inside a Clifford circuit is already covered by the single-`U`
    case.
  - What is excluded is exactly a choice that depends on the data, which requires a measurement,
    and non-Clifford unitaries.
- **`monomial_ne_hadamard`.** If `U` is a generalized permutation matrix (CNOT, `CZ`, `CCZ`, `T`,
  `X`), then `U†(Z_j ⊗ 1)U` is diagonal, so its partial expectation against `σ` is diagonal on the
  data. The Hadamard gate maps `Z` to `X`, which is off-diagonal. The bound `1/2` is plausible and
  proved.

**What the conclusion supports.** The docstring's summary is that injection and distillation give
a `T` gate only with data-dependent operations (measurement) or a non-Clifford gate in its place.
This matches the library's measurement-free constructions, which use Toffoli or `CCZ` instead of
measured feedback.

## The attribution

Jozsa and Van den Nest, arXiv:1305.6190, classify Clifford circuits by:
- strong or weak simulation;
- basis-state or product-state inputs;
- adaptive or non-adaptive measurements;
- single-line or multi-line outputs.

Their abstract states that a classically simulatable class "yields universal quantum computation
if extended by a purely classical additional ingredient": adaptivity. The non-adaptive,
product-input, single-line case is simulated through the Pauli propagation of `exists_pauli`.
That is "the same mechanism".

The nuance: their paper is about simulation complexity, not about distances between channels. It
does not state the distance bounds, and it assumes product inputs, while `σ` here is arbitrary.
"Folklore, mechanism as in Jozsa–Van den Nest; the bounds are not taken from there", which is
what the docstring says, is accurate. One could add that the no-go is the channel-level form of
the observation that magic-state injection needs an adaptive correction.

## Requested changes (optional)
1. Say in the docstring that `σ` is in a product with the data (necessarily, for a channel), but
   arbitrary otherwise, including entangled ancillas.
2. Say that coherent control inside a Clifford `U` is covered, so only a data-dependent choice,
   which needs a measurement, escapes the no-go.

I did not rebuild this module.
