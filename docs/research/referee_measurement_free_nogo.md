# Referee report (statement level): `FTQCLean/FT/Limits/NoiseThreshold/MeasurementFreeUniversality.lean`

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
  Pauli. The best single `μ P_w` is `P_w = X` with `μ = 1/√2`. It leaves `Y/√2`, of norm `1/√2`, and
  so a distance of `1/(2√2)` through this observable. So the proved constant is exactly what this
  argument can give. Correct.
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

---

# Addendum (2026-12-25): `MeasurementFree/CoherentNoise.lean` (statement level)

Reviewed: `MNoise`, `wrongProb`, `wrongProb_tower_le`, `exists_level_wrongProb` and
`thresholdRate_coherent`, on `claude/eager-pasteur-1slsni`.

**Verdict: correct as stated.** The noise model is genuinely coherent and non-Markovian, the
outcome probability is taken on the right register, the comparison with the tower with
measurements is fair as a comparison of proved thresholds, and the limits are complete up to two
small additions.

## The noise model

`MNoise D H q` assigns an operator `V l` to each location `l`, acting on configurations ⊗ bath
(`Op (St Q K) H`), with these conditions:
- `V l` is a contraction (`‖V l‖ ≤ 1`).
- The ideal part `G l` performs the ideal location on the configurations, with **any** action on
  the bath.
- The rest, `V l − G l`, changes only the bits of the location (and the bath), and has norm
  at most `q`.

The bath `H` is one normed space for all locations and is never renewed. So faults can be
correlated in space and time through it, and it can be infinite-dimensional. The initial vector
`ψ₀` has bath component arbitrary and is supported on the all-zero configuration; it need not
even be normalized, since the bound scales with `‖ψ₀‖`.

A unitary or Hamiltonian evolution of computer and bath per location (a time-ordered exponential)
is an instance, with `G` its no-fault part. So "any bath state, any bath unitary or Hamiltonian,
amplitude `q` per location" is right. `MNoise.sum_pathOp` gives the expansion over fault paths
with `IsLocallyBounded … q`. This is Gottesman's Lemma 15.6 setting.

## The wrong-outcome probability

`wrongProb D o ψ = Σ_{s : readout(s.r) ≠ o} ‖ψ s‖²`. Here `ψ s ∈ H` is the bath vector attached to
the configuration `s`. For a Hilbert space `H`, this is the probability, with the bath traced out,
that a reading of the **final readout register** `r` disagrees with the ideal outcome
`o = C.outcome (no faults)` of the unencoded circuit. The register and the target are the right
ones.

For a general normed `H` the theorem still holds, but the quantity is only a probability when `H`
is a Hilbert space. The docstring could say that it is meant for an inner-product bath.

The bound `(((1 + p_m)^T − 1) ‖ψ₀‖)²` is the square of the norm of the bad part:
- `T = #C.L`, the number of locations of the **unencoded** circuit;
- `p_m = (532896 q)^{2^m}/532896` (`levelRate_eq`).

`exists_level_wrongProb` turns this into "below `1/532896`, as small as one likes from some level
on". Both statements match the docstring.

## The constants and the comparison

The threshold has the form `1/(2·C(A,2)·4²)`:
- `A = 183`: `C(183, 2) = 16 653`, and `2 · 16 653 · 16 = 532 896` (`truncConst_eq`);
- `A = 27`: `C(27, 2) = 351`, and `2 · 351 · 16 = 11 232`.

The ratio is 47.4, the "about 47 times smaller" of the docstring.

The comparison is fair as stated. It is the same code, the same noise model and the same
Theorem 15.5 bound, with only the size of the extended rectangle changing, because coherent
majority votes replace measured syndromes. Both numbers are *proved* lower bounds on the
threshold from the same counting, not the true thresholds. The docstring could add this, so that
"47 times smaller" is not read as a statement about actual performance. The stochastic figure
`1/16653 = 1/C(183, 2)` is consistent with the same counting without the factor `2·4²` of the
coherent truncation.

## The limits

The docstring lists:
- ideal gates that map basis states to basis states, on at most three bits;
- arbitrary noise on the bits of a faulty location;
- all bits starting at 0;
- a fault-free final readout;
- gates that are not local in space;
- resets that need a bath absorbing the old values, infinite-dimensional for isometries.

These are the restrictions. Two more could be added:
- The computation is classical (bits and reversible gates). It is not a quantum computation, as
  the title says.
- The bound concerns a single readout at the end. It is not a guarantee for intermediate states.

## Requested changes (optional)
1. `wrongProb`: note that it is a probability for a Hilbert-space bath.
2. Comparison paragraph: "proved thresholds from the same counting".

I did not rebuild this module.
