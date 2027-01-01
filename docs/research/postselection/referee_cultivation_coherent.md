# Referee report (statement level): coherent unitary noise on the `Z`-flagged `d = 3` check

Date: 2026-12-25. Reviewed, on `claude/eager-pasteur-1slsni`:
- `CheckCoherentUnitary.coherent_unitary`, and the chain below it:
  `CheckCoherentPhys.coherent_phys` and `CheckCoherent.coherent_bound`
  (all in `FT/Postselection/`);
- the summary of `docs/research/postselection/cultivation_coherent_circuit.md`.

**Verdict: correct as stated.** The noise model is a natural model of memoryless coherent gate
errors for Fig. 8, and the locations cover every fault term of `flagged_bound`. The wrong
component is an amplitude of wrong magic normalized by `‖m̄‖`, and the `q³` order is right. The
constant `e·954³` is loose by a factor of about 16 from the combinatorics alone, and probably by
much more. The list of limits is complete, apart from two items I add below.

## (1) The noise model and the coverage

**`physLocs`.** At each of the 14 fault positions of `layout` it has:
- one location per CNOT of the preceding layer, on its 2 qubits;
- one location per other live qubit (flags excluded at `(true, 0)`), on 1 qubit;
- at `(true, 0)` (after the first `T` layer) and at `(false, 16)` (before the last), one extra
  location per data qubit, for the `T` gate errors.

**`coherent_unitary`** puts an arbitrary unitary `U_ℓ` on each location:
- `U_ℓ` is supported on the qubits `Sq ℓ` of the location (`IsSupportedOn`);
- every Pauli coefficient `tr(σ_v U_ℓ)/2^15`, `v ≠ 0`, has modulus at most `q`. The trace is over
  15 qubits, so this is exactly the coefficient of `σ_v` in the Pauli expansion of `U_ℓ`.

This is the standard memoryless coherent model:
- a gate error as a unitary after the ideal gate, on the gate's qubits;
- idle errors on single qubits;
- `T` gate errors (over-rotations `e^{iεZ}`, or any single-qubit unitary) on the data next to the
  `T` layers.

`coef_zero` and `exists_fault` show that the nonzero Pauli terms of `U_ℓ` are exactly the fault
terms of its location, up to phase. So the expansion is derived, not assumed. `norm_a_le` gives
`‖a_ℓ‖ ≤ 1` from unitarity.

**Coverage.** Every term of `FlaggedCertificate.faults` lies in some location at its position:
- a single Pauli on a qubit of a CNOT of that layer belongs to the CNOT location, whose 15 terms
  are 3 + 3 singles and 9 doubles;
- other singles belong to the idle location;
- doubles belong to their CNOT.

So `coherent_unitary` covers at least the fault set of `flagged_bound`, plus the 14 `T`
locations with `X`, `Y`, `Z`. The count is `M = 912 + 14·3 = 954`, against
`926 = 912 + 14` in `coherent_phys`, where those locations carry `Z` only. Correct.

Two locations at the same position may share a qubit: an idle location and a `T` location on a
data qubit. Their product, in the fixed order of `Fin Lp`, is again of the required form. That
does no harm.

## (2) The wrong component and the normalization

For fixed unitaries the output `outL (circ posP U)` is a **pure** vector:
- the accepted data output after the postselections on the root, the partners and the flags;
- divided by the factor 64 of the partner postselection;
- not divided by the acceptance probability.

For every code vector `φ ⊥ m̄`, `|⟨φ, out⟩| ≤ e (954q)³ ‖φ‖ ‖m̄‖`. With `out ∅ = m̄`
(`out_empty`), this bounds the amplitude of wrong magic in the accepted, unnormalized state,
relative to the norm of the ideal output. That is what the docstring says.

To bound the *fraction* of wrong magic in the normalized accepted state one also needs a lower
bound on the accepted norm. `flagged_relative` provides one for the Pauli-expansion form. For
`coherent_unitary` it would follow in the same way, from `accepted_close_of`, but it is not stated.

## (3) The order and the constant

The bound is `Σ_{choices with ≥ 3 non-identity terms} Π|coef| · ‖φ‖ ‖m̄‖ ≤ e (Mq)³ ‖φ‖ ‖m̄‖`. It
holds because choices with at most two terms leave no wrong component (`pair_ok`, `singles_ok`) and
because of `tail_sum`. The order `q³` is attained (`wrong_triple`). Correct.

**The constant.** The terms of exactly three are at most `Σ_{3 locations} Π #tm ≤ M³/6`. A direct
count therefore gives about `C(954, 3) q³ ≈ 1.4·10⁸ q³`, against `e·954³ ≈ 2.4·10⁹`, a factor of
about `6e ≈ 16`.

Only *harmful* triples contribute, and each contributes at most about `‖m̄‖/2`. For the
over-rotations alone 28 of the 364 triples are harmful (about 8 %). If a similar fraction holds
for all locations, the true constant is two to three orders of magnitude below `e·954³`. The
summary's remark that "a sharp constant needs the number of harmful triples, which is not
computed" is accurate.

## (4) The limits

The summary's common limits are:
- one round;
- exact magic input;
- ideal Clifford gates, root `MX` and reset, partner `MX` and flag `M`, modelled as matrices and
  postselection;
- noise at fixed positions after the layers, with a measurement error as a Pauli (here a
  unitary) before the measurement;
- uniform `T` layers, for which the referee's argument is written down but not proved;
- no model of the input preparation and the final stabilizer measurements;
- normalization against `‖m̄‖`.

Two should be added for `coherent_unitary`:
- **Unitary, memoryless noise on the system only.** There is no environment, so stochastic,
  dissipative or non-Markovian noise is not covered by this theorem. Pauli-stochastic noise is in
  `flagged_bound`. Mixtures of unitaries would follow by convexity, which is not stated.
- **Only the amplitude bound.** The fraction of wrong magic in the *normalized* accepted state
  needs the accepted-norm lower bound, which exists for the Pauli form and not for this one.

## Requested changes (optional)
1. State the two limits above in the summary and in the docstring of `coherent_unitary`.
2. Note the factor `≈ 16` between `e·M³` and the count `C(M, 3)`, as the cheapest improvement of
   the constant.

I did not rebuild these modules.
