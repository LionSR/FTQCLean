# Referee report: Toom's rule on the 4D toric code as a measurement-free local circuit

Date: 2026-12-25. Reviewed: `docs/research/dklp_measurement_free.md` and
`docs/research/scripts/dklp_measurement_free_check.py`, on `claude/eager-pasteur-1slsni`. My own
state-vector check is `docs/research/scripts/referee_dklp/lemma1_state_vector.py`.

**Overall verdict: correct.** The theorem holds as stated: there is a threshold under local
stochastic Pauli noise on every location, by reduction to `threshold_toomRule`. The constants can
be sharpened substantially (claim 4). The scope limits stated in the note are real and correctly
stated: Pauli noise only, perfect encoding, `L` fault-free final rounds, fresh ancillas.

## (1) The fault-free circuit implements Toom's update in both sectors: correct

**First sector.**
- `a_l` starts in `|+⟩`. The CNOTs from `a_l` onto the six faces implement controlled-`X_l`.
- On a Pauli-error code state, an eigenstate of `X_l` with eigenvalue `(−1)^{s_l}`, this leaves
  `a_l` in `|±⟩`, and `H` gives `|s_l⟩`.
- `CCZ(a_l, a_l', f)` applies `Z_f^{s_l s_l'}`. With `l, l'` the forward edges `(v,{i})`,
  `(v,{j})` of `f = (v,{i,j})`, this is `toomRule` (`Dim/Model.lean`: `∏ i ∈ S, s (v, {i})`).

**Second sector.**
- `b_c` starts in `|0⟩`, the CNOTs run from the faces into `b_c`, and `CCX` applies `X_f`.
- The controls `ctrl2(f, k) = dual(ctrl1(dual f, k))` are the 3-cells `(v, {i}ᶜ)` for `i ∉ S`.
  This matches `coerrors`: `dual (correction toomRule (dual …))` with `dualCell c = (−c.1, c.2ᶜ)`.

**Checks.**
- The incidence used for `∂` in the script, edge `(v,i)` to faces `(v,{i,j})` and
  `(v−e_j,{i,j})`, is the boundary incidence.
- The fault-free runs of the script's test (b) give `N = M = 0`. That is exactly one step of
  `errors` and `coerrors`.
- The layering is valid: every qubit is in at most one gate per step. I checked the colour table
  `c(i,j)` and the three perfect matchings by hand, and the script asserts it.

## (2) No kickback from CCZ/CCX under Pauli faults: correct

The argument (Lemma 1):
- Every fault before step 7 is a Pauli fault and can be pushed through the Clifford part
  (preparation, CNOT, `H`).
- The code-state data are an eigenstate of every `X_l`, so after step 7 every ancilla is in a
  computational basis state `|x_l⟩`, up to a Pauli frame on the data.
- `CCZ(a, a', f)` on `|x x'⟩ ⊗ D|ψ⟩` equals `|x x'⟩ ⊗ Z_f^{x x'} D|ψ⟩` for **every** data
  operator `D`.

The specific cases raised by the coordinator:
- **An `X` or `Z` fault on an ancilla mid-extraction.**
  - A `Z` on `a_l` stays on the control and flips the value after `H`. It is counted in `M_l`.
  - An `X` on `a_l` is copied to the remaining target faces. It is a second-sector error, and is
    counted in `C'(f)` through the `a_l` locations of steps 0–6.
  - After `H`, the ancilla is still in a basis state.
  - During steps 8–10, a `Z` on an ancilla is a global phase. An `X` flips the value and changes
    the `CCZ` action, counted in `C(f)` through the controls in steps 8–10.
- **A `Z` error on a data qubit that is a `CCZ` target.** `CCZ` is diagonal and commutes with
  `Z_f`. No effect.
- **An `X` error on a `CCZ` target.** It gives the phase `(−1)^{x x'}`. This is global, because
  `x, x'` are definite.

**Independent state-vector check** (my own script):
- Steane code, 7 data, 3 `X`-check ancillas, 3 `Z`-check ancillas, 13 qubits.
- Both sectors, with interleaved CNOT layers, three `CCZ` and three `CCX` gates with shared
  controls, and random Pauli faults after every layer on all qubits, data targets included.
- Rates 0, 0.05, 0.2 and 0.5.
- In **255/255** runs the final state equals the Pauli-frame prediction, up to a global phase.

**Caveat** (stated in the note): the claim needs Pauli faults. A coherent fault leaves an ancilla
in superposition, and then `CCZ` does kick back.

## (3) The reduction is an exact step of `Dim.errors`, and `N` is local stochastic: correct

* **The identity.** The library defines
  `errors (t+1) = errors t + N t + correction (φ t) (boundary (errors t + N t) + M t)`
  (`Dim/Model.lean`).
  - With `N = z⁺ + z + toom(r)` and `M = r + ∂(z+N)`, the record is `∂(z+N) + M = r`, so (1)
    is this recursion verbatim.
  - The same holds for `coerrors` and `x`.
  - Putting late deviations into `N` and compensating in `M` is legitimate: `M` then has the
    union of the `N`-causes at its six faces as causes.
* **Lemma 2 (cause sets).** I re-derived it by tracing how `z_f` can change without a fault in
  `C(f)`:
  - a first-sector CNOT never copies `Z` onto a target;
  - a second-sector CNOT copies `Z` from `b_c` only if `b_c` has a `Z` from a fault on it, which
    is in `C(f)`;
  - the `CCZ` uses the values, which equal `r` unless a control has a fault in steps 8–10, which
    is in `C(f)`.

  The second sector is the dual, with the `a_l` locations of steps 0–6 included. Correct. The
  script's randomized test (b) agrees.
* **Lemma 3** (`κ^{|A|}` choices of causes, each using at least `|A|/β` distinct locations, giving
  rate `κ p^{1/β}`) is correct.
  - Treating both sectors as one set in `Loc₂ T L` handles the cross-sector correlations.
  - The adversarial choice of Paulis is handled by the worst-case `g(Φ)`.
  - Causes are per round, so the whole space-time set is local stochastic.
  - The library's `IsLocalStochastic.of_causes` is stated only for `β = 2` and must be
    generalized (the note's Lean item A1).

## (4) `β = 102` is valid but very loose; the exact value is `β = 24`, and `κ = 203`

The note's count multiplies worst cases that do not occur together:
- a CNOT location in steps 1–6 is not in the `CCZ`-control part of `C(f)`;
- a `CCZ` location is not in `C'(f)`;
- the faces at an edge share `M`-edges.

Per location type, the counts are at most 30 (`CCZ`/`CCX`) and at most 36 (CNOT), before using
overlaps. With the note's own cause sets, the exact maxima computed by the script's counting code
are **`κ = 203`** (the `M` sets; the `N` sets have 49) and **`β = 24`**, the same for `L = 3, 4, 5`.
The cause sets are local and translation-invariant, and the counts do not change from `L = 3` to
`L = 5`. I expect them to hold for every larger `L`; a short locality argument should be written
out. The threshold improves:

| | Rate | Threshold |
|---|---|---|
| Note | `338 p^{1/102}` | `(θ/338)^{102}` |
| Sharpened | `203 p^{1/24}` | `(θ/203)^{24}` |

That is still tiny, but the exponent drops from 102 to 24. Further gains are
possible from smaller cause sets (for example a CNOT order that shortens copy paths), or from a
Lemma 3 that counts distinct locations rather than `|A|/β`. The note should state `κ = 203`,
`β = 24` with this justification, or keep 338/102 explicitly as crude bounds.

## (5) Prior art beyond Park et al. and Ponarovsky

* **Drechsler–Oreg–Aharonov, arXiv:2610.05589.** They prove memory for the **synchronous,
  PCA-type quantum dynamics** with Toom's rule on the 4D toric code under stochastic-adversarial
  Pauli faults (Definition 6.2, Lemma 6.3).
  - This is a measurement-free local dynamics at the level of **local update channels**.
  - It does not compile the update into gates with faults inside the syndrome extraction, so it
    has no cross-sector hooks.
  - It is the closest *theorem*. The note lists it, but should say that the difference is exactly
    circuit-level versus channel-level noise.
* **Kubica–Preskill, PRL 123, 020501 (arXiv:1809.10145).** Toom's rule and the sweep rule for
  the 4D toric code, with measurement errors (phenomenological). The note cites it.
* **Breuckmann–Duivenvoorden–Michels–Terhal, arXiv:1609.00510.** Local decoders for the 2D and 4D
  toric code. Numerics with syndrome measurement; no measurement-free circuit.
* **Pastawski–Clemente–Cirac (1010.2901)** and the asynchronous-Toom note in this library. This
  is the continuous-time dissipative version, not a gate circuit.
* **SCALA, arXiv:2604.21866.** It says that a measurement-free quantum cellular automaton
  decoder "is possible but highly non-trivial and beyond the scope", per a search snippet.
* I found no proof of a threshold for a measurement-free local **gate** circuit for the 4D toric
  code. Park et al. (2408.09524) is numerical, and Ponarovsky (2610.38847) uses measurement and
  classical control.

**Assessment:** the circuit is known (Park et al.); the theorem appears new as a circuit-level
proof. The note's assessment is right. It should add Drechsler–Oreg–Aharonov's PCA result as the
channel-level antecedent.

## Requested changes
1. Replace `κ = 338, β = 102` by `κ = 203, β = 24` (or keep both, labelled), with the locality
   argument for `L ≥ 5`.
2. In §6, describe Drechsler–Oreg–Aharonov as a channel-level (PCA) memory proof, and state the
   difference as the gate-level hooks.
3. Optionally, cite this report's state-vector check of Lemma 1 for both sectors.
