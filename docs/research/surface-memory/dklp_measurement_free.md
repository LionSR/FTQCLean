# A local circuit without measurement for Toom's rule on the 4D toric code

**Status, 2026-12-25.** The first version was refereed (`referee_dklp_measurement_free.md`: correct in all parts). **Section 3 was
changed after that:** late faults are charged to the next round, and the sectors are reduced separately. The changed reduction was refereed again (second report: correct). It and
Lemma 1 are proved in Lean, and with them the theorem for the state vector of the circuit: `SweepRule.Unitary.circuit_threshold`
(`FTQCLean/FT/LocalDecoder/SweepRule/Unitary/`), with cruder constants (Section 7).
Arbitrary operators on the faulty locations and an environment are done as well: `SweepRule.Unitary.decouples_threshold`, and as a
bound on the trace distance `SweepRule.Unitary.memory_threshold` (Section 9). **Coherent noise and Hamiltonian couplings to one environment** are done in
`SweepRule.Unitary.hamiltonian_threshold`, with a different proof: see `dklp_measurement_free_next.md`.

**The question.** Dennis, Kitaev, Landahl, Preskill (DKLP), quant-ph/0110143, Section X: "Because the procedure is local we
can dispense with measurement without degrading its performance very much — measurements followed by quantum gates
conditioned on measurement outcomes can be replaced [by] unitary transformations acting on the data qubits and on nearby
ancilla qubits. But since we will still need a reservoir where we can dispose the entropy introduced by random errors, we will
continue to assume as usual that the ancilla qubits can be regularly refreshed as needed." They give no proof. Here the
rule is **Toom's**, not the rule with coins of DKLP: that one has no threshold for local stochastic noise
(`SweepRule.Isotropic.no_threshold`).

**Result.** With local stochastic *Pauli* noise on every location of the circuit there is a threshold. The proof is a reduction
to `SweepRule.Dim.threshold`, the threshold theorem for Toom's rule. The reduction is standard in kind. The new rate is **not** `O(p)` but `55 p^(1/6)`: one circuit fault causes several correlated faults of the reduced model.

## 1. The circuit

Data qubits on the faces of `(ℤ/L)^4`. One ancilla `a_l` for each edge `l` (check `X_l` = product of `X` over the six faces at
`l`), and one ancilla `b_c` for each 3-cell `c` (check `Z_c`, product of `Z` over its six faces). One round has 21 steps.

| Steps | First sector (`Z` errors) | Steps | Second sector (`X` errors) |
|---|---|---|---|
| 0 | prepare all `a_l` in `\|+⟩` | 11 | prepare all `b_c` in `\|0⟩` |
| 1–6 | CNOT from `a_l` to its six faces | 12–17 | CNOT from the six faces of `c` to `b_c` |
| 7 | `H` on all `a_l` | | |
| 8–10 | for each face `f` with forward edges `l, l'`: `CCZ(a_l, a_l', f)` | 18–20 | the dual gates `CCX(b_c, b_c', f)` |

Then all ancillas are discarded; the next round prepares new ones. Nothing is measured, and no classical data are used. A qubit
without a gate in a step waits, and waiting is a location. All gates have bounded range on the 4D lattice.

*The six CNOT layers.* Give the pair `(i, j)`, `i ≠ j`, a colour `c(i, j) ∈ {0, 1, 2}`:

    c(0,·) = 0,1,2 for j = 1,2,3;   c(1,·) = 1,2,0 for j = 0,2,3;   c(2,·) = 2,0,1 for j = 0,1,3;   c(3,·) = 0,1,2 for j = 0,1,2.

Every row is a bijection and `c(i, j) ≠ c(j, i)`. In the layer `(c, +)` the edge `(v, i)` meets the face `(v, {i, j})` with
`c(i, j) = c`, in the layer `(c, -)` the face `(v - e_j, {i, j})`. An edge is in one gate per layer because rows are
bijections. A face `(w, {i, j})` meets its edges `(w, i)`, `(w, j)`, `(w + e_j, i)`, `(w + e_i, j)` in the layers `(c(i,j), +)`,
`(c(j,i), +)`, `(c(i,j), -)`, `(c(j,i), -)`, which are different. *The three CCZ layers:* the three perfect matchings
`{01|23}, {02|13}, {03|12}` of the directions; an edge `(v, i)` controls the three faces `(v, {i, j})`. The second sector is
the first one on the dual lattice.

**Noise.** The set `Φ` of faulty locations is local stochastic with rate `p`: `P(A ⊆ Φ) ≤ p^|A|`. After the gate of a faulty
location an arbitrary Pauli operator acts on its qubits (after a preparation: a wrong ancilla). The Pauli operators may depend on
all of `Φ`.

## 2. Pauli faults keep the state simple

**Lemma 1.** Start with `E|ψ⟩`, `|ψ⟩` in the code space (possibly entangled with a reference) and `E` a Pauli operator. For fixed faults
the state of data and ancillas after step 7, and after every later step of the sector, is, up to a phase,

    E'|ψ⟩ ⊗ |x⟩,     E' a Pauli operator, x a bit string of the ancillas of the sector.

*Proof.* Steps 0–7 are preparations and Clifford gates. Without faults inside, the ancilla `a_l` ends in `|s_l⟩`, where `(-1)^(s_l)`
is the eigenvalue of `X_l` on `E|ψ⟩`, and the data are unchanged. A Pauli fault can be moved to the end of step 7 through Clifford
gates, and stays a Pauli operator. It changes the data by a Pauli operator and `|s⟩` to `|x⟩` up to a phase. For steps 8–10:

    CCZ(a, a', f) (D|ψ⟩ ⊗ |x⟩) = (Z_f^(x_a x_a') D|ψ⟩) ⊗ |x⟩     for every operator D on the data.

So the non-Clifford gate acts as a Pauli operator that is controlled by classical values, and later Pauli faults keep the form. The
second sector is the same with `CCX(b, b', f)`, which acts as `X_f^(x_b x_b')`. ∎

**No kickback from the CCZ gates.** If `f` has an `X` error, then CCZ gives the phase `(-1)^(x x')` in addition, a global phase,
because the ancillas are in a basis state. The other sector is affected only in the extraction: an `X` error of `a_l` before or
between its CNOTs is copied to later faces, and a `Z` error of `b_c` likewise.

At the end of a round the ancillas are in a product state with the data. So discarding them leaves `E'|ψ⟩`, a pure state.

**The record.** Let `r_l` be the
value of `a_l` right after step 7, with the faults of step 7, and `r_c'` the value of `b_c` right after step 17. Values may change
later by faults; `r` and `r'` do not include this.

## 3. Reduction to the phenomenological model

Take one sector; the other is the same on the dual lattice. Let `y_t` be its data errors at the beginning of its own half of round `t`
(step 0 for the first sector, step 11 for the second), and `r_t` the record in this round. `toom(r)` is the set of faces both of whose forward
edges have `r = 1`, and `∂` the syndrome. Define

    N_0 = y_0,      N_(t+1) = y_(t+1) + y_t + toom(r_t)     (on faces),          M_t = r_t + ∂ y_t     (on edges).

So everything that changes between two readings, except the correction for the record, is a new error **of the next round**. Let `E_t` be the
process of `SweepRule.Dim.errors` for `toomRule`: `E_0 = 0`, `E_(t+1) = (E_t + N_t) + toom(∂(E_t + N_t) + M_t)`. Then, as an identity,

    (1)     E_t + N_t = y_t     for all t.

*Proof.* For `t = 0` it is the definition. If it holds for `t`, then `E_(t+1) = y_t + toom(∂ y_t + M_t) = y_t + toom(r_t)`, and adding `N_(t+1)`
gives `y_(t+1)`. ∎

**The shift by one round.** Faults of the rounds `0, …, T - 1` give `N_t` for `t ≤ T`, so `T + 1` rounds of the model have faults. After `L` more rounds
without faults, `y_(T+1+L) = E_(T+1+L)`. So **`L + 1` clean rounds of the circuit are needed instead of `L`, and `T + 1` replaces `T` in the bound.**

**Lemma 2 (causes).** Say that a face is at the edge `l` if `l` is one of its edges.

- `N_f = 1` only if there is a fault, between the two readings, in one of: the locations of `f` (21); the locations of the four ancillas of the other
  sector at `f` in their steps 0–6 (28); the locations in the CCZ steps of the two ancillas that control `f` (6).
- `M_l = 1` only if there is a fault in one of: the locations of the ancilla of `l` up to the reading (8); the locations of the six faces at `l` in steps
  0–6 of the same half (42).

*Proof.* Without the first faults, `f` is not changed by the CNOTs of the other sector, because ancillas without a fault have no error that can be copied
to the data; and the CCZ at `f` acts according to the record. So `y` changes at `f` by `toom(r)_f` only. Without the second faults, the ancilla collects the
parity of `y` over its six faces, one by one, and these do not change before they are read. ∎

**Lemma 3 (effects).** For **each sector**, one location is a possible cause of at most `β = 6` faults `N`, `M`.

*Proof.* The gates have bounded range, so this is a finite count that does not depend on `L`; the cases are:

- *CNOT `(a_l, f)` of the same sector:* `N_f`, and `M` at the four edges of `f`, one of which is `l`: 5.
- *CNOT of the other sector:* the face of the gate and the other five faces of its ancilla: 6.
- *CCZ of the same sector:* its two ancillas control three faces each, and share the face of the gate: 5. *Of the other sector:* 1.
- *One qubit alone:* a face at most 5 (`N_f` and four `M`), an ancilla at most 6 (its six faces). ∎

So `κ = 55` and `β = 6`. By computer the exact values are `κ = 49`, `β = 6`, the same for `L = 3, 4, 5`. *In Lean* `β = 7` is proved (`card_effects_le`; the shared face
is counted twice) and only `κ ≤ 1368576`, a count of all cells near a cell.

*Comparison with the first version.* There a late fault was a new error of the same round, and `M` had to be corrected at all edges near it; and both sectors were
counted together. With those cause sets the referee found the exact values `κ = 203`, `β = 24`; my bounds were 338 and 102.

**Lemma 4 (local stochastic).** Let a random set `Ψ = g(Φ)` satisfy: each `ψ ∈ Ψ` has a cause in `Φ ∩ cause(ψ)`, `#cause(ψ) ≤ κ`, and each
location is in at most `β` sets `cause(ψ)`. If `Φ` is local stochastic with rate `p`, then `Ψ` is local stochastic with rate `κ p^(1/β)`.

*Proof.* If `A ⊆ Ψ`, choose a cause for each element of `A`. There are at most `κ^|A|` choices, and each uses at least `|A|/β` different
locations. So `P(A ⊆ Ψ) ≤ κ^|A| p^(|A|/β)`. ∎ In Lean: `IsLocalStochastic.of_causes`, now for every `β`.

*Why the sectors may be separated.* The threshold theorem for one sector needs only the law of the faults of that sector. The two failure probabilities are added,
so correlations between the sectors do not matter.

## 4. Theorem

`θ = thresholdRate 4`, and `bound(T, q) = T L⁴ (q/θ)^(⌊L/4⌋ / (2 · rate 4 · placeCount 4))`.

**Theorem.** Let `L ≥ 8`, let the noise be local stochastic with rate `p > 0` on the locations of `T` rounds of the circuit, and
`q = 55 p^(1/6) ≤ θ`. After these, let `L + 1` rounds of the same circuit follow without faults. Then, except with probability at most
`2 · bound(T + 1, q)`, the following holds: for all Pauli operators at the faulty locations and all states `|ψ⟩` of the code space, also
entangled with a reference, the final state of the data is `|ψ⟩` up to a phase.

*Proof.* By Lemma 1 the errors are Pauli operators. Fix a sector. For each `Φ` for which some choice of Pauli operators makes `E_(T+1+L)` not a boundary, take one such
choice; for the other `Φ` take any. This gives a function `g` as in Lemma 4, so the faults `N, M` are local stochastic with rate `q`. By **`SweepRule.Dim.threshold`** for
`toomRule` (the theorem behind `threshold_toomRule`), `E_(T+1+L)` is a boundary of 3-cells except with probability `bound(T + 1, q)`. Add the two sectors. The last round has no
faults, so `y_(T+1+L) = E_(T+1+L)` in both. So the `Z` error is a boundary of 3-cells and the `X` error a coboundary of edges. Such errors are
products of checks, and act on `|ψ⟩` as a phase. ∎

So there is a threshold, `p₁ = (θ/55)^6`; with the value `κ = 49` counted by computer, `p₁ = (θ/49)^6`. It is absurdly small. In Lean the statement is about frames, with `p ≤ r^7` and `q = 1368576 r`. The asynchronous theorem
is not needed, because the circuit has a clock.

## 5. What this does not cover

- **Noise that is not Pauli.** Section 4 is for Pauli errors. Arbitrary operators on the faulty locations follow by linearity (Section 9, in Lean).
  Coherent noise without a probability on fault paths needs a sum over fault paths in amplitude: `hamiltonian_threshold`, see `dklp_measurement_free_next.md`.
- **Faulty last rounds.** The `L + 1` last rounds have no faults, similar to `threshold_both`. The encoded state at the start is perfect.
- **Ancilla refresh.** Fresh ancillas in every round are essential, and their preparation is a location with noise.
- **DKLP's rule with coins,** which DKLP implement by "a Toffoli gate, where one of the control qubits is a member of a Bell pair".
- Logical gates and logical measurement. A sharp rate.
- Less than four dimensions.

## 6. Prior art (short search)

| Source | What it has | Difference |
|---|---|---|
| DKLP, Section X.B | The idea, for their own rule, with Toffoli gates | No proof |
| Park, Maskara, Kalinowski, Lukin, arXiv:2408.09524 | **The same kind of circuit**, a "circuit-level, measurement-free" protocol, CNOT extraction, CCX/CCZ gates for the correction, ancilla reset, for the 4D toric code with Toom's rule. Numerical, with optimization by reinforcement learning | We found no proof of a threshold in it |
| Ponarovsky, arXiv:2610.38847 | A threshold theorem with a sweep rule and circuits with measurement and classical control. "The construction still relies on a synchronous constant-depth correction cycle, ideal classical computation, and a four-dimensional lattice geometry" | Measurement and ideal classical computation; the faults are in layers between cycles |
| Drechsler, Oreg, Aharonov, arXiv:2610.05589, Definition 6.2, Lemma 6.3, Section 6.2 | **The closest theorem**: memory for the synchronous dynamics with Toom's rule on the 4D code, for stochastic-adversarial Pauli faults, using Ahn's estimate. The updates are local quantum channels, without measurement outcomes | Noise at the level of channels: a fault is a violated update. The update is not compiled into gates, so there are no faults inside the syndrome extraction and no hooks into the other sector |
| Breuckmann, Duivenvoorden, Michels, Terhal, arXiv:1609.00510 | Local decoders in 2D and 4D, with DKLP's and Toom's rules | Numerical, with measured syndromes |
| Winter, Guedes, Müller (SCALA), arXiv:2604.21866 | A cellular automaton decoder in 2D; a measurement-free quantum version "is in itself highly non-trivial and beyond the scope of this work" | Not done there, and 2D |
| Balasubramanian, Davydova, Lake, arXiv:2412.19803, footnote 2 | "To avoid measurements entirely, one could replace local measurement-and-feedback framework with local unitary gates and ancilla reset" | A remark, in 2D |
| Kubica, Preskill, arXiv:1809.10145 | The sweep rule with measurement errors | By keyword nothing on measurement-free circuits |
| Library, `FT/MeasurementFree/` | Measurement-free fault tolerance with concatenated codes | Not local, no self-correction |

**Assessment.** The circuit is known, and the reduction is routine for an expert. What we did not find elsewhere is a *proof* of a threshold for
the measurement-free local circuit. The value is that it settles D3 of DKLP as a theorem (for Toom's rule and Pauli noise).
2408.09524 and 2610.38847 were searched, not read in full.

## 7. Lean

**Part A, done:** `Unitary/Frame.lean` (the steps on frames, valid layers), `Reduction.lean` ((1) and the causes), `Threshold.lean` (effects, causes, `frame_threshold`); 946
lines against an estimate of 760. The locations there allow slightly more faults than the circuit: in a step with gates each data qubit has a location of its own too.

**Part B, done:** the circuit on Hilbert space, 848 lines against an estimate of 600.

- `Hilbert.lean`: the gates act on Pauli frames as in Section 2. For CNOT layers this holds on every state (`cxL_pauli2`), for the Hadamard layer on ancillas in `|+⟩`
  (`hadL_pauli2`), and **for controlled `Z` gates on ancillas in a basis state, for every state of the data** (`cczL_pauli2`). General data and ancilla registers.
- `Circuit.lean`: `circ P ks ψ h`, the state vector of the data after `h` half rounds if the discarded ancillas are found in the basis states `ks`. `circ_eq`: exactly one
  sequence `ks` occurs, and then the data are in the state given by the frame of part A. `circuit_threshold`: except with the probability of `frame_threshold`, the data are again in
  `±ψ`, for all Pauli errors on the faulty locations; the sign and the sequence `ks` are the same for all `ψ` in the code space (`Harmless`).
- `Gates.lean`: the CNOT and `CCZ` layers are products of the matrices `Clifford.cnot` and `Clifford.ccz` of the library, one for each gate; the Hadamard layers are tensor products of
  `Qubit.hadamard`. The code space is not zero.

*What to know when reading it.*

- The second half round is written as the first one conjugated by Hadamard gates on all data qubits and the relabelling by the dual lattice (`dualize`). Then the extraction uses
  ancillas in `|+⟩`, `CZ` gates and `H`, instead of ancillas in `|0⟩` and CNOT gates as in Section 1. This is the same measurement, but a slightly different list of steps. The names of the
  conjugated gates are a remark, not a theorem.
- Pauli operators are given by their formula on basis states, up to a phase. The link to the Pauli matrices of the library is `toMatrix_mulVec_join`
  in `Gadget.lean`.
- `ψ` has no reference system in `circuit_threshold`; `decouples_threshold` has one.
- The constants in Lean are `β = 7` and `κ ≤ 1368576`.

## 8. Checks by computer

`scripts/dklp_measurement_free_check.py`, for `L = 3`:

- (a) every qubit is in at most one gate per step, in all 21 steps;
- (b) *(first version of Section 3)* 400 random rounds with random errors before them and fault rates from 0 to 1 %: wherever `N, M, N', M'` are not 0 there is a fault in the
  cause set used there; the sizes are `κ = 203`, `β = 24`;
- (c) 300 random runs on state vectors of a circuit with four data qubits, two `X` checks, two ancillas and one CCZ, with
  random Pauli faults in all places: the state agrees with the frame rule up to a phase.

The referee ran an independent state-vector test with the Steane code, 13 qubits and both sectors: 255 of 255 runs agree with the frame.
`scripts/dklp_measurement_free_counts.py` counts `κ` and `β` for Section 3 as it is now.

The referee's second report tests Lemma 2 for Section 3 as it is now: `scripts/referee_dklp/causes_next_round.py`, random Pauli faults in 4 rounds, `L = 3`. None of 76422 nonzero `N` and `M`
lacks a cause in the stated set, and the test fails if one of four clauses of the cause sets is removed.

These are tests of small cases and replace no step of the proof.

## 9. Arbitrary operators on the faulty locations

**Status.** The claim is proved in Lean: `decouples_threshold` in `Unitary/Environment.lean`, and with isometries, the mixture over `Φ` and the trace distance: `memory_threshold` in `Unitary/Mixture.lean`.

**Claim.** Let `Φ` be a good fault set: the conclusion of `circuit_threshold` holds for all `P` with `Compat P Φ`. After every step let an arbitrary operator act on the qubits of the
faulty locations of that step and on an environment `E` that is never renewed. Then for every sequence `ks` of the discarded ancillas there is an operator `V_ks` on `E` with
`C_ks (ψ ⊗ e) = ψ ⊗ V_ks e` for all code vectors `ψ` and all `e`.

**Proof.** Fix `ks`. The circuit is multilinear in the operators of the steps, and an operator on `T ⊗ E` is a sum of `P ⊗ V` with `P` a Pauli operator on `T`. So every block of `C_ks` between
basis states of `E` is a combination of Pauli branches `circ P ks`. By the theorem a branch maps each code vector `ψ` to a multiple of itself, the multiple being `±1` or `0`. A linear map for which
all vectors of a subspace are eigenvectors is a scalar on it, so the multiple does not depend on `ψ`. The operators that are scalars on the code space form a linear space. ∎

- `s` and `κ` may depend on `P`: for fixed `ks` this only changes the scalar. Two branches with different `κ` contribute to different `ks`.
- What must not happen is that the scalar depends on `ψ`. The order of the quantifiers in `circuit_threshold` (`ψ` before `κ` and `s`) left this open at first. The eigenvector lemma settles it,
  and `circuit_threshold` now has the sign before `ψ`.
- If the interactions are isometries, then `∑ V_ks† V_ks = 1`, and with the ancillas and the environment discarded the data are exactly in the state `ψ`. The same holds with a reference system. For a
  mixture over `Φ` the trace distance to `ψ` is at most the weight of the bad sets.
- For fixed `ks` the later interactions may depend on `ks`, so an adversary who *reads* the discarded ancillas is included at no cost. One who acts *coherently* on them needs one more linear
  combination, over `ks`; this is also true, but is an extra.
- A faulty gate is the ideal gate followed by an arbitrary operator, since the gates are unitary. A faulty preparation is the ideal one followed by an operator.

**What the library has.** `FT/Gadget/PersistentEnvironment.lean` (Gottesman, Theorem 10.3) proves the expansion for a circuit given as a list of matrices: `SeqGadget.envBlock_mem_of_forall_pauli`, for a property
that is a linear space of operators. Its gates may be any matrices, so "discard the ancillas in the state `k`, take new ones in `|+⟩`" is one gate, the matrix `|+⟩⟨k|`. A location of `SeqGadget` is
taken to be a whole step, with the union of the faulty supports as its qubits; then correlated operators on all faulty locations of a step are included. Also there:
`LinearMap.exists_eq_smul_id_of_forall_exists_smul` and `LogicalQubits.traceDistance_mixture_le`.

**In Lean** (estimate for the first four parts 340–500 lines, limit 600; written: `Gadget.lean` 241, `Environment.lean` 168, and 83 more in `Circuit.lean`).

- `toMatrix_mulVec_join`: `Pauli.toMatrix P` is `pauli2` of the frame of `P`, up to a phase. `compat_frames`: Pauli operators on the faulty qubits (`faultyAt`) are compatible with `Φ`.
- `gadget`, `gadget_mulVec`: the circuit for fixed `ks` as a `SeqGadget` with `22 (T + 1 + L)` steps. With Pauli operators after the steps it is `circ`, up to a phase.
- `Decouples`, `decouples_of_harmless`, `decouples_threshold`: for all environments `E`, reference systems `R`, sequences `ks` and operators `U i` on the faulty qubits of the step `i` and `E`, there is a `V` on `E`
  such that the circuit is `1 ⊗ V ⊗ 1` on all states whose data part is encoded. `decouples_mulVec` is the form `ψ ⊗ e ↦ ψ ⊗ V e`.

- `Mixture.lean` (377 lines, estimated 150–220): `IsAdversary`, an isometry after every step on the faulty qubits and `E`, which may depend on the ancillas discarded in earlier half rounds. `sum_envCirc`: the circuit with an
  adversary is a channel. `output_eq`: if the data decouple, the state of data and reference after the circuit is exactly the state before it. **`memory_threshold`**: for a local stochastic mixture over `Φ`, with an
  adversary for each `Φ`, the trace distance (half the trace norm) between the state of data and reference after and before the circuit is at most the bound of `circuit_threshold`. The data may be entangled with
  the environment and the reference at the start.

Not in Lean: coherent action on ancillas after they are discarded, and the constant `c` of Aharonov and Ben-Or.

**Which noise models.**

| Model | Covered by the claim? |
|---|---|
| Aharonov, Ben-Or, quant-ph/9906129, Section 2.10: random fault path, then an adversary with "a general operator on the environment and the set of qubits in the fault path at that time step", environment not renewed | Yes, for this circuit. Their bound has a constant `c`: `c η^k` for `k ≥ 1` faults is at most `(c η)^k` if `c ≥ 1`, so the rate is `c η` |
| Aliferis, Gottesman, Preskill, quant-ph/0504218: "(adversarial) independent stochastic noise", also with a shared bath (their remark in Section 11) | Yes |
| Channels `(1 − p) id + p N` after every location, for example depolarizing noise and dephasing | Yes |
| Aharonov, Ben-Or, Sections 2.8 and 8: channels at distance `≤ η` from the identity | **No.** Includes small systematic rotations and amplitude damping, which is not of the form `(1 − p) id + p N` with a channel `N`. Rotations are covered by `hamiltonian_threshold`; general channels near the identity are not stated |
| Aliferis, Gottesman, Preskill, Section 11, "local noise": the sum of the fault paths with faults at `r` given locations has norm `≤ η^r` (Hamiltonian coupling to a bath) | **No.** Different fault paths interfere, and there is no probability on them. Done later in `hamiltonian_threshold`, for Hamiltonian couplings |

The missing models need the amplitude of the bad fault paths to be small. The bad sets are closed under supersets (`Compat` is monotone in `Φ`), but the bound on their probability is a union bound over events of the
cellular automaton, and it would have to be turned into an expansion with signed weights. This was done afterwards in another way, see `dklp_measurement_free_next.md`.

As before: the encoded state at the start is perfect, the last `L + 1` rounds have no faults, and the discarded ancillas do not come back into the circuit.
