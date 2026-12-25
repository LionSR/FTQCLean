# A local circuit without measurement for Toom's rule on the 4D toric code

**Status: proof on paper, 2026-12-25. Not refereed, not in Lean.** This is question D3 of `dklp_open_questions.md`.
Checks: `scripts/dklp_measurement_free_check.py`.

**The question.** Dennis, Kitaev, Landahl, Preskill (DKLP), quant-ph/0110143, Section X: "Because the procedure is local we
can dispense with measurement without degrading its performance very much — measurements followed by quantum gates
conditioned on measurement outcomes can be replaced [by] unitary transformations acting on the data qubits and on nearby
ancilla qubits. But since we will still need a reservoir where we can dispose the entropy introduced by random errors, we will
continue to assume as usual that the ancilla qubits can be regularly refreshed as needed." They give no proof. Here the
rule is **Toom's**, not the rule with coins of DKLP: that one has no threshold for local stochastic noise
(`SweepRule.Isotropic.no_threshold`).

**Result.** With local stochastic *Pauli* noise on every location of the circuit there is a threshold. The proof is a reduction
to `SweepRule.Dim.threshold_toomRule`. The reduction is standard in kind. The new rate is **not** `O(p)` but `κ p^(1/β)`
with constants: one circuit fault causes several correlated faults of the reduced model.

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

**The values.** Let `z, x` be the sets of `Z` and `X` errors at the start of a round, `z⁺, x⁺` those at its end. Let `r_l` be the
value of `a_l` right after step 7, with the faults of step 7, and `r_c'` the value of `b_c` right after step 17. Values may change
later by faults; `r` and `r'` do not include this.

## 3. Reduction to the phenomenological model

`toom(r)` is the set of faces both of whose forward edges have `r = 1`, and `∂` the syndrome. Define for the first sector

    N = z⁺ + z + toom(r)     (on faces),          M = r + ∂(z + N)     (on edges).

Then, as an identity,

    (1)     z⁺ = (z + N) + toom(∂(z + N) + M).

**This is one round of `SweepRule.Dim.errors` with `toomRule`**, new errors `N` and measurement errors `M`. The same with the dual
lattice for `x`, `r'`, with `N', M'`. (All deviations in a round, also late ones, are put into `N`, and `M` corrects the syndrome for
this. So no shift in time and no additional round is needed.)

**Lemma 2 (causes).** `N_f = 1` only if there is a fault in the set `C(f)` of locations of the round:

- all locations of `f` (21, one per step);
- the locations in steps 11–17 of the `b_c` of the four 3-cells `c` that contain `f` (at most `4 · 7 = 28`);
- the locations in steps 8–10 of the two ancillas that control `f` (at most 6).

`M_l = 1` only if there is a fault in the locations of `a_l` in steps 0–7 (8 of them) or in `C(f)` for one of the six faces `f` at `l`.
The same holds in the second sector, with the `a_l` of the four edges of `f` in steps 0–6.

*Proof.* Without a fault in `C(f)`: the `Z` error of `f` changes only by a fault on `f`, by a CNOT from `f` to some `b_c`, which copies a
`Z` error of `b_c` present at that time, or by the CCZ on `f`. The `b_c` have no `Z` error during the extraction unless there is a fault
on them, or a `Z` error was copied to them; but a CNOT copies `Z` errors only from the target `b_c` to the control. So the second
does not happen. The CCZ flips `f` iff the two current values are 1, and they equal `r`. So `z⁺_f = z_f + toom(r)_f`.
For `M_l`: if there is no fault in the given set, `N = 0` on the six faces at `l`, there is no fault on these faces and none on `a_l` up to
step 7, so `r_l` is the parity of `z` over the six faces. (The faces do not change by copies from the first sector: `a_l'` copies `X`
errors only.) So `M_l = r_l + ∂z_l = 0`. In the second sector `x` may change in steps 0–10 before it is read; this is a fault in a set
`C'(f)`, and then nothing is claimed. ∎

**Constants.** Every phenomenological fault has at most `κ = 338` possible causes: `21 + 28 + 6 = 55` for `N`, and `8 + 6 · 55 = 338` for `M`.
Every location is a possible cause of at most `β = 102` phenomenological faults of the two sectors together:
it has at most one data qubit (at most 2 values of `N`, one per sector) and at most two ancillas (at most `6 + 3 = 9` values of `N` each),
so at most 20 values of `N`, each used for 4 values of `M`, and it is on the lists of the `a_l` or `b_c` themselves at most twice:
`20 + 80 + 2 = 102`. For `L = 3` the script finds 203 and 24.

**Lemma 3 (local stochastic).** Let a random set `Ψ = g(Φ)` satisfy: each `ψ ∈ Ψ` has a cause in `Φ ∩ cause(ψ)`, `#cause(ψ) ≤ κ`, and each
location is in at most `β` sets `cause(ψ)`. If `Φ` is local stochastic with rate `p`, then `Ψ` is local stochastic with rate `κ p^(1/β)`.

*Proof.* If `A ⊆ Ψ`, choose a cause for each element of `A`. There are at most `κ^|A|` choices, and each uses at least `|A|/β` different
locations. So `P(A ⊆ Ψ) ≤ κ^|A| p^(|A|/β)`. ∎

This is `IsLocalStochastic.of_causes` (`FT/AsyncNoise.lean`), which is stated there for `β = 2`. **The faults of both sectors are treated
jointly**, as one set in `Loc₂ T L`; so correlations between the sectors do no harm.

## 4. Theorem

`θ = thresholdRate 4`, `failureBound` as in `SweepRule/Dim/Dual.lean`:
`failureBound T L q = T L⁴ (q/θ)^(⌊L/4⌋ / (2 · rate 4 · placeCount 4))`.

**Theorem.** Let `L ≥ 8`, let the noise be local stochastic with rate `p > 0` on the locations of `T` rounds of the circuit, and
`q = 338 p^(1/102) ≤ θ`. After these, let `L` rounds of the same circuit follow without faults. Then, except with probability at most
`2 · failureBound T L q`, the following holds: for all Pauli operators at the faulty locations and all states `|ψ⟩` of the code space, also
entangled with a reference, the final state of the data is `|ψ⟩` up to a phase.

*Proof.* By Lemma 1 the errors are Pauli operators, and by (1) they follow `errors` and `coerrors` for `toomRule`. For each `Φ` for which
some choice of Pauli operators fails, take one that fails; for the other `Φ` take any. This gives a function `g` as in Lemma 3, so
`g(Φ)` is local stochastic with rate `q` on `Loc₂ T L`. The `L` last rounds have `N = M = 0`. By **`threshold_toomRule`**, except with
probability `2 · failureBound T L q`, the `Z` error is a boundary of 3-cells and the `X` error a coboundary of edges. Such errors are
products of checks, and act on `|ψ⟩` as a phase. ∎

So the failure probability is at most `T · exp(-c L)` up to the factor `2L⁴`, with `c > 0` for `p < p₁ = (θ/338)^102`. The number `p₁` is absurdly small.
The library theorem that closes the proof is `threshold_toomRule`, that is `threshold_both` for `isEroding_toomRule`. The asynchronous theorem
is not needed, because the circuit has a clock.

## 5. What this does not cover

- **Noise that is not Pauli.** Lemma 1 uses that every fault path keeps the ancillas in a basis state. For coherent noise one needs the
  sum over fault paths in amplitude, as in Statements 20–22 of `local_decoders.md`. Not done. An independent Pauli channel after every
  location is covered, as a mixture.
- **Faulty last rounds.** The `L` last rounds have no faults, as in `threshold_both`. The encoded state at the start is perfect.
- **Ancilla refresh.** Fresh ancillas in every round are essential, and their preparation is a location with noise.
- **DKLP's rule with coins,** which DKLP implement by "a Toffoli gate, where one of the control qubits is a member of a Bell pair".
- Logical gates and logical measurement. A sharp rate. A better `β` (for example by the choice of the order of the CNOTs) is possible.
- Less than four dimensions.

## 6. Prior art (short search)

| Source | What it has | Difference |
|---|---|---|
| DKLP, Section X.B | The idea, for their own rule, with Toffoli gates | No proof |
| Park, Maskara, Kalinowski, Lukin, arXiv:2408.09524 | **The same kind of circuit**, a "circuit-level, measurement-free" protocol, CNOT extraction, CCX/CCZ gates for the correction, ancilla reset, for the 4D toric code with Toom's rule. Numerical, with optimization by reinforcement learning | We found no proof of a threshold in it |
| Ponarovsky, arXiv:2610.38847 | A threshold theorem with a sweep rule and circuits with measurement and classical control. "The construction still relies on a synchronous constant-depth correction cycle, ideal classical computation, and a four-dimensional lattice geometry" | Measurement and ideal classical computation; the faults are in layers between cycles |
| Drechsler, Oreg, Aharonov, arXiv:2610.05589 | The 4D Toom rule for Lindbladians and for Pauli noise | By keyword we found no circuit without measurement |
| Balasubramanian, Davydova, Lake, arXiv:2412.19803, footnote 2 | "To avoid measurements entirely, one could replace local measurement-and-feedback framework with local unitary gates and ancilla reset" | A remark, in 2D |
| Kubica, Preskill, arXiv:1809.10145 | The sweep rule with measurement errors | By keyword nothing on measurement-free circuits |
| Library, `FT/MeasurementFree/` | Measurement-free fault tolerance with concatenated codes | Not local, no self-correction |

**Assessment.** The circuit is known, and the reduction is routine for an expert. What we did not find elsewhere is a *proof* of a threshold for
the measurement-free local circuit. The value is that it settles D3 of DKLP as a theorem (for Toom's rule and Pauli noise).
2408.09524 and 2610.38847 were searched, not read in full.

## 7. Lean plan

| Part | Lines |
|---|---|
| A1. `of_causes` for general `β` | 60 |
| A2. locations, layers, frame rules of the round, sector by sector | 200 |
| A3. (1) and Lemma 2 (causes) for the first sector; the second by duality | 250 |
| A4. the counts `κ`, `β` (some constants, not the numbers above) | 150 |
| A5. closing with `threshold_toomRule` | 100 |
| **A. Theorem for the Pauli frame** | **760** |
| B1. unitary gates and Lemma 1 on Hilbert space, for general CSS checks | 350 |
| B2. the frame of A is the frame of the circuit; the final state | 250 |
| **B. Hilbert space** | **600** |

**Together about 1350, more than the expected cap of 1200.** The last theorem took 1693 lines against an estimate of 1100–1150, so 1800–2000 is realistic. Part A alone is a complete
theorem about Pauli frames, but its circuit is a *definition* of the frame rules, and the CCZ step is exactly the point where a
reader needs Lemma 1. So I recommend A and B, with a report after A. A saving to look for in B: `err`, `proj` and `mix` of
`Async/MasterEquation.lean` already treat Pauli errors on code states.

## 8. Checks by computer

`scripts/dklp_measurement_free_check.py`, for `L = 3`:

- (a) every qubit is in at most one gate per step, in all 21 steps;
- (b) 400 random rounds with random errors before them and fault rates from 0 to 1 %: wherever `N, M, N', M'` are not 0 there is a fault in the
  cause set of Lemma 2; the sizes are `κ = 203`, `β = 24`;
- (c) 300 random runs on state vectors of a circuit with four data qubits, two `X` checks, two ancillas and one CCZ, with
  random Pauli faults in all places: the state agrees with the frame rule up to a phase.

These are tests of small cases and replace no step of the proof.
