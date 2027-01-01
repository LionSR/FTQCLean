# Referee report: Toom's rule on the 4D toric code as a measurement-free local circuit

Date: 2026-12-25. Reviewed: `docs/research/surface-memory/dklp_measurement_free.md` and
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
  `(v,{j})` of `f = (v,{i,j})`, this is `toomRule` (`FT/LocalDecoder/SweepRule/HigherDimension/Model.lean`: `∏ i ∈ S, s (v, {i})`).

**Second sector.**
- `b_c` starts in `|0⟩`, the CNOTs run from the faces into `b_c`, and CCX applies `X_f`.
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
    the CCZ action, counted in `C(f)` through the controls in steps 8–10.
- **A `Z` error on a data qubit that is a CCZ target.** CCZ is diagonal and commutes with
  `Z_f`. No effect.
- **An `X` error on a CCZ target.** It gives the phase `(−1)^{x x'}`. This is global, because
  `x, x'` are definite.

**Independent state-vector check** (my own script):
- Steane code, 7 data, 3 `X`-check ancillas, 3 `Z`-check ancillas, 13 qubits.
- Both sectors, with interleaved CNOT layers, three CCZ and three CCX gates with shared
  controls, and random Pauli faults after every layer on all qubits, data targets included.
- Rates 0, 0.05, 0.2 and 0.5.
- In **255/255** runs the final state equals the Pauli-frame prediction, up to a global phase.

**Caveat** (stated in the note): the claim needs Pauli faults. A coherent fault leaves an ancilla
in superposition, and then CCZ does kick back.

## (3) The reduction is an exact step of `Dim.errors`, and `N` is local stochastic: correct

* **The identity.** The library defines
  `errors (t+1) = errors t + N t + correction (φ t) (boundary (errors t + N t) + M t)`
  (`FT/LocalDecoder/SweepRule/HigherDimension/Model.lean`).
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
  - the CCZ uses the values, which equal `r` unless a control has a fault in steps 8–10, which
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
- a CNOT location in steps 1–6 is not in the CCZ-control part of `C(f)`;
- a CCZ location is not in `C'(f)`;
- the faces at an edge share `M`-edges.

Per location type, the counts are at most 30 (CCZ/CCX) and at most 36 (CNOT), before using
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

---

# Second report (2026-12-25): the revised Sections 3, 4 and 7

Reviewed: Sections 3, 4 and 7 of `dklp_measurement_free.md` and `scripts/dklp_measurement_free_counts.py`
on `claude/eager-pasteur-1slsni` (at ebfd0df5), and `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/`.
My new check is `scripts/referee_dklp/causes_next_round.py`. It reuses only the layer lists
(part (a)) of the author's check script, and implements the frame simulation, the definitions of
`N` and `M` and the cause sets of Lemma 2 itself.

**Verdict: correct.**
- The new reduction is right.
- `κ = 55` and `β = 6` are valid bounds. The exact values are 49 and 6.
- The counting script counts the cause sets of Lemma 2 as stated.
- Section 7 describes the Lean statements accurately. One remark on the quantifiers is below.

## (1) The reduction (Section 3): correct

**Identity (1).** `E_t + N_t = y_t` is an identity by induction, and I checked it in the
simulation. The real content is Lemma 2, that each `N` and `M` has a cause in the stated set.

**Lemma 2 (causes), by hand.** Take sector 1. Its window is from step 0 of round `t` to step 0 of
round `t+1`.
- A `Z` error reaches `f` in three ways:
  - from `f` itself, in all 21 steps;
  - from a `Z` error of `b_c` before its CNOT with `f`: the target error spreads to the control,
    and these are the 4 three-cells at `f`, 7 locations each;
  - from a wrong control value in the CCZ steps: the 2 controls, in 3 steps each.
- An `X` error of `a_l` gives only a phase on `f`'s `Z` sector. An `X` error on `f` gives a global
  phase under CCZ, because the ancillas are in a basis state.
- The record `r_l` differs from `∂y_t` only through:
  - `Z` errors of `a_l` up to step 7: preparation, 6 CNOTs and `H`, so 8 locations;
  - `Z` errors of its six faces in steps 0–6.
- Sector 2 is the dual. Its window starts at step 11, so the CNOTs of `a_l` in steps 0–6 of the
  *next* round fall in it, as the note says.

**Simulation.** I ran a multi-round frame simulation (`L = 3`, 4 rounds, initial errors on the
data, fault rates 0.05 %, 0.2 % and 1 %, random Paulis), with three seeds and 60 trials each:
- 76 422 nonzero `N` and `M`, and none of them lacks a cause in the stated set;
- (1) holds in every trial.

The test is sensitive. If I remove any single clause from the cause sets, it fails:
- the `b`-ancillas at `f`: 2990 failures;
- the `a`-ancillas of sector 2: 2347;
- the `H` step of `a_l` in `M`: 116;
- the CCZ controls: 149.

So each clause is necessary as well as sufficient.

**The shift by one round** is right. Faults in rounds `0, …, T−1` give `M_t` for `t ≤ T−1` and
`N_t` for `t ≤ T`, so the model has `T + 1` steps with faults. `N_(T+1+L) = 0` needs round `T + L`
to be clean too, so `L + 1` clean rounds, and then `y = E`. A circuit location of round `t` feeds
the model steps `t` (through `M`) and `t + 1` (through `N`). This is harmless: Lemma 4 only needs
each location to have at most `β` effects in the whole space-time set.

**Separating the sectors** is right. The two failure events are bounded separately and added, and
each bound uses only the marginal law of that sector's `(N, M)`. Lemma 4 applies to each marginal,
because the map `Φ ↦ Ψ_s` is a function of `Φ`, with the worst-case choice of Paulis for each `Φ`.

## (2) `κ = 55` and `β = 6`: correct; the exact values are 49 and 6

**Hand count.** `#cause(N_f) ≤ 21 + 4·7 + 2·3 = 55` and `#cause(M_l) ≤ 8 + 6·7 = 50`. Counted
per qubit, these overlap with the gate locations:
- the 4 CNOTs `(f, b_c)` are already among `f`'s 21;
- the CCZ gate at `f` contains both controls;
- the 6 CNOTs `(a_l, f)` are counted on both sides.

So the exact sizes are:
- sector 1: `55 − 4 − 2 = 49` for `N` and `50 − 6 = 44` for `M`;
- sector 2: 49 for `N` and `7 + 42 − 6 = 43` for `M`, since there is no `H` on `b`.

`κ = 49`, and 55 is a valid upper bound.

**`β = 6`.** I checked the case list of Lemma 3. Every case is right:
- a same-sector CNOT: 5;
- an other-sector CNOT: 6;
- a same-sector CCZ: `1 + 2 + 2 = 5`;
- an other-sector CCZ: 1;
- an idle face: 5;
- a `b` preparation: 6.

**The script** (`dklp_measurement_free_counts.py`) builds the cause sets exactly by the rules of
Lemma 2, with a gate as one location. For sector 2, it splits a face's 21 locations over the two
rounds and adds the parts. It prints, for `L = 3, 4, 5`, `β = 6`, `κ_N = 49`, `κ_M = 44` (sector 1)
and `κ_M = 43` (sector 2). I reran it and got the same. It counts sets; it does not test that they
are causes. My simulation above supplies that test.

The rate `q = 55 p^(1/6)` and the threshold `p₁ = (θ/55)^6` follow. With `κ = 49` they would
improve slightly.

## (3) Section 4 (the theorem): correct

The proof chooses, for each `Φ`, the worst Paulis for each sector separately. This gives a
function `g` as Lemma 4 needs, and the conclusion holds for all Paulis. It applies `Dim.threshold`
with `T + 1` faulty steps, adds the two sectors, and uses that boundaries and coboundaries are
products of checks. That is right. "Up to a phase" is in fact a sign (`±1`).

## (4) Section 7 (Lean): accurate

I built `Unitary.Circuit` and `Unitary.Gates` from ebfd0df5. `#print axioms` (in a scratch file)
gives only `propext`, `Classical.choice` and `Quot.sound` for `circuit_threshold`,
`frame_threshold`, `exists_isCode`, `gate_ccz` and `card_effects_le`.

**The statements.**
- `circuit_threshold`:
  - Noise: `IsLocalStochastic w (fun _ => p)` on `CLoc T L`, which is `2T` half rounds × 11
    steps × cells. `p ≤ r^7` and `causes · r ≤ thresholdRate 4`, with `causes = 3·11·288·144 =
    1368576`, as the note says.
  - Bound: `2 (T+1) L⁴ (causes·r/θ)^(⌊L/4⌋/(2·rate·placeCount))`, the note's `2·bound(T+1, q)`
    with `q = causes · r`.
  - Conclusion: after `2(T+1+L)` half rounds, `circ P ks ψ` is `s·ψ` with `s = ±1` when the
    discarded ancillas equal one sequence `κ`, and 0 otherwise.
- `Compat` puts the Paulis on the qubits of faulty locations only, correlated and arbitrary.
  `CLoc` has no locations after round `T`, so the last `L + 1` rounds are clean.
- The circuit starts from `ψ` with `IsCode ψ`, so the encoding is perfect.
- These three caveats are in the docstring and in Section 7, correctly.

**The other claims.**
- `cxL_pauli2` holds for every state.
- `hadL_pauli2` is stated for `pauli2 p (plus φ)`, that is, ancillas in `|+⟩` up to a frame.
- `cczL_pauli2` is stated for `pauli2 p (zero φ)`, that is, ancillas in a basis state, with any
  data.
- `gate_cx` and `gate_ccz` write the layers as products of single gates. `dualize_eq` writes the
  Hadamard layer as a `piKron` of `Qubit.hadamard`.
- `exists_isCode` shows the code space is not zero.
- The line counts (947 and 848) agree.

**The second half round.** It is the first half conjugated by `H` on the data and relabelled by
`dualCell`. Physically this is: preparation of `|+⟩`, `CZ(b, f)`, `H` on `b`, and `CCX`. That
equals the note's `|0⟩` preparation and CNOT `f → b` as a unitary, but it has one more step, `H`
on `b`, and so 11 locations instead of 10 for the ancilla. Section 7 says this. It is harmless:
the theorem allows noise on the extra locations, and a gate fault of Section 1's circuit maps to
the gate location. The extra own locations of data qubits likewise only enlarge the noise model.

**Remark (quantifiers).** `circuit_threshold` states `∀ ψ, ∃ κ, ∀ ks, ∃ s`. So `κ` and the sign
may depend on `ψ`, and the sign on `ks`. This is equivalent to the uniform statement, by linearity
in `ψ` for fixed `ks`:
- if two code vectors had different `κ`, their sum would contradict the statement;
- a linear map for which every code vector is an eigenvector with eigenvalue `±1` is a scalar on
  the code space.

So no logical error hides in the sign. But this argument is not in Lean. `circ_eq` already gives
`κ` independent of `ψ`. Stating `∃ κ, ∀ ks, ∃ s, ∀ ψ` would make the "state restored" reading
literal and would be what the extension to a reference system needs. Section 7 mentions linearity
for the reference system; it could add this point.

## Requested changes
1. Optional: use the exact `κ = 49` alongside 55 (`p₁ = (θ/49)^6`).
2. §7 and the docstring of `circuit_threshold`: note that `κ` and the sign do not depend on `ψ`
   (true by `circ_eq` for `κ`, and by linearity for the sign), or strengthen the statement.
3. §8: cite `referee_dklp/causes_next_round.py` as the test of Lemma 2 for the revised Section 3.
