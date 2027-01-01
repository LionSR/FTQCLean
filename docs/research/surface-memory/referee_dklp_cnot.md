# Referee report: logical CNOT between two measurement-free memories (Part 5 and `CnotFrame.lean`)

Date: 2026-12-25. Reviewed, on `claude/eager-pasteur-1slsni`:
- Part 5 of `docs/research/surface-memory/dklp_logical_gates_theorem_a.md`;
- `FTQCLean/FT/LocalDecoder/SweepRule/HigherDimension/Network.lean` (`mem_boundaries_network`);
- `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/CnotFrame.lean` (`cnot_frame_threshold`,
  `cnot_frame_threshold_separate`);
- the refactor of `FT/LocalDecoder/SweepRule/HigherDimension/Lift.lean`, `FT/LocalDecoder/SweepRule/HigherDimension/Threshold.lean` and `Unitary/Linked.lean`, against the
  first parent of merge afb6fe60.

**Verdict: correct.**
- The union argument of Part 5 is right. It is simpler than the labelled walks of Parts 2–4,
  and it works for any `F₂` gate matrix.
- The Lean statements say what the paper says. Nothing is hidden in the definitions, except the
  frame-model caveat, which the file states.
- The refactor left every earlier statement unchanged.

## (1) Part 5 as mathematics: correct

- **Lemma 10.** Take `w ∈ O_{t+1} \ Z_{t+1}`.
  - `w` is marked for some `∂E_{t+1}(j)`, and it is noisy for no label, since `Z` is the union.
  - `exists_excuses` applied to `G_t(j)` gives excuses marked for `∂G_t(j) = Σ_k A(j,k) ∂E_t(k)`.
    An edge with an odd total appears in some `∂E_t(k)`, so the excuse lies in `O_t`.
  - `O_0 = ∅`.
  - The lemma needs neither classes of labels nor a bound on the row size of `A`: any matrix
    over `F₂` works.
- **Lemma 11.** In Lean this is literally the new structure `Excused O Z` (`zero`, `excuse`), with
  `Excused.exists_short_walk` and `Excused.spread` proved once. The single-memory `occSet` and
  `noiseSet` are an instance of it (`Lift.excused`). So the claim "Lemma 10 is all that `Lift`
  uses" is now a theorem, not an assertion.
- **Lemma 12** is linearity of `part` for a fixed set (`Trivial.add`, `Trivial.gateMix`).
- **Proposition 13.** The induction uses `Trivial.step` with `A = O_t`, `A′ = O_{t+1}` and
  `U = O_t ∪ O_{t+1}`. All hypotheses hold:
  - `Spread U s` by `Excused.spread`;
  - the ends of `∂G` lie in `O_t`, through the odd-total edge argument;
  - the ends of `∂E_{t+1}(j)` lie in `O_{t+1}`;
  - for the faces of `X`, `corners_of_ne` (new) gives `noisy N_t(j) M_t(j)` or "marked for `∂G`"
    at the corners, that is, `Z_{t+1}` or `O_t`.

  No coarsening is needed, because the set is common to all labels. This is the simplification
  over Proposition 9.
- **Corollary 14.** `Z_t = ∅` for `t > T`. A marked vertex at time `T + R` would give a noise
  point at a time `> T + R − m ≥ T`, which is impossible. So `∂E = 0`, and `isBoundary` applies.
- **The cost.** The crowded walk is for the *union* `Z`. A noise point of the union needs a fault
  in some block at one of the 352 places, so with faults on `Bool × CLoc` at rate `p` the places
  fail at rate `2p` (`isLocalStochastic_places`: a union bound over `f : S → Bool`). With `K`
  blocks the rate is `Kp`. Correct.
- **Lemma 15** (causes across the gate). The order of operations is right for both sectors:
  - sector 0: half rounds `2t` and `2t+1`, then the gate of round `t+1`;
  - sector 1: half round `2t+1`, the gate, then half round `2t+2`.

  The gate copies errors to the same cell, so a fault of the reduced model at `(t, d)` has a
  cause in some block with the single-memory `Rel s h m q t d`. In Lean this is `NoCause`
  (quantified over both blocks), `newE2_eq_zero` and `measE2_eq_zero`. The author's script tested
  14 080 single errors and 1 500 random sets, with a control that fails when the gates are
  omitted. That is consistent.

## (2) The Lean statements

**`cnot_frame_threshold`.**
```
∀ g (schedule), local stochastic w on CLoc T L with rate p ≤ linkedRate:
∑_{Φ : ¬ ∀ P : Bool → frames, (∀ j, Compat (P j) Φ) → ∀ j, Restored2 P g (T+1+L) j} w Φ
  ≤ linkedBound T L p
```

- **Faults.** One `Φ ⊆ CLoc T L` for both blocks. A location `l ∈ Φ` permits any Pauli error at
  `l` in **both** blocks (`∀ j, Compat (P j) Φ`). This covers a faulty transversal CNOT, which
  acts on the same qubit position in both blocks, and is conservative otherwise. The Paulis are
  arbitrary and correlated, and the sum is over `Φ` for **all** `P`.
- **The schedule.** `g : ℕ → Option Bool` is fixed in advance: `some a` is a CNOT with control `a`
  and target `!a`, and `none` is no gate. The bound holds for each `g`.
  - `cnotMat g x j k = [j = k ∨ g = some (j xor x)]`. For `X` (`x = true`) the target `!a` gains
    the control's errors. For `Z` (`x = false`) the control gains the target's errors. This is
    the standard conjugation action, and I checked both cases.
  - The gate acts on data cells only (`#c.2 = 2`), at the same cell, before the first step of
    each even half round (`pre`). At even half rounds both blocks are in primal coordinates, so
    "same cell" is the same physical position.
- **Fault-free rounds.** `CLoc T L` has no locations after `T` rounds, and `Restored2` is checked
  after `T + 1 + L` rounds. So there are `L + 1` fault-free rounds, during which `g` may still
  apply gates, as the docstring says.
- **"Corrected in both blocks".** `Restored2 P g n j` says that the `Z` frame of block `j` at
  `2n` is a boundary of 3-cells and its `X` frame a coboundary of edges. The frames are deviations
  from the ideal circuit *with the same CNOT gates* (`st2`, built with `cnotFrame`). So both blocks
  carry only stabilizer errors relative to the ideal logical circuit. That is the paper's meaning.
- **The frame model.** `cnotFrame`, `half`, `run` and the action of `H` and `CCZ` are
  definitions on Pauli frames. For a single block they were linked to Hilbert space in
  `Circuit.lean` (`circ_eq`); for two blocks with CNOT that link is **not** made here. The file
  says so in its Limits ("the action of the gates on Pauli errors is a definition here; the
  theorem for state vectors is not proved in this file"). Phases are dropped, as in every frame
  model.
- **`cnot_frame_threshold_separate`.** The faults are on `Bool × CLoc` at rate `p`, with
  `2p ≤ linkedRate` and bound `linkedBound T L (2p)`. A fault at `(b, l)` permits Paulis at `l` in
  both blocks (through `Ψ.image snd`). This is again conservative, and stated.
- **Sanity checks.** `st2_none`: without gates each block is the single-memory `st`. The reduced
  model is `Dim.network` with `gateMix (cnotMat …)` (`network_eq`).

**`mem_boundaries_network`** has the hypotheses of `mem_boundaries_errors` per label:
- `N t j`, `M t j` vanish for `t ≥ T`;
- there is no crowded walk for `netNoise` (the union);
- `4m ≤ L`, `7 < L`, `m ≤ R`.

Its conclusion holds for every `j`. Faithful.

**Nothing hidden.**
- `LinkedFaults` and `linkedBound` are the single-memory ones.
- `faultSet2` takes the union over blocks through `NoCause`.
- `netNoise_subset` sends the union's noise points into the noise set of the one fault set, so
  `linked_of_crowded_of` applies with the same `β = 7` per sector and place.

Two remarks:
- The bound in `cnot_frame_threshold` does not double. That is correct, because one `Φ` already
  covers both blocks. The factor 2 appears only in the `separate` form.
- `Restored2` is only about the final frames. The logical action of the ideal CNOT on the code
  (transversal CNOT = logical CNOT on the 6 pairs) is standard and not part of the theorem. The
  docstring's "relative to the ideal circuit" makes this clear.

## (3) The refactor: statements unchanged

I extracted every declaration header up to `:=` or `where` from the three files, at `afb6fe60^1`
and at the current head, and compared them.
- **`FT/LocalDecoder/SweepRule/HigherDimension/Lift.lean`** (19 before, 24 now). The new declarations are `Excused`, `activeOf`,
  `exists_set`, `excused` and `system`. Of the old ones only `sweepSystem` and `explains` differ,
  and only by `where` against `:=`. Their types are identical, and `sweepSystem`'s body is now
  `Excused.system …`.
- **`FT/LocalDecoder/SweepRule/HigherDimension/Threshold.lean`** (14 before, 17 now). The new declarations are
  `Excused.exists_short_walk`, `Excused.spread` and `corners_of_ne`. No old statement changed,
  including `mem_boundaries_errors`, `corners_mem` and `thresholdRate`.
- **`Unitary/Linked.lean`** (33 before, 37 now). The new declarations are
  `causes_of_mem_faultSet`, `exists_cause_of`, `linked_of_crowded_of` and
  `sum_linkedFaults_le`. No old statement changed.

My extractor counts 66 old declarations, against the author's 68. The difference is in what
counts as a declaration (for example `variable` blocks and instances), not in a changed
statement. The author's claim holds on everything I compared.

## Requested changes (optional)
1. Part 5.2: note that the reduced model is general (any `A` over `F₂`), so the Lean
   `mem_boundaries_network` already covers `K` blocks and any linear gate layer. Only `CnotFrame`
   is specific to two blocks.
2. `CnotFrame.lean`: say explicitly that `Restored2` measures the deviation from the ideal circuit
   with the same gate schedule.

---

# Addendum (2026-12-25): `cnot_circuit_threshold` (state vectors, statement level)

Reviewed: `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/CnotCircuit.lean` on `claude/eager-pasteur-1slsni`.

**Verdict: the statement is a genuine logical-gate guarantee, with no hidden triviality.** Two
points are routine but not written out in Lean:
- that `IsCode2` is the tensor product of the code spaces;
- the extension to a reference system.

## (1) `cnotVec` and the derivation of the frame rule: correct

- **`cnotVec`.**
  - `cnotVec (some false) ψ (ya, yb) = ψ ya (yb + ya)`. As a map on basis states this is
    `|a, b⟩ ↦ |a, b + a⟩`: block `false` controls and block `true` is the target. It is an
    involution, and it is the standard transversal CNOT on the data.
  - `some true` is the other direction: `ψ (ya + yb) yb`.
  - `none` is the identity.
  - This matches `cnotMat` (`g = some a`: control `a`).
- **Where the gate acts.** `gate2` applies it before even half rounds only. There both blocks are
  in primal coordinates, because `circ2` dualizes both blocks in every half round (`on0 dualLin`,
  `on1 dualLin`). So "the same cell" is the same physical qubit in both blocks.
- **The frame rule.** `cnotVec_pauliV` states
  `cnotVec g (pauliV S ψ) = pauliV (cnotFrame g S) (cnotVec g ψ)`, the conjugation of the two-block
  Pauli by the gate.
  - `gate2_pauliV` lifts it to `pre`.
  - `circ2_eq` combines it with `half2_eq`, the single-block `hout_eq` for both blocks, with one
    sign obtained from `exists_one_sign`. The result is
    `circ2 P g ks ψ h = [ks = κ] s • pauliV (st2 P g h) (ideal2 g ψ h)`, with `κ` and `s`
    independent of `ψ`.

  So the definition of `cnotFrame` in `CnotFrame.lean` is now *derived* from the gate on state
  vectors. That closes the frame-model caveat of my earlier report for this circuit.

## (2) `IsCode2`: the right definition; the identification is a small gap

`IsCode2 ψ` means that every slice `ψ(·, yb)` is in the code space of block 0 and every slice
`ψ(ya, ·)` in that of block 1. With `Π₀`, `Π₁` the code projectors:
- the first condition is `(Π₀ ⊗ 1) ψ = ψ`, since `Π₀` is applied column by column;
- the second is `(1 ⊗ Π₁) ψ = ψ`.

These commute, and their product is `Π₀ ⊗ Π₁`. So `IsCode2` is exactly `ψ ∈ C₀ ⊗ C₁`, entangled
states included. The definition is right.

The gap is the link between the `IsCode` predicate and a projector or subspace, plus about 30 lines
of linear algebra. It is worth closing only as documentation: no proof depends on it, and the
theorem is stated for `IsCode2` itself. One line in the docstring ("equivalently,
`ψ ∈ C ⊗ C`") would serve readers.

`isCode2_cnotVec` proves that the gate preserves the set, as transversal CNOT on a CSS code should.
`isCode2_idealCnot` iterates this.

## (3) `Harmless2`: a genuine guarantee

For every joint Pauli error `P` on `Φ` there is one `κ`. For each `ks` there is one sign `s`, the
same for all encoded `ψ`, such that
`circ2 P g ks ψ (2(T+1+L)) = [ks = κ] s • idealCnot g ψ (T+1+L)`.

- The output state, summed over the discarded ancillas, is therefore exactly `V ψψ† V†`, with
  `V = idealCnot g · (T+1+L)` the ideal transversal CNOT circuit.
- Because `s` does not depend on `ψ`, no relative phase or logical Pauli can hide in the sign.
- The count of gates matches. `circ2` at `2(T+1+L)` has gates before the even half rounds
  `0, 2, …, 2(T+L)`, that is `T + 1 + L` of them, the same number as `idealCnot`.
- `V` acts on the code as the logical CNOT circuit. That transversal CNOT is logical CNOT on the
  6 pairs is standard and not part of the theorem. The guarantee is relative to the ideal
  physical circuit, which is the right formulation.
- `Vec2` has no reference system. The extension to a reference holds by linearity, because `κ`
  and `s` are uniform, but it is not written out.

## (4) The limits

The docstring lists:
- Pauli faults only;
- a perfect encoded start;
- two blocks;
- CNOT gates only, at most one per round in either direction (`g : ℕ → Option Bool`);
- `L + 1` final rounds with no faults, which may have gates.

These are the restrictions. Two features of the model are implicit but are not extra
restrictions:
- The CNOT itself is ideal and instantaneous, applied before step 0 of a round. Its faults are
  the Paulis at the same location in both blocks after that step (a location of `Φ` stands for
  both blocks). That is the standard treatment of a faulty two-qubit gate.
- There is no reference system (see (3)).

## Requested changes (optional)
1. `IsCode2` docstring: "equivalently `ψ ∈ C ⊗ C`, by the commuting projectors `Π ⊗ 1`, `1 ⊗ Π`".
2. Mention that a reference system follows by linearity, since `κ` and `s` do not depend on `ψ`.

I did not rebuild this module.

---

# Second addendum (2026-12-25): `cnot_hamiltonian_threshold` (statement level)

Reviewed: `FTQCLean/FT/LocalDecoder/SweepRule/Unitary/CnotHamiltonian.lean` on `claude/eager-pasteur-1slsni`,
with `IsCoupled`/`regEvolution` (`Register.lean`) and `ClockedCircuit.threshold`, `ideal` and
`outVec` (`Correlated.lean`).

**Verdict: faithful.** The theorem says that logical CNOT gates between two measurement-free
memories work under Hamiltonian noise with one common environment, at the threshold of one
memory. The definitions model this with no hidden weakening.

## (1) The coupling hypothesis

`IsCoupled qubits2 HB H η` has the fields of `IsNoise`:
- Hermitian, continuous bath terms `HB i`, with no bound;
- one Hermitian, continuous coupling `H l` for each place `l`, in
  `interactionsOn (qubits2 l)`;
- `‖H l t‖ ≤ η` on `[0, 1]`.

Here `qubits2 l = qubits l ⊎ qubits l` is the qubits of the place in **both** blocks. So `H l` may
act jointly on the two blocks and the environment, which covers a faulty transversal CNOT.

`regEvolution` is `hamiltonian_threshold`'s `evolution` on the larger register: the time-ordered
exponential of `1 ⊗ HB i + Σ_{l in step i} H l`. The environment is never renewed, and after
`22T` steps only `HB` acts.

For one block this is `hamiltonian_threshold`'s hypothesis with `qubits` replaced by `qubits2`.
`cnot_hamiltonian_threshold_separate` treats single-block couplings `H` and `H'` on the same
environment, with norm `η` each, as one place coupling of norm `2η` (`IsCoupled.add`), at
threshold `2η ≤ linkedRate`. Correct.

## (2) `idealOutput` and the figure of merit

- **`idealState g n Ψ e`.** It applies `idealCnot g · n`, the ideal transversal CNOT circuit of
  `n` rounds, to each slice `Ψ(·, e, r)`. That is `(V ⊗ 1_E ⊗ 1_R) Ψ`.
- **`idealOutput`** sums `|idealState e⟩⟨idealState e|` over `e`, tracing out the environment. The
  result is the state of data and reference after the ideal circuit on the **same** `Ψ`, with
  `n = T + 1 + L`. This is the number of gates of the noisy circuit: one before each of the
  rounds `0, …, T + L`.
- The ideal environment does not evolve. Since it is traced out and any evolution of its own would
  not touch the data, that is harmless.
- **`noisyOutput`** sums over the discarded ancillas of both blocks and the final environment basis
  (`outVec` of `twoBlocks`). It is the reduced state of data and reference after the noisy
  circuit.
- **The figure of merit.** The trace distance between the two reduced states, with an arbitrary
  reference system `R` and `Ψ` entangled across the blocks, the environment and `R`, is the right
  measure: it bounds the distinguishability of the noisy from the ideal logical circuit on every
  encoded input.

## (3) `twoBlocks.restores` is the refereed two-block result

- **The definitions.**
  - `in2Mat g h = (inj ⊗ inj) · gateBefore g h`: the gate on the data (only before even half
    rounds), then new ancillas for both blocks.
  - `gate2Mat` and `out2Mat` are tensor squares of the single-block steps.
- **`clockOp_two`.** With Pauli operators, the circuit equals `circ2` of the block frames
  (`blockPauli`) up to one phase for all states.
- **`restores2`.** `compat_blocks` turns "supported on `qubits2` of `Φ`'s places" into
  `Compat (P j) Φ` for both blocks. Then `harmless2_of_not_linked`, which I refereed in the first
  addendum, gives one `κ` and one sign. `idealMatrix_mulVec` identifies `V` with `idealCnot`.
- **No other input.** `restores` uses nothing beyond the Pauli result: the frame rule derived from
  `cnotVec` and the single-block Toom analysis.
- **The isometry fields.** `in2Mat_isometry`, `gate2Mat_isometry`, `out2Mat_complete` and
  `idealMatrix_isometry` are the tensor-square versions of the single-block facts.
- **`exists_code2`.** A product of code states gives a nonzero element of `codeSp2`.

## (4) The limits

The docstring lists:
- logical CNOT gates between two blocks only, which are not universal;
- ideal, instantaneous transversal gates coupling the same place in the two lattices;
- clean removal of the ancillas;
- dual coordinates for odd half rounds;
- a finite environment;
- a perfect encoded start;
- `L + 1` final rounds without faults;
- a bound that improves only from `L = 12 931 072` on.

These are the restrictions. Not listed, but harmless or implied:
- `hT : 0 < T` and `L ≥ 8`;
- at most one CNOT per round, from the type of `g`;
- couplings that are local per place. Unlike `long_range_threshold`, no long-range pair terms are
  allowed here.

## Requested changes (optional)
1. Mention `0 < T`, and that long-range couplings as in `LongRange.lean` are not covered for two
   blocks.

I did not rebuild this module.
