# Referee report: logical CNOT between two measurement-free memories (Part 5 and `CnotFrame.lean`)

Date: 2026-12-25. Reviewed, on `claude/eager-pasteur-1slsni`:
- Part 5 of `docs/research/dklp_logical_gates_theorem_a.md`;
- `FTQCLean/FT/SweepRule/Dim/Network.lean` (`mem_boundaries_network`);
- `FTQCLean/FT/SweepRule/Unitary/CnotFrame.lean` (`cnot_frame_threshold`,
  `cnot_frame_threshold_separate`);
- the refactor of `Dim/Lift.lean`, `Dim/Threshold.lean` and `Unitary/Linked.lean`, against the
  first parent of merge `afb6fe60`.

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
- **`Dim/Lift.lean`** (19 before, 24 now). The new declarations are `Excused`, `activeOf`,
  `exists_set`, `excused` and `system`. Of the old ones only `sweepSystem` and `explains` differ,
  and only by `where` against `:=`. Their types are identical, and `sweepSystem`'s body is now
  `Excused.system …`.
- **`Dim/Threshold.lean`** (14 before, 17 now). The new declarations are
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
