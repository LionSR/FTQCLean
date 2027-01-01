# Referee report: the crowded-walk lemma for the measurement-free 4D memory (`dklp_measurement_free_next.md`)

Date: 2026-12-25. Reviewed: the section "The lemma in full" of `dklp_measurement_free_next.md` and
`scripts/crowded_walk_check.py`, both on `claude/eager-pasteur-1slsni` (at ebfd0df5), together
with the Lean definitions they use. My scripts are `scripts/referee_dklp/crowded_adversarial.py`
and `crowded_interleave.py`.

**Verdict: correct.**
- Lemma 1, Corollary 2, Lemma 3, Lemma 4 and Proposition 5 hold as stated.
- The constants are right.
- The hypotheses of `expands_linked`, `amplitudes_hamiltonian` and
  `traceDistance_le_of_amplitudes` are matched correctly. In particular, overlapping locations are
  allowed.

The remarks below are minor. One concerns the numerics: Lemma 1 is loose by a factor of about 3
to 4 in every configuration, and no test can come close to its bound. This is a property of the
inequality, not a sign of an error.

## 1. Lemma 1 and Corollary 2: correct

**Lemma 1, line by line.**
- The far relation matches `ClusterCount.farRel`: `g(min #S #S') < δ x y` for all pairs.
  Clusters are the linked sets (`linked_iff_irred`, with `Linked.join` at
  `δ x y ≤ g(min #A #B)`).
- For two clusters of class `i`: `G 4^i < δ ≤ 2|j−k| + 8`, so `|j − k| > (G4^i − 8)/2`. This is
  `≥ G4^i/4` because `G4^i ≥ 16`.
- The `r_i` chosen indices of class `i` are pairwise more than `G4^i/4` apart, all in
  `[0, m)`, so `(r_i − 1) G4^i/4 < m`.
- By (ii), each cluster serves fewer than `β' 2^(i+1)` indices.
- The sums are `Σ_{i≤I} 2^i < 2·2^I ≤ 2M` and `Σ 2^(−i) < 2`, which gives
  `#J < 4β'M + 16β'm/G`.
- No triangle inequality is used, and none is needed.

**Corollary 2.** `G = 64αβ'` makes both terms `m/(4α)`, against `m ≤ 2α#J`. Correct.

*Wording:* if `m < 16αβ'`, then `M = n₀ − 1 = 0` is not allowed in the lemma. The claim is then
trivial, because `J ≠ ∅` gives a cluster with at least `1 = n₀` points. The proof should say so
instead of "would be a bound with `M ≥ 1`".

**Adversarial tests.** The author's tests reached at most 0.17 of the bound. I tried to get
closer, with `δ` set to its largest allowed value, `2|j−k| + 8`, which makes sets far as easily
as possible:
- (A) one cluster per class, in increasing or decreasing order, with tops at `2^(I+1) − 1` or
  `2^I`;
- (B) ruler patterns in base 4, so that class `i` recurs at its critical spacing;
- (C) hill climbing over sequences of cluster sizes;
- (D) `crowded_interleave.py`: spread clusters, two halves joined at the largest allowed gap
  `G s²`, with smaller clusters inserted into the gaps.

The cases were `G = 16, 32, 64, 256` and `β' = 1, 2, 3`. I checked that the placed sets are the
cluster decomposition by computing the decomposition directly, on 30 small cases.

**Results.** There were no violations. The largest ratio of the two sides is **0.246**: a single
cluster, `β'M` against `4β'M`. Hill climbing reached 0.235, and the interleaved construction 0.21.

**Why 1 cannot be approached.** Every two clusters need index distance `> (G − 8)/2`, whatever
their classes. The lemma's count per class ignores this. With `K = 2m/G` and `n_i` clusters of
class `i`, the constraints are `Σ n_i ≤ K + 1` and `n_i ≤ 1 + K/4^i`. Under them, `#J` is at most
about `(8/3) β' K + O(β'M)`. So the worst case is about `1/3` to `1/4` of the bound. The proof is
what certifies the lemma, and I have checked it.

## 2. Lemma 3: correct

I checked each part against `Reduction.lean`, `FT/LocalDecoder/SweepRule/HigherDimension/Probability.lean` and `FT/LocalDecoder/SweepRule/HigherDimension/Dual.lean`.

- **Coordinates.** `st_succ` reads `st P (h+1) k c = half … (!k) (dualCell c)`, and `dualCell (v, S) = (−v, Sᶜ)`
  holds exactly, with no shift. So the vertex in half round `h` is `(−1)^h` times the vertex in
  even coordinates. This gives `x(l) = ±v`. The noise points of sector `s` live in the coordinates
  of half round `2t + s`, which gives `σ_s`.
- **Time.** `exists_place` gives `n = t + 1`. The three cases of `Rel` give
  `2n − h = 2 − s, 4 − s, 3 − s`.
- **Space.** I checked every link of the chain:
  - `w − d.1 = shift I + shift I'` with `#I ≤ 2` and `I' ⊆ d.2`, so each coordinate is 0, 1 or 2;
  - in the cases `nearM` and `nearW`, `|q.1 − d.1| ≤ 1`: `edg` moves by `sh s j`, and `fwd` and `{q}`
    do not move;
  - in the case `nearU`, `dualCell d ∈ cof q ∪ {q}` gives `|q.1 + d.1| ≤ 1`;
  - `supp` (in `Frame.lean`) moves `v` by at most `sh s (par i b)`, so `|q.1 − v| ≤ 1`.
- **Signs.** I wrote out the sign bookkeeping. In the same-parity cases `|x(l) − σ_s(w)| = |v − w|`,
  and in the other-parity case it is `|v + w|`. Both are at most `1 + 1 + 2`. The torus norm
  `valMinAbs` satisfies the triangle inequality.
- **Count.** `card_effects_le` gives at most 7 faults `z` per location, the same bound as in the
  `of_causes` call of `frame_threshold`. Given `z` and a place (`placeCount 4 = 352`), the point is
  `(t + 1, d.1 + shift q.1 + shift q.2.1)`. So `β' = 2464`.
- I reran the author's enumeration and got the same: space distance at most 2, `2n − h` takes the
  values 1 to 4, and a location causes at most 154 noise points. The bounds 4 and 2464 are safe.

*Remark.* `exists_place` is stated for `noiseSet (newErrors Ψ) (measurementErrors Ψ)` with
`Ψ = faultSet P T s`, and this is also the set in `Good` and `mem_boundaries_errors`. Lemma 3
should be stated for this set. It equals `noiseSet (newE P s) (measE P s)` up to time `T + 1`,
and both are empty after.

## 3. Lemma 4: correct

- (ii) holds because `Crowded` has `InjOn` positions: different `j ∈ J` are different noise points.
- (i) holds:
  - in time, `|h_j − h_k| ≤ 2|n_j − n_k| + 3`, and `|n_j − n_k| ≤ |j − k|` because truncation by
    `toNat` is 1-Lipschitz;
  - in space, `|w_j − w_k| ≤ 2|j − k|` (steps `Stp.space ∈ [−2, 2]`, and `proj` does not increase
    `valMinAbs`), plus 4 + 4;
  - together, `δ ≤ 2|j − k| + 8`.

## 4. Proposition 5: correct

- `Harmless` (now in `Circuit.lean`) is uniform in `ψ`: one sign and one `κ` for all `ψ`.
- The proof of `circuit_threshold` derives it, for each `P`, from `Restored P (T+1+L)` via
  `circ_eq`. This step uses no noise, so it can be split off, as the note says.
- `¬Restored` gives a sector that is not `Good`, by `restored_of_good`.
- `Good` is about `Dim.errors toomRule (newErrors Ψ) (measurementErrors Ψ) (T + 1 + L)`.
  `mem_boundaries_errors` applies with `T + 1`, `R = L` and `m = ⌊L/4⌋`. Its hypotheses hold:
  - `m > 0`, `4m ≤ L`, `7 < L` and `m ≤ R` follow from `L ≥ 8`;
  - `N t = M t = 0` for `t ≥ T + 1` holds because `Ψ ⊆ Loc (T + 1)`;
  - `IsChain 2` is `isChain_newErrors`;
  - `toomRule` is eroding.
- So the noise set is crowded with `(rate 4 = 82, m)`, and Lemma 4 applies.
- The event "a linked set with at least `n₀` points" does not depend on the sector, so no factor 2
  is needed. Correct.

## 5. Constants and `expands_linked`: correct

- `16αβ' = 3 232 768` and `G = 12 931 072`.
- Balls: the count is `(2r+1)` values of `h` × `(2r+1)^4` values of `x` (or `L^4 ≤ (2r+1)^4`) ×
  11 steps × 16 direction sets. That is `≤ 32 (r+1)^5 · 176 = 5632 (r+1)^5`.
- `g(s) + 1 ≤ e^(17√s)`: `G + 1 = 12 931 073 < e^17 ≈ 2.415·10^7`, and
  `u⁴ ≤ e^(4(u−1)) ≤ e^(17(u−1))` for `u ≥ 1`.
- The threshold: `linkThreshold 5632 5 17 = e^(−477)/45056`, whose log₁₀ is
  `−207.16 − 4.65 = −211.8`.
- The hypotheses `hδ` and `hg` hold.
- The conclusion of `expands_linked` is `∃ ε ≤ exp(#V (p/p₀)^n₀) − 1, Expands p univ (ind …) ε`,
  with `#CLoc = 2T · 11 · 16 L⁴ = 352 T L⁴`. This matches the note.
- The comparison figures also check out:
  - `thresholdRate 4 = (352 · 3750^164)^(−352)`, about `10^(−207 233)`;
  - `(θ/causes)^7` is about `10^(−1 450 670)`;
  - `2 · rate 4 · placeCount 4 = 57 728`.

## 6. The Hamiltonian module (the note's Section 5): correct

- **`IsLabelling`** (in `PeriodHamiltonian.lean`) has only `zero` and `add`, the latter on `toSymp`,
  for each location separately. There is no condition linking two locations. So overlapping
  supports are allowed.
- **`IsPeriod`** asks for Hermitian, continuous bath terms; Hermitian location terms with
  continuous coefficients; and `‖term‖ ≤ η` on `[0, 1]`. There is no disjointness or commutation
  condition.
- **The labelling.** Restricting a Pauli `(z, x)` on `Anc ⊕ Dat` to `supp l` is additive on
  `toSymp`, with phase 0, so it is a labelling.
- **The decomposition.** Expand `H_l(t)` in Paulis on `supp l`, keeping one label per Pauli (for
  example the one supported on `supp l`) and coefficient 0 for the others.
  - The coefficients `2^(−k) Tr_supp(P H_l(t))` are continuous in `t` and Hermitian.
  - The term equals `H_l(t)`, so its norm is at most `η`.
- **`Amplitudes.mul`** needs disjoint location sets for different periods. They are disjoint,
  because the step is part of the name of the location.
- **A good path is a multiple of `ψ`.**
  - The amplitude of `Φ` is a sum over Pauli frames `P` compatible with `Φ`: products at the
    locations of each step, which are Paulis up to phase, whatever the overlaps. Each frame `P`
    comes with an operator on the environment.
  - `Harmless Φ` gives `circ P ks ψ = [ks = κ_P] s_P ψ`, with `κ_P` and `s_P` independent of `ψ`.
  - So for each `k = (ks, environment basis vector)`, `y Φ k` is a scalar times `ψ`. This is
    exactly `hgood`, and it needs the uniform form of `Harmless`.
- **The other hypotheses** come from `Amplitudes.bounded` and `preserves`.
- **Caveat to state.** Odd half rounds are written in dual coordinates, with ideal Hadamard
  gates on the data. A physical Hamiltonian term `H_l` therefore enters Lean conjugated by
  Hadamard gates on its qubits. This keeps its support and its norm, so nothing changes, but the
  note should say so.

## Requested changes
1. Corollary 2: treat `m < 16αβ'` (`n₀ = 1`) directly.
2. Lemma 3: state it for `noiseSet` of `faultSet P T s`, the set used by `exists_place` and
   `mem_boundaries_errors`.
3. §6 of the note: say that Lemma 1 is loose by a factor of 3 to 4 at most configurations (worst
   adversarial ratio 0.25, and about 1/3 by the counting above), so that numerical closeness
   cannot be expected. Optionally cite the adversarial scripts.
4. §5 of the note: mention that the dual coordinates conjugate `H_l` by local Hadamard gates, and
   how the Pauli coefficients of `H_l` give `h s t x`.
