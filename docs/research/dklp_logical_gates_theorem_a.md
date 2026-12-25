# Logical gates with Toom's rule: orientation of the Hadamard gate, and Theorem A for CNOT

**Status, 2026-12-25.** Paper only, nothing in Lean. Parts 1 and 2 are refereed: *correct* (`referee_dklp_theorem_a.md`), and the three requested changes are made. Part 3 is a sketch and not refereed. It follows `dklp_logical_gates_proposal.md` and `dklp_logical_gates_prior_art.md`. `CZ` is dropped. Names in `code` are in `FTQCLean/FT/SweepRule/`.

**Notation.** Faces `c = (v, S)`, `v ∈ (ℤ/L)^4`, `#S = 2`; the centre of `c` is `v + e_S / 2`, `e_S = ∑_{i ∈ S} e_i`. `u = (1, 1, 1, 1)`. `∂` is the boundary (`boundary`). Toom's rule flips `(v, S)` if both edges `(v, {i})`, `i ∈ S`, are marked.
As in `Unitary/`, a `Z` error on the face `c` is stored at `c`, and an `X` error on the face `c` is stored at `π(c) = (−v, Sᶜ)` (`dualCell`). In both sectors the rule is Toom's rule for the stored chain.

## Part 1. The Hadamard gate by duality

A Hadamard gate on every qubit exchanges `X` and `Z` errors, and then the qubits have to be relabelled by a duality. There are two natural ones:

- `π(v, S) = (−v, Sᶜ)`. On centres it is the point reflection `x ↦ u/2 − x`. `π² = 1`.
- `φ(v, S) = (v + e_S, Sᶜ)`. On centres it is the translation `x ↦ x + u/2`. This is the transpose map of Ponarovsky, arXiv:2610.38847, Definition 4.31.

Both map the `X` checks (the faces of an edge) to the `Z` checks (the faces of a 3-cell), and back.

**Lemma 1 (with `π`).** The gate `H_π` = (Hadamard on all qubits, then `π`) exchanges the two stored chains and moves no cell.

*Proof.* A `Z` error on `c`, stored at `c`, becomes an `X` error on `π(c)`, stored at `π(π(c)) = c`. An `X` error stored at `c` is on the face `π(c)`. It becomes a `Z` error on `π(π(c)) = c`, stored at `c`. ∎

So Toom's rule after the gate is the same rule, in the same direction, on the same chain. **The orientation is right with `π`.** This is not an accident: in the primal lattice the rule of the `X` sector runs against the rule of the `Z` sector, and the reflection turns
one into the other.

**Lemma 2 (with `φ`).** The gate `H_φ` exchanges the two stored chains and reflects them: a `Z` error stored at `(v, S)` becomes an `X` error stored at `(−v − e_S, S)`.

*Proof.* The new `X` error is on `φ(v, S) = (v + e_S, Sᶜ)` and is stored at `π(φ(v, S)) = (−v − e_S, S)`. ∎

So with the rules of `Unitary/` the direction of the rule, seen from the errors, is reversed by every `H_φ`. **What is proved for the 4D rule is that the proof breaks:** with the reversed direction the excuses are at `w + e_I`, so the progress condition of Lemma 4 fails. That the rule itself fails is shown only for its planar analogue.

*The planar majority automaton* replaces a site by the majority of the site and two neighbours. It is a different system from Toom's rule on 2-chains of the 4D code, so the following is an analogy and not a proof for the 4D rule. If the direction alternates, the composed
rule is not an eroder. Let `N`, `W` be the two neighbours of the first rule and `−N`, `−W` those of the second. Any two zeros among the site and its two neighbours force a zero. So the sets of zeros that force a zero for the composed rule are the sets
`(z₁ + A₁) ∪ (z₂ + A₂)`, with `{z₁, z₂}` one of `{0, −N}`, `{0, −W}`, `{−N, −W}` and each of `A₁`, `A₂` one of `{0, N}`, `{0, W}`, `{N, W}`. In all 27 cases the origin is in the convex hull. Either it is in the set, or the set contains two opposite points: `N` and `−N`, `W` and `−W`, or
`N − W` and `W − N`. So the intersection of the convex hulls contains the origin and is not empty, and by Toom's criterion (as quoted in arXiv:2202.10999) the rule does not erase
islands. The simulation, also of the planar automaton, shows it: with a fixed direction a square, a diamond and two hexagons of radius 4, 8 and 16 disappear in 13 to 65 rounds, with alternating directions none of them does.

*Remedies with `φ`.*
1. Both sectors sweep in the direction `+` of the primal lattice, as Ponarovsky does. Then `H_φ` keeps the direction and moves the errors by `u/2`. For one block this is harmless. But blocks with different numbers of `H_φ` are moved by different amounts, and a proof with CNOT
   gates between them has excuses at different displacements, which can cost more height than a round gains. I do not see a proof for arbitrary circuits.
2. Use `π`.

**Conclusion.** `H` by duality is fine in the form `H_π`, and it is then the simplest gate of all: it exchanges two labels. As a map of the torus `π` is a point reflection and moves a face by a distance up to about `L`. **But the standard folded layout of a torus already makes it local.** On centres `π` is `y ↦ 1/2 − y` in every coordinate. Fold each coordinate circle at the two fixed points `1/4` and
`L/2 + 1/4` of this map. Then `c` and `π(c)` are on the same site, and `H_π` is a Hadamard gate on every qubit and a swap of qubits within each site. The fold does not increase distances, so the checks, Toom's rule and a transversal CNOT between two folded blocks stay local. A torus that is laid out locally in `ℝ^4` needs such a fold anyway, so **`H_π` costs no
extra geometry**, only the swaps. In `Unitary/` the relabelling `dualize` is a change of coordinates and needs no operation. As a gate it does.

*Logical action.* `H_π` maps `X` checks to `Z` checks and `X` logical operators to `Z` logical operators. On homology the reflection is trivial over `F₂`, so on the 6 logical qubits it is a Hadamard gate on each, with the permutation `S ↔ Sᶜ`. (Not needed below.)

## Part 2. Theorem A

### 2.1 The model

`Λ` is a finite set of *labels*, one for each pair (block, sector). The state is a 2-chain `E_t(j)` for each `j ∈ Λ`: the deviation from the ideal circuit in the stored form. `E_0 = 0`. In the round `t` first the gates act, then new errors `N_t(j)` (2-chains) appear, the syndrome is read with
errors `M_t(j)`, and Toom's rule acts:

    G_t(j) = ∑_k A_t(j, k) E_t(k),
    E_{t+1}(j) = G_t(j) + N_t(j) + correction(∂(G_t(j) + N_t(j)) + M_t(j)).

*CNOT.* A layer of transversal CNOT gates on disjoint pairs of blocks `a → b` acts by `X_b += X_a`, `Z_a += Z_b`. So the labels are divided into pairs and single labels, and `A_t = 1 + P_t`, where `P_t(j, k) = 1` for at most one `k` for every `j`, and `{j, k}` is then a pair. Write `j ~_t k` if `j = k` or
`{j, k}` is a pair of the layer `t`. A label has at most 2 labels `k ~_t j`. A layer can be empty, and the layers are arbitrary and known in advance.

*Faults.* The set of all faults, new errors on faces and errors of syndromes on edges, for all rounds `t < T` and all labels, is local stochastic with rate `p`. In the rounds `T ≤ t < T + R` there are no faults, but there may be gates.

**Theorem A.** Let `L ≥ 8` and `R ≥ ⌊L/4⌋`. There is `p₀ > 0`, which depends neither on `L`, `T`, nor on the number of labels or the gates, such that for `p ≤ p₀`, except with probability at most

    #Λ · T · L^4 · (p / p₀)^(⌊L/4⌋ / (2 α K)),       α = rate 4 = 82,  K = placeCount 4 = 352,

every `E_{T+R}(j)` is the boundary of a chain of 3-cells. One can take `p₀ = ((K · (14 · 5^4)^(2α))^K)⁻¹`.

So a CNOT layer is allowed in every round, with one round of the rule between two layers.

### 2.2 Excuses

Call a vertex *marked* for a 1-chain `σ` if it is an end of an edge of `σ` (`Marked`). Let

    S_0(j) = ∅,     S_{t+1}(j) = {marked vertices of ∂E_{t+1}(j)} ∪ F_{t+1}(j),

where `F_{t+1}(j)` are the noise points, the vertices near a fault of the label `j` in the round `t` (`noisy (N_t(j)) (M_t(j))`).

**Lemma 3.** Let `w ∈ S_{t+1}(j) \ F_{t+1}(j)`. For every direction `i` there are `k ~_t j` and `I ∌ i`, `#I ≤ 2`, with `w − e_I ∈ S_t(k)`; and there are `k ~_t j` and `I ≠ ∅`, `#I ≤ 2`, with `w − e_I ∈ S_t(k)`.

*Proof.* `exists_excuses` holds for an arbitrary chain before the round. For `G_t(j)` it gives such an `I` with `w − e_I` marked for `∂G_t(j)`. Now `∂G_t(j) = ∑_{k} A_t(j, k) ∂E_t(k)`. An edge of the left side is an edge of some `∂E_t(k)` with `A_t(j, k) = 1`. So `w − e_I` is marked for this `∂E_t(k)`. ∎

The label `k` may be different for different directions, and may change from round to round.

### 2.3 Walks

Work on `ℤ^4 × Λ`, with the torus unrolled as in `Lift.lean`. The heights are those of `Lift.lean` and do not see the label: `ℓ_i(x, j) = x_i`, `ℓ_none(x, j) = −∑ x_i`. The graph `𝒢` has the points `(t, x, j)`. Two different points `(t, x, j)`, `(t', x', j')` are linked if
`|x_i − x'_i| ≤ 2` for all `i` and

- `t = t'` and `j ~_t j'`, or
- `t' = t + 1` and `j ~_t j'` (or the same with the points exchanged).

**Lemma 4.** With the excuses of Lemma 3 this is a `System` with `Explains` (`Explanation.lean`) for `𝒢`, with the same constants as in `Lift.lean`.

*Proof.* The conditions, one by one.
- *Arrow:* an excuse `(t, x − e_I, k)` of `(t + 1, x, j)` has `k ~_t j` and coordinates at distance at most 1.
- *Fork:* two excuses of `(t + 1, x, j)` have labels `k, k' ~_t j`. As `~_t` is an equivalence relation with classes of at most 2 elements, `k ~_t k'`. The coordinates differ by at most 1.
- *Sum of heights, cost of a link, progress:* these involve only the coordinates `x`, not the label. The progress in one round is `ℓ_none(x − e_I) ≥ ℓ_none(x) + 1` for `I ≠ ∅`, and `ℓ_i(x − e_I) = ℓ_i(x)` for `i ∉ I`. This is the same computation as in `explains`, and it is the only place where the
  direction of the rule enters. ∎

**The sets at one gate.** For a label `j` and a round `t` let

    U_t(j) = ⋃_{k ~_t j} S_t(k) ∪ ⋃_{k ~_t j} S_{t+1}(k).

It is a set of vertices of the torus, and depends only on the class of `j`.

**Lemma 5.** Let `x, y` be connected in `U_t(j)` by steps between vertices of `U_t(j)` at distance at most 1 in each coordinate, lifted to a path in `ℤ^4`. Then for every direction `i` there is a closed walk in `𝒢` with a nonempty set `F` of noise points on it, which reaches a time `≥ t`, with

    length + 2 · 5 · |x_i − y_i| ≤ α (#F − 1).

*Proof.* This is `exists_walk_of_path`. Its input is: every point of the path has representatives, one for each height, which are not lower than the point for this height, and the representatives of two neighbours on the path are linked in `𝒢` or equal.
Lift a vertex `x` of the path to a labelled point as follows. If `x ∈ S_t(k)` for some `k ~_t j`, take `(x, k)`, and let all its representatives be `(t, x, k)`. If not, `x ∈ S_{t+1}(k)` for some `k ~_t j`. If `x ∈ F_{t+1}(k)`, let all representatives be `(t + 1, x, k)`. Otherwise let them be the excuses
`(t, x − e_I, k')`, `k' ~_t k`, of Lemma 3.
All representatives have a label in the class of `j` for `~_t`, a time `t` or `t + 1`, and are not lower. The coordinates of representatives of two neighbours differ by at most 2. So the link exists if both times are `t` (labels `~_t`) or if they are `t` and `t + 1` (labels `~_t`).
**The case that both times are `t + 1` needs care:** then the labels `k, k'` satisfy `k ~_t k'`, and `𝒢` as defined has a link at the time `t + 1` only for `~_{t+1}`. So add to `𝒢` the links between `(t, x, j)` and `(t, x', j')` with `j ~_{t−1} j'`. Then all cases are linked. The rest of the proof uses only these facts. ∎

*Number of neighbours in `𝒢`, with the added links.* The step in time has 3 values and the step in space at most `5^4`. Given these, the new label is in the class of the old one for `~_t` or `~_{t−1}`: at most 2 choices for a step in time (`~_t` forward, `~_{t−1}` backward), and at most 3 for a step at equal time. So a step
has at most `(2 + 3 + 2) · 5^4 = 7 · 5^4` values, and with the choice of the noise points among the steps, `14 · 5^4` for each step.

**Lemma 6 (no crowded walk).** Say that there is a *crowded walk* if there are `m` steps in `𝒢` (on the torus), from a noise point, which meet at least `m / (2α)` different noise points. Let `4m ≤ L`, `m ≥ 1`, and assume that there is no crowded walk. Then for `x, y` as in Lemma 5, `2 |x_i − y_i| < m`, and there is a noise point at a time
`s > t − m`.

*Proof.* `exists_short_walk` and `crowded_of_walk`. They cut the closed walk of Lemma 5 into pieces of length `m`. Different noise points of `ℤ^4 × Λ` in one piece stay different on the torus, since `2m ≤ L`, and the label is kept. ∎

**Probability.** There are at most `#Λ T L^4` starts and `(14 · 5^4)^m` choices of the steps and of the subset. For a given choice at least `m / (2α)` given labelled points are noise points. By `sum_noisy_le`, whose proof is for one label and is the same with the label as a part of the place, this has probability at most `q^(m/(2α))`,
`q = K p^(1/K)`. Here `K = 352` counts the places of a fault for one noise point of the same label. With `m = ⌊L/4⌋` this is the bound of Theorem A (`rate_arith` with `a = 14 · 5^4`).

### 2.4 The homological step in full

From here on there is no crowded walk, `m = ⌊L/4⌋ ≥ 2`, `s = ⌊m/2⌋`. So `4s + 3 ≤ 2m + 3 < L`. By Lemma 6 every connected part of every `U_t(j)` has size at most `s` (`Spread (U_t(j)) s`).

Recall from `LogicalClass.lean`, for a set `A` of vertices and a chain `E`: for a representative `r` of a component of `A`, `part A σ r` is the part of `σ` on this component. `Trivial A s E` says: there are 2-chains `D_r`, one for each vertex `r`, supported within distance `s` from `r`, with

    ∂D_r = part A (∂E) r   for all r,     and     E + ∑_r D_r is a boundary of a 3-chain.

In words: closing the syndrome in small boxes, component by component, gives a stabilizer. `EndsIn σ A` says that both ends of all edges of `σ` are in `A`.

**`Trivial.step` (proved in Lean).** Let `4s + 3 < L`, `E`, `X` 2-chains, `Spread U s`, `A, A' ⊆ U`, `EndsIn (∂E) A`, `EndsIn (∂(E + X)) A'`, and for every face `(v, S)` of `X` let `v` and all `v + e_i`, `i ∈ S`, be in `U`. Then `Trivial A s E` implies `Trivial A' s (E + X)`.

**Lemma 7 (coarsening).** Let `Spread U s`, `4s + 3 < L`, `A ⊆ U`, `EndsIn (∂E) A`, and `Trivial A s E`. Then `Trivial U s E`.

*Proof.* `Trivial.step` with `X = 0` and `A' = U`. The conditions hold: `U ⊆ U`; the ends of `∂(E + 0) = ∂E` are in `A ⊆ U`; `X` has no faces. ∎

*What this contains.* The components of `U` are unions of components of `A` and other vertices. The chains `D_r` for `A` are replaced by new ones for `U`. That the class does not change is because, for one component of `U`, the old and the new closing chains together have no boundary and lie in a box of side `4s + 3 < L`, so they
bound. This is in the proof of `Trivial.step`.

**Lemma 8 (sums, for one and the same set).** If `Trivial U s E` and `Trivial U s E'`, then `Trivial U s (E + E')`.

*Proof.* Let `D_r`, `D'_r` be the closing chains. Take `D_r + D'_r`. It is a 2-chain, supported within distance `s` from `r`. Since `part U · r` is additive in the chain, for a fixed `U`,

    ∂(D_r + D'_r) = part U (∂E) r + part U (∂E') r = part U (∂(E + E')) r.

And `(E + E') + ∑_r (D_r + D'_r) = (E + ∑_r D_r) + (E' + ∑_r D'_r)` is a sum of two boundaries. ∎

The point is to go to a common set *before* the sum. For the two different sets `S_t(k)`, `S_t(k')` the parts do not add. No spread condition on the marks of the sum alone is needed.

**Proposition 9.** `Trivial (S_t(j)) s (E_t(j))` for all `t` and `j`.

*Proof.* Induction on `t`. For `t = 0`, `E = 0` (`trivial_zero`). Let it hold for `t` and all labels. Fix `j` and `U = U_t(j)`. `Spread U s` holds by Lemma 6.
1. For `k ~_t j`: `S_t(k) ⊆ U` and the ends of `∂E_t(k)` are in `S_t(k)`. By Lemma 7, `Trivial U s (E_t(k))`.
2. `G_t(j)` is a sum of `E_t(k)` with `k ~_t j`. By Lemma 8, `Trivial U s (G_t(j))`.
3. Let `X = N_t(j) + correction(…)`, so `E_{t+1}(j) = G_t(j) + X`. Apply `Trivial.step` with `A = U` and `A' = S_{t+1}(j) ⊆ U`. The ends of `∂G_t(j)` are in `⋃_k S_t(k) ⊆ U`. The ends of `∂E_{t+1}(j)` are in `S_{t+1}(j)`.
   *The faces of `X`.* Let `(v, S)` be a face of `X`. If `v` is touched by a fault of the label `j` (`Touched`), then `v` and `v + e_i`, `i ∈ S`, are noise points, so in `F_{t+1}(j) ⊆ U`. If not, `N_t(j)` is 0 at the face, so the rule flips it, and the record at the forward edges of `v` is `∂G_t(j)`. Both edges `(v, {i})`, `i ∈ S`, are marked, so `v` and
   `v + e_i` are marked for `∂G_t(j)`, and in `⋃_k S_t(k) ⊆ U`. (This is the proof of `corners_mem` with `G_t(j)` for the chain before the round. The Lean statement is only for the chain `errors φ N M t`. For Theorem A it must be restated for an arbitrary chain before the round; its proof allows this.)
   So `Trivial (S_{t+1}(j)) s (E_{t+1}(j))`. ∎

**End of the proof of Theorem A.** At the time `t = T + R`, `R ≥ m`: if some `S_t(j)` had a point, Lemma 6 for the path of one point would give a noise point at a time `> T + R − m ≥ T`. Noise points have times at most `T`. So all `S_{T+R}(j)` are empty, and `∂E_{T+R}(j) = 0`. By Proposition 9 and
`Trivial.isBoundary` (`2s + 1 < L`), `E_{T+R}(j)` is a boundary. ∎

### 2.5 Remarks

- **Other gates.** Nothing used that `A_t` comes from CNOT gates, except the classes with at most 2 labels. For `H_π` the label map is a permutation, `A_t(j, k) = 1` for `k = τ(j)`, `τ` an involution. With `j ~_t τ(j)` all lemmas hold as they stand. So **Theorem A holds for layers of CNOT and `H_π`**, on disjoint blocks. For classes with at most `w`
  labels, replace `14` by a constant that grows with `w`. With `H_φ` Lemma 4 fails in the progress condition (Part 1).
- **What the statement means.** `E_t(j)` is the deviation from the ideal circuit. That a transversal CNOT is a logical CNOT on each of the 6 pairs of logical qubits is standard and not part of the theorem.
- **Constants.** `p₀` is about `10^(−228 000)`, against `10^(−207 000)` for one label. The method of linked sets (`Unitary/Linked.lean`) would give a better one, for blocks on a lattice with gates between neighbours.

### 2.6 Compared with Ponarovsky, arXiv:2610.38847

I read his Sections 4.5, 4.6 and 5.1, and 5.2 to Definition 5.25. I did not check his proof.

| | Ponarovsky | Here |
|---|---|---|
| Errors through gates | Claim 4.37 and Corollary 4.38: Pauli errors through the *teleportation* gadgets for `S`, `T`, `H`; transversal `CX` is taken as transversal | A linear map on labels. No teleportation, no conditioned gates |
| Links between blocks | Definition 5.14: the base graph links vertices at the times `t`, `t + 1` whose faces are in one gate. Definition 5.17 adds forks | Section 2.3: links between labels in one class, at one time or at consecutive times. The same idea |
| Where the marks come from | The contour is the set of all marked vertices, with arrows along the base graph | Lemma 3: a marked vertex of the *sum* has an excuse in *one* of the summands, for every direction separately |
| Homology | Corollary 5.11: gates are put in an order, and each step changes few qubits. The class cannot change while no register has a connected syndrome of size `c n` at any step | Lemmas 7, 8, Proposition 9: a whole layer at once. The union of the marks of the two blocks is used, then the sum |
| Hadamard | Teleported, "for the sake of the proof"; `H_φ` only inside a correction cycle | `H_π` as a gate in any round. Part 1 says why `φ` is a problem |
| Noise, measurement | Syndromes measured, classical logic, stochastic Pauli noise | Theorem A is also stochastic, with errors in syndromes. The circuit without measurement and general noise are Theorem B, not done |

**So Theorem A for CNOT alone is not a new result in substance.** It is a formal version of a known idea with a different treatment of homology. What is new is `H_π` as a gate in every round, and Theorem B for which it is a lemma.

### 2.7 Lean

`System`, `Explains`, `reg_cluster` and `exists_cover_path` are stated for any type of points and any graph, so `ℤ^4 × Λ` can be used. `Trivial.step` and `exists_excuses` are for arbitrary chains; `corners_mem` must be restated for an arbitrary chain before the round. To be done again with labels: `Lift.lean` (299 lines), `Window.lean` (198), `Probability.lean` (231), `Threshold.lean` (284). `Lift` and `Window` are written for the graph
`nearGraph d` on `ℤ^d`, not for a general one.

| Part | Lines |
|---|---|
| Model with labels, Lemma 3, the system and the graph | 150–200 |
| Lemma 5 | 120–170 |
| Crowded walks and their number | 200–280 |
| Lemmas 7, 8, Proposition 9 | 80–120 |
| Theorem A | 80–120 |
| **Total** | **630–890** |

My estimates have been too low before; a limit of 1000 is realistic. An alternative is to generalize the four files to labels, with `Λ` = one point as the old case. That avoids double code but changes files that other theorems use.

### 2.8 Points for the referee

All four were checked and found right; for point 4 see the restriction to the planar automaton in Part 1.

1. Lemma 5, the links at the time `t + 1`, and the count of neighbours.
2. Lemma 6: that a piece of the walk on the torus, with labels, still has different noise points.
3. Lemma 8 and step 3 of Proposition 9.
4. Part 1: the claim that the composed rule is not an eroder, and Lemma 2.

## Part 3. Sketch of Theorem B

**A sketch, not a proof.** Written before the referee's verdict on Part 2, and not refereed. No check by computer.

### 3.1 The circuit

There are blocks `b ∈ B`, each with the data and the ancillas of `Unitary/`, stored folded (Part 1). In every round all blocks run the two half rounds of `Unitary/` in parallel: 22 steps. Then follows one layer of logical gates, step 23: transversal CNOT on disjoint pairs of blocks, `H_π` on other blocks, nothing on the rest. The
circuit is fixed in advance. After `T` rounds there are `L + 1` rounds without faults. No measurement, no classical computation.

*A simplification for `H_π`.* `H_π` is the operator `dualize` of `Circuit.lean`, on one block. Every half round already ends with `dualize`, as a change of coordinates, and `dualize_dualize` says that two of them cancel. So a block with a gate `H_π` just skips one change of coordinates.

*The ideal circuit.* Let `V` be the product of the gate layers alone, a unitary on the data of all blocks. It maps the code space (`IsCode` in every block, the other blocks fixed) to itself.

**Theorem B (target).** With the noise of `memory_threshold` (adversary on random faulty locations), the state of data and reference is within `linkedBound` of `V Ψ`. With the noise of `hamiltonian_threshold` or `hamiltonian_threshold_correlated` it is within `3` or `4` times this bound. The threshold and the bound have the constants of 3.4.

### 3.2 What changes in the conclusion

Very little. For a harmless fault set every Pauli branch maps `ψ` to `c • V ψ` instead of `c • ψ`. For the fixed `V` the operators `M` with `M ψ = c • V ψ` on the code space, for one `c`, form a linear space, so the expansion in Pauli operators works as before. `traceDistance_le_of_amplitudes` has a free target state, so take `V ψ`. The
environment part (`V_ks` on `E`, amplitudes, isometries, the correlated case) does not see the gates, except that the gate layer is one more isometric step.

### 3.3 Where the labels enter

1. **Frames.** The frame of a block after a half round depends only on its own frame and errors, so the lemmas on one half round (`run_record`, `run_spread`, `exists_cause_spread`) can be used for every block. New is the recursion between rounds: CNOT adds the `X` part of `a` to `b` and the `Z` part of `b` to `a`, and `H_π` applies
   `conj` once more. So the observed chains `obs` are those of Theorem A, with new errors `N_t(j)` that are defined as what is missing, as in `newE`.
2. **Causes.** Sector 0 is corrected in the first half round. Errors that it gets in the second half round pass through the gate layer before the next correction. So one fault can cause new errors in the label *and* its partner. In the model of 2.1 the gates act first and errors come later, so such errors are counted as `N_t` of both labels. With both
   sectors and the partner, a location causes at most `4 · 7` faults of the reduced model instead of 7 for each sector. After `H_π` a chain waits for up to 3 half rounds for its next correction, so the time offset of Lemma 3 of `dklp_measurement_free_next.md` grows by about 1.
3. **Crowded walks.** Theorem A is used only up to "no crowded walk, so every label is a boundary at the end". Its probability part is *not* needed: the event is handled by linked sets.
4. **The distance of locations. This is the point that needs a new idea, a small one.** In `Unitary/Linked.lean` the position of a location is its position `v` in the primal lattice, and a cell of the second sector stored at `v` is at `−v`. Without gates this is consistent. With `H_π` it is not: a mark stored at `v` moves from the label (`b`, sector 0), at the
   primal position `v`, to the label (`b`, sector 1), at the primal position `−v`. So a walk can jump from `v` to `−v`, and the hypothesis of `exists_linked_of_walk` (distance at most `2 |j − k| + 8`) fails.
   *Repair:* use the folded distance `min(|v − v'|, |v + v'|)`. It satisfies the triangle inequality, since it is the distance on the quotient by `v ↦ −v`. The step of a walk changes it by at most 2. Balls have at most twice as many points. It is also the true distance of the folded block. For CNOT alone no change is needed.
5. **Distance of blocks.** `expands_linked` needs balls with polynomially many points.
   (a) *A fixed number of blocks, any gates:* the distance ignores the block. Then `c` is multiplied by `#B`, and the threshold is divided by `#B`.
   (b) *Blocks on `ℤ^k`, gates between neighbours:* add the distance of the blocks. Then `D = 5 + k`, and the threshold does not depend on the number of blocks. I would prove a version with a distance on `B` as a parameter, with (a) and (b) as cases.

### 3.4 Constants

With `β' = 4 · 7 · 352 = 9856`: `G = 64 · 82 · 9856 = 51 724 288 < e^18 ≈ 6.6 · 10^7`, so `a = 18`; `n₀ = ⌊⌊L/4⌋ / 12 931 072⌋ + 1`. With folded balls and 23 steps `c = 2 · 32 · 23 · 16 = 23 552` for one block.

| | `log₁₀` of the threshold, about |
|---|---|
| (a) `K` blocks, any gates | `−225 − log₁₀ K` |
| (b) blocks on a line, neighbours | `−256` |
| (b) blocks in a plane, neighbours | `−288` |

The bound improves with `L` only from `L ≈ 5 · 10^7` on. These are estimates, the constants of offset and causes in 3.3 are not worked out.

### 3.5 What is reused, and the estimate

`Hilbert.lean` is for any data and ancilla registers, and `BathAmplitudes`, `PeriodAmplitudes`, `PeriodHamiltonian`, `LinkedWalk`, `LinkedSets` and the abstract half of `Correlated.lean` are general. The other files of `Unitary/` are written for one block: `Dat L`, `Anc L`, `CLoc T L`, 22 steps in each round. From `Gadget.lean` to `Correlated.lean`
these are about 1750 lines.

*Two ways.* (i) Copy these files for blocks: at least 1500 lines, most of them a repetition. (ii) Generalize them in place: a register index `B`, a distance on `B` and a sequence of gate layers as parameters, with the present theorems as the case of one block without gates. **I recommend (ii).** It changes files that are already merged, so the coordinator has to agree, and the
present statements have to come out unchanged.

| Part | Lines, new or changed |
|---|---|
| A. Theorem A without its probability part | 500–750 |
| B1. Frames with blocks and gates, causes | 250–350 |
| B2. State vectors: blocks, CNOT and `H_π`, code space, ideal circuit, `circ_eq`, `Harmless` | 350–500 |
| B3. Folded distance, blocks, linked sets, the failure event | 200–300 |
| B4. Generalization of gadget, environment, mixture, periods, Hamiltonian, correlated state | 400–700 |
| **Total** | **1700–2600** |

This is more than the 1150–1750 of the proposal, which did not count B4 properly. My estimates have been too low more often than too high. **CNOT alone** saves the folded distance and parts of B1 and B2, about 200–300 lines.

### 3.6 Risks

1. **B4 in place.** Dependent types (`Fin` of the number of steps) and time-outs have cost time before. An alternative is an abstract structure "clocked circuit with resets" that has all that these files use, with two instances. I have not checked how much they use.
2. **Causes with gates (3.3, 2).** The bookkeeping of which errors pass the gate before the next correction. An enumeration by computer should come first, as for the memory.
3. **Folding.** The theorem is about a circuit whose gate `H_π` acts on pairs `(c, π(c))`. That this is local is a remark on the layout, not a part of the theorem.
4. No other mathematical gap is known to me, but nothing in Part 3 has been written as a proof.

### 3.7 What it would not say

- No universal gates: Clifford gates only, and only those generated by CNOT and `H_π` on all 6 logical qubits of a block at once. Such circuits can be simulated classically. So it is a theorem on fault-tolerant logical gates, not on quantum computation.
- Encoded states are given perfectly at the start, and the last `L + 1` rounds have no faults.
- Discarded ancillas are removed cleanly, for Hamiltonian noise.

### 3.8 Is it worth it?

*For:* as far as the prior-art note knows, no logical gates with a local rule have been treated under coherent or Hamiltonian noise, and none without measurement in the 4D code. *Against:* 1700–2600 lines, much of it generalization of finished files; the gates are only Clifford; the constants are absurd. **A cheaper version** is CNOT only, a fixed number of blocks, adversarial noise on random
locations: A, B1, B2, a part of B3 and of B4, about 1300–1900 lines. The Hamiltonian case then costs little more, so I would not stop there. If the effort is too large, Theorem A with `H_π` alone (stochastic, phenomenological) is a natural end, but it is close to what Ponarovsky has.

## Checks by computer

- `scripts/hadamard_orientation_check.py`: Lemmas 1 and 2 for all faces for `L = 5`; both dualities map the `X` checks to `Z` checks; the islands under a fixed and an alternating direction.
- `scripts/toom_network_check.py`: Toom's rule with random additions between labels in every round (table in the proposal). It works at `p = 0.001`.
