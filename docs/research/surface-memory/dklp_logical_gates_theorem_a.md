# Logical gates with Toom's rule: orientation of the Hadamard gate, and Theorem A for CNOT

**Status.** Done in Lean: the plan of Part 4 (`cnot_frame_threshold`, `cnot_circuit_threshold`), the plan of Part 6 (`cnot_hamiltonian_threshold`) and Propositions 1 and 2 of Part 7 (`clifford_ne_tGate`, `mixture_ne_tGate`, `monomial_ne_hadamard`). Of Theorem A of Part 2, the deterministic part is `mem_boundaries_network` (`HigherDimension/Network.lean`); its probability bound for any number of labels is not stated in Lean. The rest of this paragraph is the status of 2026-12-25 for the paper text. Parts 1 and 2 are refereed: *correct* (`referee_dklp_theorem_a.md`), and the three requested changes are made. Part 3 is a sketch and Part 4 a plan for Lean; both are not refereed. Part 5 has the union argument of Part 4 in full, for the referee. It follows `dklp_logical_gates_proposal.md` and `dklp_logical_gates_prior_art.md`. `CZ` is dropped. Names in `code` are in `FTQCLean/FT/LocalDecoder/SweepRule/`.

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

*Proof.* Let `D_r`, D'_r be the closing chains. Take `D_r + D'_r`. It is a 2-chain, supported within distance `s` from `r`. Since `part U · r` is additive in the chain, for a fixed `U`,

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

| | log₁₀ of the threshold, about |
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

## Part 4. A plan for Lean: CNOT between two measurement-free memories

**Done, 2026-12-25.** Target 1 is `cnot_frame_threshold` (`Unitary/CnotFrame.lean`, `FT/LocalDecoder/SweepRule/HigherDimension/Network.lean`), target 2 is `cnot_circuit_threshold` (`Unitary/CnotCircuit.lean`). The text below is the plan as it was written before.

**Status, 2026-12-25.** A plan, written in 30 minutes. Nothing in Lean, not refereed. It replaces the estimate of 2.7 and, for two blocks and CNOT only, those of 3.5.

### 4.1 The statement

Theorem A is about a reduced model with syndromes. For the circuit of `Unitary/` the right statement is this one.

*Circuit.* Two blocks, each with the data and ancillas of `Unitary/`, run Toom's circuit in parallel. A schedule `g : ℕ → Option Bool` is given in advance: before the round `t` there is no gate, or a transversal CNOT in one of the two directions. **The CNOT gates are done in step 0 of the round**, in which the data qubits wait while new ancillas are prepared. So there is no
additional step and no new kind of location.

*Noise.* `Φ : Finset (CLoc T L)` as now. A faulty location `l` means that the location `l` of *both* blocks is faulty, with any joint error. A fault of a CNOT gate is of this form. If the locations of the two blocks fail separately with the rate `p`, local stochastic, the pairs fail with the rate at most `2p`.

> **Target 1 (Pauli frames).** Let `L ≥ 8`, `p ≤ linkedRate ≈ 10^(−212)`, and let `Φ` be local stochastic with the rate `p` on `T` rounds; `L + 1` rounds without faults follow, in which there may be gates. Except with probability at most `linkedBound T L p`, for *all* Pauli errors on `Φ` the frame of each block relative to the ideal circuit is a stabilizer at the end.

> **Target 2 (state vectors).** Under the same conditions, for all Pauli errors on `Φ`, the discarded ancillas are in one sequence of basis states, and then the circuit maps every state `ψ` of two encoded blocks to `± V ψ`, `V` the product of the ideal transversal CNOT gates, with one sign for all `ψ`.

**The threshold and the bound are the same as for one memory.** Target 1 has the kind of statement of `frame_threshold` with the constants of `harmless_threshold`; target 2 is `harmless_threshold` with `V`. Trace distance, adversaries and Hamiltonians are not in this plan (4.6).

### 4.2 A simplification: no labels

Part 2 uses walks on `ℤ⁴ × Λ`. **For a fixed number of blocks the labels are not needed.** Take the unions

    O_t = ⋃_j {marked vertices of ∂E_t(j)} ∪ Z_t,     Z_t = ⋃_j F_t(j)     (all labels j of one sector).

Let `w ∈ O_{t+1}`, `w ∉ Z_{t+1}`. Then `w` is marked for some `∂E_{t+1}(j)`, and it is not a noise point of `j`. `exists_excuses` for the chain `G_t(j) = ∑_k A_t(j, k) E_t(k)` gives `w − e_I` marked for `∂G_t(j)`, so for some `∂E_t(k)`, so `w − e_I ∈ O_t`. **These are exactly the conditions of the old system on `ℤ⁴`**, with `O`, `Z` in place of `occSet`, `noiseSet`. The graph, the
heights, the walks and all constants stay as they are. `Crowded` is already stated for any family of sets.

The homological step also gets simpler. The invariant is `Trivial O_t s (E_t(j))` for all `j`, **with the same set `O_t` for all labels**. So `G_t(j)` satisfies it by Lemma 8 (sums), and Lemma 7 (coarsening) is not needed. Then `Trivial.step` with `A = O_t`, `A' = O_{t+1}`, `U = O_t ∪ O_{t+1}`.

*The price:* the noise points of all blocks are counted together. For `K` blocks a rate `p` for each block counts as `K p`, so the threshold is divided by `K`. For an unbounded number of blocks one needs Part 2. *A gain:* `A_t` can be any matrix over `F₂`, not only a CNOT layer.

**The causes also stay.** An error that passes through a CNOT gate appears in both blocks *at the same cell and in the same round*. So in the union it is one fault of the reduced model, and `Rel`, `Causes`, `card_effects_le` (7 effects), `near_of_causes`, `dist`, `gap` and `failSize` can be used unchanged.

### 4.3 What is reused

| Module | Use |
|---|---|
| `LinkedSets`, `LinkedWalk` | unchanged |
| `SweepRule/Explanation`, `Paths`; `FT/LocalDecoder/SweepRule/HigherDimension/Excuses`, `Filling`, `LogicalClass`, `Window` | unchanged. `exists_excuses`, `Trivial.step` and `crowded_of_walk` do not mention the process |
| `FT/LocalDecoder/SweepRule/HigherDimension/Lift`, `FT/LocalDecoder/SweepRule/HigherDimension/Threshold` | **to be generalized in place** from `errors φ N M` to two families of sets `O`, `Z` with excuses; `corners_mem` to any chain before the round. The present statements stay as special cases |
| `Unitary/Frame` | unchanged: `run_record`, `run_spread`, `run_correct` hold for any frame before the half round |
| `Unitary/Reduction` | the pattern of `newE`, `measE`, `exists_cause_*`; the statements are tied to `st` and have to be proved again for two blocks |
| `Unitary/Threshold` | `Causes`, `card_effects_le`; the pattern of `faultSet`, `restored_of_good` |
| `Unitary/Linked` | `expands_linkedFaults`, `linkedBound`; `linked_of_crowded` to be generalized to any fault set of the reduced model with causes in `Φ` |
| `Unitary/Hilbert`, `Circuit` | `hrun`, `hout_eq`, `dualize_pauli1`, for one block with the other as a spectator (target 2) |
| `PeriodEvents` and the files for Hamiltonians | **not used.** They are needed only for the extension in 4.6 |

### 4.4 New pieces and lines

| Part | Lines, new or changed |
|---|---|
| 1. `FT/LocalDecoder/SweepRule/HigherDimension/Lift`, `FT/LocalDecoder/SweepRule/HigherDimension/Threshold` for sets with excuses | 80–130 |
| 2. The network: chains `E_t(j)`, sums (Lemma 8), the invariant, "no crowded walk ⇒ every `E(j)` is a boundary" | 130–190 |
| 3. Frames of two blocks with a schedule; `newE`, `measE`, causes for both sectors | 220–320 |
| 4. Fault set of the reduced model, linked sets, target 1; the rate `2p` for separate faults | 120–180 |
| **Target 1** | **550–820** |
| 5. State vectors of two blocks: half rounds on one block with a spectator, CNOT on Pauli errors and on the code space | 200–300 |
| 6. One sign for all encoded states, target 2 | 120–180 |
| **Target 2, in addition** | **320–480** |
| **Total** | **870–1300** |

My estimates have been too low more often than too high. Suggested limits: 850 for target 1 with a report, 1400 in all.

### 4.5 Risks

1. **Main risk: part 3.** In sector 0 the errors that spread in the second half round pass through the CNOT gate before the next correction; in sector 1 the CNOT gate comes between the two half rounds that matter. In both cases the claim is that `Rel` does not change if the block is forgotten. I checked this by hand on the definitions, not by computer. **An enumeration by a script, as for the
   memory, should come first** (one fault, both sectors, both directions, gates in every round). If it fails, the constant 7 and the gap change, and with them `failSize` and `linkedRate`.
2. **Signs (part 6).** `hout_eq` gives a sign for each state. For a spectator it has to be one sign for all slices. `exists_scalar` did this for one block; for two blocks it has to be used for the map `V⁻¹ ∘ circuit`.
3. **Changes in merged files** (part 1, `linked_of_crowded`). The present theorems must come out unchanged. They are used by the whole `Unitary/` line.
4. The union argument of 4.2 is new and not refereed. It is short, and Lean will check it.

### 4.6 What it would say, and what not

- *Value.* Fault-tolerant logical CNOT gates with Toom's rule, without measurement, decoder or classical logic, at any time and in any number, with the same proved threshold as the memory. **Not new in substance as a statement on stochastic Pauli noise with measured syndromes:** Ponarovsky, arXiv:2610.38847, claims more there. New, as far as our prior-art note knows, is the circuit
  without measurement, and the formal proof.
- *Not covered:* `H_π` (one label moves to the other sector, so positions are reflected, 3.3 item 4), more than two blocks (the same proof with a factor `K`; I would keep the index type general in parts 1 and 2), arbitrary operators and Hamiltonian noise.
- *Extension to Hamiltonian noise.* `Gadget` to `Correlated` (about 1800 lines) are for the register of one block. With a general register and target state I would expect 500–900 more lines. That would be the statement that is clearly beyond the stochastic literature. It should be decided after target 2.
- CNOT gates alone are not universal, and the circuits can be simulated classically.

### 4.7 Recommendation

**Go, in steps with stops.** (0) The enumeration script for the causes, about 30 minutes; stop if the claim of 4.2 on causes fails. (1) Target 1, limit 850. (2) Target 2, limit 1400 in all. The union argument removes the most expensive part of the old plan (walks with labels, 2.7) and the change of constants, and this is why I now recommend what I did not recommend in 3.8.
Target 1 alone is a statement on Pauli frames, where the action of the gates is a definition, so I would not stop there. If fewer than about 900 lines are available, then no-go: Theorem A in the reduced model alone would be cheaper (parts 1 and 2 and about 100 lines), but it is close to what is already in the literature.

## Part 5. The union argument, in full

**Status, 2026-12-25.** For the referee, written before the Lean. Not refereed.

### 5.1 The network

`Λ` is a finite set of labels. `A_t` is any matrix over `F₂` with rows and columns in `Λ`. For 2-chains `N_t(j)` and 1-chains `M_t(j)` let

    E_0(j) = 0,   G_t(j) = ∑_k A_t(j, k) E_t(k),   E_{t+1}(j) = next(G_t(j), N_t(j), M_t(j)),

`next(G, N, M) = G + N + correction(∂(G + N) + M)`, with a rule of the class `IsEroding`. This is the model of 2.1, with any `A_t`.

    Z_0 = ∅,   Z_{t+1} = ⋃_j {w : w is a noise point of N_t(j), M_t(j)},   O_t = ⋃_j {w : w is marked for ∂E_t(j)} ∪ Z_t.

These are sets of vertices of the torus, without labels.

**Lemma 10 (excuses of the union).** Let `w ∈ O_{t+1} \ Z_{t+1}`. For every direction `i` there is `I ∌ i` with `w − e_I ∈ O_t`, and there is `I ≠ ∅` with `w − e_I ∈ O_t`. And `O_0 ⊆ Z_0`.

*Proof.* `w` is marked for `∂E_{t+1}(j)` for some `j`. As `w ∉ Z_{t+1}`, it is not a noise point of `N_t(j), M_t(j)`. `exists_excuses` holds for any chain before the round, so also for `G_t(j)`. It gives `I` with `I ∌ i` (or `I ≠ ∅`), such that `w − e_I` is marked for `∂G_t(j)`: an edge at `w − e_I` has `∂G_t(j) ≠ 0`. As `∂G_t(j) = ∑_k A_t(j, k) ∂E_t(k)`, there is a `k` with `∂E_t(k) ≠ 0` at
this edge. So `w − e_I ∈ O_t`. For `t = 0` nothing is marked, since `E_0 = 0`. ∎

The label `j` for `w` can be chosen freely, and `k` depends on `i`. This does no harm: the argument on `ℤ⁴` only needs that all excuses are in `O_t`.

**Lemma 11 (walks).** Lemma 10 is all that `FT/LocalDecoder/SweepRule/HigherDimension/Lift.lean` uses of the process. So `exists_walk_of_path` and `exists_short_walk` hold for `O`, `Z` in place of `occSet`, `noiseSet`, with the same graph on `ℕ × ℤ⁴` and the same `rate 4 = 82`: if there is no crowded walk for `Z` with `m` steps, `2m ≤ L`, then two vertices that are connected in `O_t ∪ O_{t+1}` have `2|x_i − y_i| < m`, and there is a
noise point at a time `s > t − m`.

*Proof.* The file uses: `occSet 0 ⊆ noiseSet 0` (`occ_zero`); an excuse for each point of `occSet (t+1)` outside `noiseSet (t+1)` (`exc_mem`); `i ∉ I` or `I ≠ ∅` (`progress`, `height_le_rep`). The links and their cost involve only the displacements `e_I`. ∎

**Lemma 12 (sums).** For a fixed set `A`: if `Trivial A s E` and `Trivial A s E'`, then `Trivial A s (E + E')`; and `Trivial A s 0`. So `Trivial A s (E(k))` for all `k` implies it for `∑_k a_k E(k)`.

*Proof.* Lemma 8. ∎

**Proposition 13.** Let there be no crowded walk for `Z` with `m` steps, `4m ≤ L`, `L ≥ 8`, `s = ⌊m/2⌋`. Then `Trivial O_t s (E_t(j))` for all `t`, `j`.

*Proof.* Induction on `t`. `E_0(j) = 0`. Step: by Lemma 12 with `A = O_t`, `Trivial O_t s (G_t(j))`. **Here the set is the same for all labels, so no coarsening is needed.** Now `Trivial.step` for `G_t(j)`, `X = N_t(j) + correction(…)`, `A = O_t`, `A' = O_{t+1}`, `U = O_t ∪ O_{t+1}`:
- `Spread U s` by Lemma 11.
- The ends of the edges of `∂G_t(j)` are in `O_t`: such an edge is one of some `∂E_t(k)`. Those of `∂E_{t+1}(j)` are in `O_{t+1}`.
- The faces `(v, S)` of `X`: if `v` is touched by `N_t(j), M_t(j)`, then `v` and `v + e_i`, `i ∈ S`, are noise points, in `Z_{t+1}`. If not, `N_t(j)` is 0 there, the rule flips the face, and the edges `(v, {i})`, `i ∈ S`, are marked in the record, which is `∂G_t(j)` there. So `v`, `v + e_i` are ends of edges of `∂G_t(j)`, in `O_t`. ∎

**Corollary 14.** If moreover `N_t(j) = 0`, `M_t(j) = 0` for `t ≥ T` and all `j`, then `E_{T+R}(j)` is a boundary for all `j` and `R ≥ m`.

*Proof.* As at the end of 2.4: `Z_t = ∅` for `t > T`, so `O_{T+R} = ∅` by Lemma 11, and `Trivial.isBoundary`. ∎

### 5.2 The causes across a CNOT gate

`st_j(h)` is the frame of the block `j` before the half round `h`; for even `h = 2t` let `st'_j(2t)` be the frame *after* the gate of the round `t`, and `st'_j(h) = st_j(h)` for odd `h`. `half` acts on `st'`. Let `obs_j(h)` be the `Z` part of `st'_j(h)` on faces, `rec_j(h)` the record. For the sector `s` and `h = 2t + s`:

    E^s_{t+1}(j) = obs_j(h) + correction(rec_j(h)),     N^s_{t+1}(j) = obs_j(h + 2) + ∑_k A^s_{t+1}(j, k) E^s_{t+1}(k),     N^s_0(j) = obs_j(s),
    M^s_t(j) = rec_j(h) + ∂obs_j(h).

`A^0_t` is the action of the gate on `Z` errors and `A^1_t` that on `X` errors. The index of `A` in 5.1 is the same: `G^s_t = A^s_t E^s_t` is the state after the gate of the round `t`.

**Lemma 15.** If `N^s_t(j)` or `M^s_t(j)` is not 0 at the cell `d`, there are a block `k`, a half round `h'`, a step `m` and a cell `q` with a nonzero Pauli error of the block `k` at `(h', m, q)`, and `Rel s h' m q t d`. The relation is the one for a single memory.

*Proof.* `M`: only the half round `h` of the block `j` is involved, for the frame `st'_j(h)`. `run_record` holds for any frame before the half round.
`N` for `t + 1`. Write corrected_j for the `Z` part of `half(st'_j(h))` on faces. By `run_correct` it is `E^s_{t+1}(j)`, unless there is a cause of the second kind in `Rel` (`nearW`) in the block `j`. Then comes the half round `h + 1` of the other sector. By `run_spread` it does not change these errors, unless there is a cause of the third kind (`nearU`) in the block `j`, at the dual cell of `d`.
- *Sector 0:* the gate of the round `t + 1` comes after both half rounds. So `obs_j(h + 2) = ∑_k A^0(j, k) (what the block k has at d)`. If no block `k` has a cause for `d`, this is `∑_k A^0(j, k) E^0_{t+1}(k)`, and `N = 0`.
- *Sector 1:* the gate comes between the half rounds `h = 2t + 1` and `h + 1 = 2t + 2`. So first the sum over `k`, then the half round `h + 1` of the block `j`. Again `N = 0` if no block has a cause for `d`.

The gate is transversal and acts at the same cell in both blocks, and `conj` maps cells in the same way in both. So `d` is the same for all `k`, and the times in `Rel` are those of a single memory. For `N^1_0`: `obs_j(1)` has only errors from the half round 0 (`nearU`), since the gate of the round 0 acts on the zero frame. ∎

**So for the union over the blocks nothing changes:** a pair of locations at the same place causes at most 7 faults `(t, d)` of the reduced model for each sector, and `near_of_causes` holds. `linked_of_crowded` and `linkedRate` can be used as they are.

*Rates.* If the faults of single locations are local stochastic on `Bool × CLoc` with the rate `p`, the set of places with a fault in at least one block is local stochastic with the rate `2p`: `P(S ⊆ Φ̄) ≤ ∑_{f : S → Bool} P({(f(l), l)} ⊆ Φ) ≤ 2^{#S} p^{#S}`. For `K` blocks `K p`.

**Check by computer** (`scripts/cnot_causes_check.py`, `L = 4`, 8 half rounds): Lemma 15 for 14080 single Pauli errors (both blocks, half rounds 1 to 4, all steps, 20 cells, `X` and `Z`, 4 schedules) and for 1500 random sets of 2 to 100 errors with random schedules. No exception. As a control, the claim fails if the reduced model leaves out the gates.

### 5.3 For the Hamiltonian version

The gate is a part of step 0. So a round still has 22 steps, each an ideal operation followed by one noise period, and `Periods.lean` needs only another operator for step 0 of an even half round. A location of a period is a place `l`, and its coupling acts on the qubits of `l` in both blocks.

## Part 6. A plan for Lean: Hamiltonian noise for two blocks with CNOT gates

**Status, 2026-12-25: done in Lean**, not refereed: `cnot_hamiltonian_threshold` in `CnotHamiltonian.lean`, with the general register of `Register.lean`.

The plan as written before the proof:

### 6.1 The statement

> **Target 3.** Let `L ≥ 8`, `T > 0`, `η ≤ linkedRate`, `g` any schedule of transversal CNOT gates as in `cnot_circuit_threshold`. After every step the qubits of both blocks and **one common environment** `E`, never renewed, evolve for a time 1 with
>
>     1 ⊗ H_B(t) + ∑_l H_l(t),     ‖H_l(t)‖ ≤ η,
>
> where `H_l` acts on `E` and on the qubits of the place `l` **in both blocks jointly**. After `T` rounds only `E` evolves, for `L + 1` more rounds, which may have gates. Let `Ψ` be any unit vector of the data of both blocks, `E` and a reference system `R`, with encoded data. Then the state of data and `R` at the end has trace distance at most `4 · linkedBound T L η` from that of
> `V Ψ`, `V` the ideal circuit of the CNOT gates.

- *Joint couplings are the right hypothesis.* A CNOT gate at `l` acts on both blocks, so its noise does. They contain separate couplings: if each block has terms of norm at most `η'`, the sum at a place has norm at most `2 η'`. I would state this as a corollary.
- *Any initial correlation* of the blocks, `E` and `R` is allowed, as in `hamiltonian_threshold_correlated`. So there is one theorem and not two, with 4 and not 3.
- *More general form:* for any noise with `IsLocallyBounded` amplitudes, as `threshold_of_locallyBounded`. Long-range interactions, also between the blocks, would then be a second corollary: a place has two qubits, so the condition is a bound on the sum at a place. Not in the estimate.

### 6.2 The proof

1. *Amplitudes.* The evolution of a period has locally bounded amplitudes on the places (`amplitudes_hamiltonian`, for any register). Products of steps have them too (`exists_amplitudes`).
2. *Good fault sets.* If `Φ` has no large linked set, every Pauli branch maps `ψ` to `c • V ψ` (`harmless2_of_not_linked`). So every operator in the span acts on encoded data as `V ⊗ (an operator on E)`.
3. *Reduce to a memory.* `V` is a permutation of basis states, so unitary. Put `V⁻¹` after the circuit. Then the good part is `1 ⊗ W_k`, as for one memory, and the trace distance does not change.
4. *The rest* is `nsq_bad_le`, `lower_of_product`, `traceDistance_le_of_env`. These are stated for any index types.

**No new mathematics is needed.** The gates are in step 0, so they change only the operator that brings in the new ancillas: `J` becomes `J · V_h`, `V_h` the gate before the half round `h`.

### 6.3 What generalizes

| File (lines) | General already | To be generalized | To be redone for two blocks |
|---|---|---|---|
| `BathAmplitudes`, `PeriodAmplitudes`, `PeriodHamiltonian`, `PeriodEvents`; first half of `Correlated` (150) | all | – | – |
| `Linked` | `expands_linkedFaults` for places | – | – |
| `Periods` (246) | `halfOp`, `fullOp` | `J` that depends on the half round; `exists_amplitudes` for any `J`, `g`, `O` that are isometric or complete | the product with Pauli operators is `circ2`, with a phase |
| `Hamiltonian` (392) | – | `IsNoise`, `evolution`, `label`, `coeff`, `errOp`, `amplitudes_evolution`: any register `ι` and any map `places → sets of qubits`. `exists_scalar_env`: from "each Pauli branch is a scalar" | that property, from `harmless2_of_not_linked` |
| `Correlated`, second half (200) | – | `exists_parts`, `output_eq_sum`, `lower_of_parts`, `threshold_of_locallyBounded`: any data index, any code space with a nonzero vector | – |
| `Gadget`, `Environment`, `Mixture` (794) | – | *not needed.* They serve random fault sets with an adversary. From `Mixture` only `inj_isometry`, `step_isometry`, `out_complete` for one block are used | the same three for two blocks |

### 6.4 Three ways

| | Lines added | Lines removed | Comment |
|---|---|---|---|
| (a) Copy for two blocks | 850–1100 | 0 | twice the same proofs; a third copy for `K` blocks or `H_π` |
| (b) A general register, the one-block files not touched | 700–1000 | 0 | general, but the one-block proofs are still there twice |
| **(c) A general register, and the one-block theorems as instances** | 800–1100 | 300–450 | **net 400–750.** All present statements are kept |

**(c) is the cheapest in the end and I recommend it**, in this order:

1. `Unitary/Register.lean`: a structure for a clocked circuit on the places `CLoc T L`: register `ι`, data index `D`, outcomes `A`, the operators `J_h`, `g_m`, `O_k`, the qubits of each place, the code space, and the property "for a fault set without a large linked set, all Pauli branches are scalars on the code space". From it the theorem for locally bounded noise and for Hamiltonians. **350–480 lines**, most of them moved.
2. *Test:* one block as an instance. `hamiltonian_threshold_correlated` comes out with its present statement. **50–90 lines.** The old proofs are replaced where this needs only a few lines; helper lemmas keep their statements or stay as they are. If this fails for technical reasons, go on with (b).
3. *Two blocks.* **400–530 lines:**

| Part of step 3 | Lines |
|---|---|
| Register `Bool × (Anc ⊕ Dat)`; `J`, `g`, `O` as tensor products of the operators of one block; isometry and completeness | 90–120 |
| A Pauli operator of the register is a tensor product of two, up to a phase; its support and `Compat` for each block | 60–80 |
| One half round of a block with Pauli operators is `halfLin`, **with one phase for all states** (`fullOp_pauli` has a phase for each state) | 40–60 |
| The product of all half rounds is `circ2`; `IsCode2` as a code space on the data of the register | 100–130 |
| `V`, target 3, the corollary for separate couplings, docstrings | 110–140 |

Suggested limits: 1150 added lines in all, a report after step 2 (limit 570) and after step 3.

### 6.5 Risks

1. **Main risk: elaboration.** The one-block files needed care with time-outs at types like `Fin (2 (T + L) + 1 + 1) → Anc L → F2` and at matrices on `(Anc L ⊕ Dat L → F2) × E`. An abstract structure should help inside the general file, since the types are variables there. The danger is at the instances, where Lean must see that the general statement is the old one. This is why step 2 comes before step 3.
2. *The tensor product.* Registers are functions on qubits, tensor products are on pairs. The change between the two (`submatrix` with an equivalence) has to be kept in one place.
3. *Estimates.* Too low in the past by 25–100 %; targets 1 and 2 were within the estimate.
4. I see no mathematical risk. Step 3 of 6.2 (putting `V⁻¹` at the end) is the only argument that is not already in Lean for one block.

### 6.6 What it would say, and what not

- *Value.* A logical circuit of CNOT gates, with Toom's rule in 4D, without measurement, under non-Markovian Hamiltonian noise with one environment for both blocks. The stochastic literature on this kind of circuit does not cover coherent noise. **This was named in 4.6 as the statement beyond that literature.**
- *Closest known result:* Dünnweber, Styliaris, Trivedi, arXiv:2601.20818 (from our prior-art note): universal and measurement-free in two dimensions, with a concatenated code and noise defined by a bound on fault paths. So logical gates without measurement under such noise are **not** new. New are the scheme (a topological code, no hierarchy), the bound derived from a Hamiltonian, and the formal proof.
- *Limits:* those of `hamiltonian_threshold_correlated` (discarded ancillas are removed cleanly, instantaneous steps, finite environment), those of `cnot_circuit_threshold` (perfect encoded start, two blocks, CNOT only), and a threshold of `10^(−212)`.

### 6.7 Recommendation

**Go**, with (c) and the stop after step 2. The general register is useful beyond this theorem: `K` blocks would then need only frames and state vectors for `K` blocks. If step 2 shows that the instances do not elaborate well, (b) gives the same theorem with up to 1000 lines and without changes in the present files. If less than about 900 lines are available: no-go, and the line can stop at `cnot_circuit_threshold`.

## Part 7. Toward a universal gate set

**Status, 2026-12-25.** A plan, written in 30 minutes. Not refereed. Propositions 1 and 2 are now proved in Lean, in `FTQCLean/FT/Limits/NoiseThreshold/MeasurementFreeUniversality.lean`, as lower bounds on the trace distance for some state (`clifford_ne_tGate`, `mixture_ne_tGate`, `monomial_ne_hadamard`). They also have short proofs here; the script `scripts/measurement_free_nogo_check.py` agrees with them on 3000 random cases each.

**Result in short.** The third candidate, CNOT + H + magic states as input, is **not** universal without measurement (Proposition 1). What is missing is not a gate or a state but a *decision*: a logical operation that depends on the value of a decoded logical qubit. I recommend to prove the two propositions in Lean now (150–250 lines) and to decide after that about the large step.

### 7.1 Clifford gates and magic states are not enough

Here an operation without measurement is: add ancillas in any state `σ` (entangled or not, magic or not), apply a unitary `U`, discard all but the output, `E(ρ) = tr_anc U (ρ ⊗ σ) U†`.

> **Proposition 1.** Let `U` be a Clifford unitary. For every Pauli operator `Q` of the output there are a Pauli operator `R` of the input and `λ` with `|λ| ≤ 1` such that `E*(Q) = λ R`. So for a `T` gate on one qubit `‖E* − T*‖ ≥ 1/√2`. For a random choice among such operations, independent of the state, still `‖E* − T*‖ ≥ 1 − 1/√2`.

*Proof.* `U† (Q ⊗ 1) U = ± R ⊗ S` is a Pauli operator, and `E*(Q) = ± tr(S σ) R`. For `T` the image of `X` is `(X ± Y)/√2`. The norm of `aX + bY + cZ` with real coefficients is `√(a² + b² + c²)`, and a multiple of one Pauli operator misses at least one of the two coefficients `1/√2`. A mixture gives coefficients with `|a| + |b| + |c| ≤ 1`, and `(X ± Y)/√2` has the sum `√2`, so the distance is at least `(√2 − 1)/√2`. ∎

- The norm is that of the maps on operators, for the Heisenberg picture. It is at most the diamond norm of `E − T` (without the factor `1/2`).
- So 15-to-1 distillation and injection do not help by themselves: in the usual protocols the correction `S` depends on a measured logical value. Without measurement this is a controlled `S`, which is not a Clifford gate.
- *Prior art.* The mechanism is known: R. Jozsa and M. Van den Nest, arXiv:1305.6190, on Clifford circuits without adaptive measurements. I have read only the abstract and search results, and I did not find Proposition 1 stated as a no-go for gates. I would call it folklore, not a new result.

### 7.2 Going to six dimensions does not help by itself

Three toric codes with qubits on 2-cells in 6D should have a `CCZ` of constant depth, `(−1)^(∫ a ∪ b ∪ c)`. The Hadamard gate then maps the code to another one, with qubits on 4-cells. In the coordinates in which this is a relabelling, all gates in sight (CNOT, `CZ`, `CCZ`) are a permutation of basis states with phases.

> **Proposition 2.** Let `U` be a permutation of the basis states times a diagonal unitary. Then `E*(Z)` is diagonal, for every `σ`. So for a Hadamard gate `‖E* − H*‖ ≥ 1`.

*Proof.* `U† (Z ⊗ 1) U` is diagonal, so its partial expectation in `σ` is diagonal. `H* Z = X` has no diagonal part, and the entry of `D − X` at `(0, 1)` is `−1`. ∎

That the 6D code has exactly these gates is an expectation and is not worked out. Bombin, Chhajlany, Horodecki and Martin-Delgado, arXiv:0907.5228, claim a universal set of local operations with 6D colour codes in 7 dimensions; I have not checked which measurements they use.

### 7.3 The three candidates

| | Lines | Universal afterwards? |
|---|---|---|
| (a) `H_π` by duality, for two blocks. `ClockedCircuit` is there now, so only frames, causes, state vectors and the folded distance (3.3, 4) remain | 400–650 | No, still Clifford. **It is also not needed for universality:** with (b) a Hadamard gate can be teleported through an input state |
| (b) `S` and `T` by injection, distillation and a *decision without measurement* | 4000–7000 | Yes |
| (c) CNOT + `H` + magic states as input | 150–250 for the no-go | **No, false** by Proposition 1 |

### 7.4 What (b) needs

1. **A decision (the real gap).** The logical value of a block has to control physical gates on another block. The value is a parity over a membrane of about `L²` qubits. Computed by a bare circuit it is wrong with a probability that tends to `1/2`, since one fault is enough to flip it. A way that should work: copy every data qubit in the `Z` basis into a repetition code that is kept by Toom's rule; run a classical decoder and the parity as a circuit on these protected bits, with transversal gates; then use the protected result, one copy for each qubit, as the control of the logical correction. This is the classical computer of the usual scheme, made a part of the noisy circuit. The idea is standard. Estimate 2000–3500 lines: the classical memory with gates 600–1000 (Toom's rule in the plane is simpler than here), a decoder as a circuit with its proof 800–1500, the coupling to the blocks under Hamiltonian noise 600–1000.
   **Correction.** The estimate for item 1 overlooked what is already in the library: `FT/MeasurementFree/ClassicalRepetition.lean` and `ClassicalThreshold.lean` have classical computation on the repetition code without measurement, with a threshold for local stochastic noise, and `QuantumTowerThreshold.lean` has a measurement-free threshold for a concatenated code. So the classical memory with gates exists for stochastic noise, with majority votes instead of Toom's rule. Not there, as far as I have read (only the introductions of these files): Hamiltonian noise for it, a decoder for the 4D code, and the coupling to its blocks. A new estimate is in 8.6. (Hamiltonian noise is there too, for a related tower: `FT/Tower/Coherent/Truncated.lean`.)
2. **Injection.** A physical state is grown to a block. A fault in a region of fixed size near the start is not corrected, so the logical state has an error of amplitude `C η`. 600–1000 lines.
3. **Distillation with such errors.** The errors of different inputs are not independent, since the environment is common. `QRM15.protocol132Kraus_mulVec_of_local` covers it for one round: any two bad inputs, even entangled, do no harm. So one needs a bound on fault paths with three bad injections, which the expansion in fault sets gives in the form `(C η)³`. The recursion over many rounds is new work. 800–1500 lines.
4. **Assembly**, with the universality theorem of `Universality.lean`. 600–1000 lines.

*Risks.* Item 1 has the largest. A local layout of the decoder adds more. Item 3 brings a hierarchy back, of distillation rounds, though not in the storage. The estimates are guesses, and earlier ones of this kind were too low.

### 7.5 What would be new relative to arXiv:2601.20818

- **Propositions 1 and 2:** nothing about their scheme, which is universal and so must contain a decision of this kind. They say why the present scheme is not universal and what any extension has to contain. New is the formal proof, as far as the search shows.
- **(a):** a transversal Hadamard gate without measurement in the topological code under Hamiltonian noise. Clifford only.
- **(b):** *not* that universal computation without measurement is possible. They have it, in two dimensions, and there are other schemes without measurement: Butt et al., arXiv:2410.13568 (code switching); Veroni, Paler and Giudice, arXiv:2412.15187 (Bacon–Shor codes); Heußen, arXiv:2504.17509 (distillation); for these I read only search results. New would be what is new now: topological storage, a bound from a Hamiltonian, and the formal proof. So (b) is 4000–7000 lines for a universal version of a statement whose novelty is already there.

### 7.6 Recommendation

1. **Go: Propositions 1 and 2 in Lean, 150–250 lines, limit 300.** General statements, for any number of qubits and any ancilla state, with the two lower bounds. Low risk. They correct a natural expectation, and they are of use outside this line.
2. **Then (a) only if a complete set of transversal gates is wanted for its own sake**, limit 700.
3. **No go for (b) now.** If it is wanted, item 1 of 7.4 should first be written as a proof on paper and refereed. It is a result of its own: a decoded logical value as a control, without measurement, under Hamiltonian noise.

## Part 8. A decoded logical value as a control, without measurement

**Status, 2026-12-25: UNREFEREED SKETCH, not a proof.** Nothing in Lean, no check of the whole by computer. It treats item 1 of 7.4. Steps that are not proved here are marked **[open]**.

**Read 8.6 first:** it replaces the planes of 8.2 by a tower that is already in the library, and the estimate of 8.5.

**Result in short.** No new decoder is needed. The proved theorems already say that `L + 1` rounds without faults restore an encoded state. So the decoder can be these rounds, run as a classical circuit on protected bits. What remains is to protect the bits, to get a physical bit into the protected form, and a theorem on fault paths in which the ideal action depends on the discarded values.

### 8.1 The gadget

`M` is the block that is to be read in the `Z` basis, `D` the block that is to be controlled. Both run Toom's rule all the time until they are discarded.

1. **Copy.** Every data qubit `v` of `M` is copied once by a CNOT to a new bit. `M` is then discarded. The bit is grown to a *plane*, a repetition code on a `K × K` torus kept by Toom's majority rule (8.2). Let `y(v)` be the value of the plane at `v`.
2. **Decode.** On the planes, run `L + 1` rounds of Toom's rule *of the 4D code* for the sector of the `X` errors: the parity on every edge, then a flip of a face if both of its edges are marked. These are XOR and AND of bits, done transversally on planes. Then add the bits on a fixed membrane that represents the logical `Z` operator. The result is the plane `m`.
3. **Distribute.** Copy the plane `m` transversally from site to site, so that every `v` has its own plane with the value `m`.
4. **Control.** At every `v`, one bit of the plane at `v` controls a gate on the qubit `v` of `D`. Then all planes are discarded.

*Why 2 gives the right value.* The string of `M` in the `Z` basis is a codeword plus the `X` errors, and `y` is this string plus the errors of the copies. The rounds of step 2 are exactly the rounds without faults at the end of `cnot_circuit_threshold`. After them the `X` errors are a stabilizer, and the parity on the membrane is the logical value. This holds unless there is a large linked set among the faults of `M` and the wrong copies. So **a wrong copy `y(v)` counts as one more fault at the place `v`.**

*What can be controlled.* Any transversal gate that maps the code to itself, or two codes:
- a logical Pauli operator, by CNOT or `CZ` from the planes on a membrane;
- a **swap of two blocks**, by a controlled swap on every pair of qubits.

A wrong bit at `v` is an error of `D` at the place `v` only. A bare parity instead of step 2 has a constant probability to be wrong for large `L`, and then the error is a logical one.

### 8.2 The planes

A plane is wrong at the copies that differ from its value.
- **Rule.** The majority of a copy and two neighbours, into fresh bits. The set of wrong copies is eroded as in the planar case of Toom's rule.
- **Gates.** A transversal gate on planes: the wrong copies of an output are in the *union* of the wrong copies of the inputs, for every Boolean gate. This is the situation of Part 5, where CNOT gates were treated by a union over the blocks. I expect the same argument **[open: written only for linear gates on chains]**.
- **Growth.** Copy every cell to `2 × 2` cells, then run `c 2^s` rounds on the torus of side `2^s`, for `s = 1, 2, …` up to `K = 2^S`. The stage `s` leaves a wrong plane only if there is a linked set of about `2^s` faults in it, up to a power. So the amplitude of a wrong `y(v)` should be at most `∑_s poly(2^s) (η/η_c)^(c' 2^s)`, which is at most `C η` for small `η`, *for every `K`*. **[open: the errors that are left at the end of a stage are doubled in size by the next copying, so the stages are not independent]**

*Check by computer* (`scripts/toom_growth_check.py`, stochastic noise of rate `p`, `K ≤ 16`, 20000 runs): the probability of a wrong value is between `0.6 p` and `2.2 p` and does not grow with `K`. This is weak evidence: at these sizes the growth without the rounds of Toom's rule is as good. It says nothing about coherent noise.

*What the library has.* `ClassicalFT.prob_fail_le` treats the repetition code with a majority over all `n` copies. Its bound is `R · A.choose ⌈n/2⌉ · q^⌈n/2⌉` with `A` the number of locations of a window, and a window contains the error correction of all bits, about `4 #B n (n + 1)` locations. So `q` has to be small compared with `1 / (#B n)`, and with about `L⁴` bits this is not a constant threshold. `MFTower` has a tower of 3-bit codes with a constant threshold, for stochastic noise. Using it instead of planes would avoid 8.2, but bring back a hierarchy and gates of long range.

*Geometry.* Planes at the sites of the 4D lattice give a layout in 6 dimensions, with gates between neighbours: the rule of the code is local in `v`, the parity is added site by site, and the result is copied from site to site. Then balls have polynomially many points, as `expands_linked` needs. The time is a polynomial in `L`, during which `D` waits.

### 8.3 The theorem on fault paths

In `ClockedCircuit` the ideal action is one isometry `V`. Now the action on `D` depends on `m`. Let `k` be the values of all discarded qubits. Two facts make this work.

1. **`m` is a function of `k`.** For a fault path that is not bad, most copies of the last plane have the value `m` when they are discarded. So `m(k)`, the majority of these values, is the same for all such fault paths with the same `k`. This is needed: for a fixed `k` the amplitudes of different fault paths are added.
2. **One factor for each `k`.** All gates on `M` after the copy and on the planes permute basis states. So for given `k` and Pauli errors the whole history of the bits is fixed, and `Z` errors on them give only a sign, the same for all states of `D`.

So the condition `restores` becomes: for `Φ` not bad, every Pauli path gives `c • V_k ψ` with `V_k = C^(m(k)) Π_(m(k))`. Here `Π_m` is the projection of the logical qubit of `M` to the value `m`, and `C` the controlled operation. The target is not one vector for each state of the environment but a sum over `k` of orthogonal parts.

> **Theorem C (target).** Under the noise of `cnot_hamiltonian_threshold`, now on all places of blocks and planes, with `K` about `L` and `η` below a constant, the gadget acts on encoded states, entangled with a reference and the environment, as the ideal channel `ρ ↦ ∑_m C^m Π_m ρ Π_m C^(-m)`, `M` discarded, up to a trace distance `poly(L) · (η/η₁)^(c L^a)` for some `a > 0`.

*Bad fault paths.* (i) a plane has a large linked set of faults during 2, 3 or 4; (ii) the faults of `M` together with the places `v` with a wrong `y(v)` have a large linked set; (iii) the same for `D` with the places where the bit that controls is wrong. For (ii) and (iii) one needs that "`y(v)` is wrong for all `v ∈ S`" has an expansion of size `(C η)^#S`. The regions for different `v` are disjoint, so `Expands.mul` gives the product **[open: the composition with `expands_linked`, whose sets then consist of derived events and not of locations]**.

### 8.4 From the gadget to universality

With CNOT, the gadget in both bases, and encoded input states `|0⟩`, `|+⟩`, `|Y⟩ = (|0⟩ + i|1⟩)/√2`, `|T⟩` and `(1 ⊗ H)|Φ⁺⟩`:
- `S^b` for a decoded bit `b`: a controlled swap, controlled by `b`, puts `|Y⟩` or `|+⟩` in the place of the ancilla. Then a CNOT to the ancilla, which is read and gives a Pauli correction. For `|+⟩` this is the identity. **So controlled Pauli operators and swaps are enough; no controlled `S` is needed.**
- `T`: the same with `|T⟩`, and the correction `S^b`.
- `H`: teleportation through `(1 ⊗ H)|Φ⁺⟩`, with Pauli corrections. `H_π` is not needed.

A block has 6 logical qubits and the transversal CNOT acts on all of them. Reading and Pauli corrections can address one of them; for the gates one has to choose the input states of the other five. **[open: not worked out]** The preparation of the input states is 7.4, items 2 and 3, and is not treated here.

This agrees with Proposition 1: AND gates and controlled swaps are not Clifford gates.

### 8.5 What is open, and a new estimate

| | Lines | Risk |
|---|---|---|
| Planes: Toom's majority rule with transversal Boolean gates, union argument | 400–700 | Low |
| Growth of a bit to a plane | 400–900 | **High**, the first thing to write out |
| Rounds of the 4D rule as a circuit on planes, parity, distribution | 400–700 | Low |
| Derived faults in linked sets, bad event | 400–800 | Medium |
| `ClockedCircuit` with an ideal action that depends on `k`, trace distance | 300–500 | Medium |
| The gadget in Hilbert space, `restores` | 400–700 | Medium |
| **Total** | **2300–4300** | |

This table is for the planes and is **superseded by 8.6**. An earlier version of this paragraph said that a classical memory with a constant threshold under Hamiltonian noise is not in the library. **That was wrong**, see 8.6.

*Not new:* classical processing inside the noisy circuit (Gottesman's book, Section 15.3.1; `FT/MeasurementFree/`). *Perhaps new, not searched:* that the decoder is the code's own rule on protected bits, and the statement for Hamiltonian noise.

### 8.6 Revision: the 3-bit tower instead of the planes

**Unrefereed, like the rest of Part 8.** Written after reading the statements, not the proofs, of `ClassicalThreshold.lean`, `CoherentTower.lean`, `QuantumTowerThreshold.lean` (`FT/MeasurementFree/`) and of `Coherent.lean`, `FT/Tower/Coherent/Truncated.lean` (`FT/Tower/`).

| File | What it states | Use here |
|---|---|---|
| `ClassicalThreshold` | `prob_fail_le`: one level, majority of `n` copies, local stochastic noise | No constant threshold for `L⁴` bits (8.2) |
| `CoherentTower` | `MFTower.tower_statDist_le`: concatenated 3-bit code, coherent majority votes, no measurement before the final readout, all gates on up to three bits; adversarial local stochastic noise, threshold `1/16653` | **The circuit that is needed** |
| `QuantumTowerThreshold` | `towerM_statDist_le`: concatenated Bacon–Shor code without measurement, threshold `1/330078`, stochastic Pauli noise, at most `429^l` times the locations | **Not usable:** it requires `DetIn`, that the inputs of classical gates do not depend on the random outcomes. A correction that depends on the logical value of `M` violates this |
| `FT/Tower/Coherent/Truncated.lean` | `DagExRec.Wiring.isLocallyBounded_bad`: one level reduction for *any* wiring, any `t ≥ 1` and any locally bounded weights in a normed space; `exists_level_wrongProb_three`: the 3-bit code tolerates every coherent amplitude below `1/11232`, with any bath | **The noise that is needed**, for the tower `BitTower`, whose error correction uses measurements into a register |

`MFTower` has a `DagExRec.Wiring` with extended rectangles of at most 183 locations, and its bad sets are those of Procedure 14.1 with `t = 1`. So `isLocallyBounded_bad` should apply level by level and give `MFTower` under coherent noise (now proved, see the recommendation below).

*What this changes in 8.2 and 8.3.*
- **The growth step loses its main difficulty.** Encode level by level: a block of level `j` is copied to three blocks with gates that are protected at level `j`. The errors left after a stage are those that the next error correction is made for. So a wrong `y(v)` should have an amplitude of at most `∑_j C (η/η_c)^(2^j) ≤ C' η`. The same for the single bits that are taken out in step 4 of the gadget. **[open: circuits whose parts are protected at different levels are not in the library]**
- **Derived faults.** `isLocallyBounded_bad` returns *locally bounded weights* on the bad locations, and `expands_linked` can be applied to any locally bounded weights. So one replaces the fault path by the set of the places that are faulty in `M` or have a wrong `y(v)`, shows that this new weight is locally bounded with a rate `C η`, and uses `expands_linkedFaults` as it is. This would settle the open point at the end of 8.3 in the same way.
- **Geometry.** The bad events of the tower are not linked sets, so no layout of the classical part is needed in the proof. In exchange its gates have a long range and it is a hierarchy. **So "no hierarchy" would be true only for the quantum memory**, and the comparison with arXiv:2601.20818 gets weaker by that.

| | Lines | Risk |
|---|---|---|
| `MFTower` with coherent noise, from `isLocallyBounded_bad` | 150–300 | Low |
| Encoding a bit level by level, and taking single bits out | 400–700 | Medium, **now the first thing to write out** |
| Rounds of the 4D rule, parity and distribution as a circuit of `MFTower` | 300–500 | Low |
| Derived places are locally bounded, bad event | 200–400 | Medium |
| `ClockedCircuit` with an ideal action that depends on `k`, trace distance | 300–500 | Medium |
| The gadget in Hilbert space, `restores` | 400–700 | Medium |
| **Total** | **1750–3100** | |

This replaces 8.5 and item 1 of 7.4. Injection, distillation and assembly (7.4, items 2 to 4) come on top, 2000–3500 lines by the numbers there. I have not checked whether the library's results on distillation under coherent noise (`FT/Tower/Coherent/EntangledDistill.lean`) make them smaller.

**Recommendation.** No Lean for the gadget yet. The first line of the table **is now proved**: `MFTower.wrongProb_tower_le` in `FT/MeasurementFree/CoherentNoise.lean`, 299 lines, threshold `1/532896`. Then the level-by-level encoding on paper, with a referee.

### 8.7 Literature: who controls quantum gates by noisy classical processing

**Status, 2026-12-25.** About ten searches. I read parts of the text of arXiv:2601.20818v3 and arXiv:2609.11457v2 (quotes from the PDF); for the others only abstracts or search results. Not refereed.

| Work | Classical part | Does a decoded *logical* value control other gates? |
|---|---|---|
| Gottesman's book, Section 15.3.1; Aharonov and Ben-Or | Classical processing by noisy gates, protected by a repetition code; computation without measurement with a constant threshold | The principle is there. The book's section is the source of `FT/MeasurementFree/`. For Aharonov–Ben-Or I saw only that they need no measurements or classical operations; I did not check their gadgets |
| Dünnweber, Styliaris, Trivedi, arXiv:2601.20818 | Registers with space-time coordinates, noisy, corrected by **Toom's rule**, inside a self-simulating hierarchy after Gács. They choose which gate a site applies | Not in the parts that I read. Universality comes from the measurement-free gadgets of Aharonov–Ben-Or for a concatenated polynomial code (their Lemma 4), with "ancillas that act as control qudits" within gadgets |
| Selub, Bhardwaj, Lake, arXiv:2609.11457 | Local decoders of surface codes, plus a local classical computer that gets the decoded logical outcomes and tracks the Pauli frame. "We assume that all classical operations are noiseless"; with measurements | Yes, by the noiseless computer. **They name the noisy case as open**, see below |
| Balasubramanian, Davydova, Lake, arXiv:2412.19803 | A noisy local hierarchical automaton for the 2D toric code, after Tsirelson and Gács | Memory only, as far as I saw |
| Butt et al., arXiv:2410.13568; Veroni, Paler, Giudice, arXiv:2412.15187; Heußen, arXiv:2504.17509; Paz-Silva, Brennen, Twamley, arXiv:1002.1536 | Measurement-free gates by code switching, code deformation, distillation, or for Bacon–Shor codes with bad measurements | Not checked in the text |
| Ponarovsky, arXiv:2610.38847 (from our prior-art note) | 4D toric code, sweep rule, noiseless classical logic, with measurements | By the noiseless logic |

**The quote.** On replacing the noiseless computer, arXiv:2609.11457v2, p. 17: "A central unresolved issue in this approach, however, is how to implement the acceptance, rejection, and routing decisions required by distillation when the classical control responsible for these decisions is itself noisy."

*This is close to the gadget of 8.1.* Accepting, rejecting and routing are swaps of blocks controlled by decoded logical values, and 8.1 has controlled swaps. But their setting is two-dimensional, with local gates and local classical control. The gadget of 8.6 uses gates of long range and says nothing about locality. So it would answer the question only **without the locality that makes it hard**. The planes of 8.2 would be local, in 6 dimensions, with an unproved growth step.

**What is not new.**
- Protecting noisy classical control by Toom's rule, next to quantum data: arXiv:2601.20818.
- Classical processing inside a measurement-free circuit, and a universal computation without measurement.
- The threshold of `FT/MeasurementFree/CoherentNoise.lean` (`1/532896`, coherent noise, any bath) is a known kind of statement: the book's Section 15.3.1 together with its Theorem 15.5. New is the formal proof with a constant, as far as I know.

**What may be new**, not found in these searches, which is not a proof that it does not exist:
1. The gadget for a *topological* code whose size grows, with the code's own local rule run on protected bits as the decoder, so that the proof of the memory is also the proof of the decoder.
2. Theorem C: this under a Hamiltonian coupling to one bath, for states entangled with the bath.

**A correction to our novelty statements.** We say that in arXiv:2601.20818 the bound on fault paths is the *definition* of the noise and that here it is *derived from a Hamiltonian*. The first is right (their Definition 3, `‖E(F)‖_⋄ ≤ η^|F|`). But they add that it "is automatically satisfied when the system-bath interaction is weak and local", with a reference. So the derivation is a known fact, going back to Aliferis, Gottesman and Preskill, quant-ph/0504218. What we add is that it is carried out, for couplings that all act at the same time, and proved formally. The docstring of `cnot_hamiltonian_threshold` now says this. So the clear differences to their work are the topological code without a hierarchy and the formal proof.

## Checks by computer

- `scripts/hadamard_orientation_check.py`: Lemmas 1 and 2 for all faces for `L = 5`; both dualities map the `X` checks to `Z` checks; the islands under a fixed and an alternating direction.
- `scripts/cnot_causes_check.py`: the causes of the faults of the reduced model with CNOT gates (5.2).
- `scripts/toom_network_check.py`: Toom's rule with random additions between labels in every round (table in the proposal). It works at `p = 0.001`.
- `scripts/measurement_free_nogo_check.py`: Propositions 1 and 2 on random circuits and random ancilla states (3000 each, 2 ancilla qubits, no mixtures).
- `scripts/toom_growth_check.py`: growth of a bit to a plane with Toom's rule, stochastic noise (8.2).
