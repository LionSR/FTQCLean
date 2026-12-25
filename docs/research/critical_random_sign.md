# The critical case `2α = D` of the random-sign dichotomy (D = 2)

Status: paper only, nothing in Lean. **Refereed:** the proof is correct, see
`referee_critical_random_sign.md`; the four corrections of wording and constants asked for there are
made below. This note continues `zero_mean_field.md` §4 and proves the
statement left open in §4.3, for the toric code (`D = 2`) and the capped couplings of §1 with every
`λ > 0`.

## 1. What is needed

Take the model of `zero_mean_field.md` §1 on the `L × L` torus. The qubits are the `n = 2L²` edges
of the lattice, at the midpoints of the edges. Use the capped couplings of the Lean,
`g_p = min(λ, 1/2) (1 + δ_p)^{−α}` with `α = 1`; here `δ_p` is `siteDist` of the Lean, the distance on
the torus of the two anchor sites in the maximum norm. It is `0` for the two edges at one site. Below,
`d_p` is the Euclidean torus distance of the two midpoints.
By §4.1, `G_B` is the random graph on the qubits with independent edges, edge `p` open with
probability `2π_p = 2 sin² g_p ≤ 1`. The Proposition of §4.1 gives, for every recovery,

`max_± TD(R(ρ_±), ψ_±ψ_±†) ≥ 1/2 − P_B(z ∉ W_B + S_Z)`.

Here `Z^z` is a `Z`-logical along a loop of both windings, `W_B` is the set of vectors of even
weight on every cluster of `G_B`, and `S_Z` is the span of the plaquettes.

**Edge probabilities.** `sin x ≥ 2x/π` on `[0, π/2]` gives `2π_p ≥ 8 g_p²/π²`. A midpoint differs
from its anchor by `1/2` in one coordinate, so `δ_p ≤ d_p + 1/2`. Distinct qubits have
`d_p ≥ 1/√2`, so `1 + δ_p ≤ 3/2 + d_p ≤ (1 + 3/√2) d_p`. Hence

`P(p ∈ G_B) ≥ β d_p^{−2}`, with `β = 8 min(λ, 1/2)² / (π² (1 + 3/√2)²) > 0`.  (1)

The Lean has a coupling for both orders of a pair, with independent signs. This only adds edges.

Only (1) is used below; every event used is increasing in `G_B`. So the result holds for any
couplings with `sin² g_p ≤ 1/2` that are at least this strong, in particular for `α < 1` as well.

**What "every `λ`" means.** These capped couplings are members of the class `|g| ≤ λ (1 + δ)^{−α}`, for
every `λ > 0`. For the literal couplings `λ (1 + δ)^{−1}` with large `λ`, near pairs can have
`sin² g_p > 1/2`, and the splitting of §4.1 fails for them. These pairs have only finitely many
distances, so one can condition on them: they give the same shift for both code states. The proof then
uses the pairs at distance `≥ d₀(λ)` only. This variant is not written out here.

## 2. Theorem (paper)

**Theorem.** Let `G` be a random graph on the qubits of the `L × L` torus with independent edges
satisfying (1) for some `β > 0`. Let `z` be a lattice cycle of homology class `(1,1)`. Then
`P(z ∉ W_G + S_Z) → 0` as `L → ∞`.

**Corollary (no memory at `2α = D`).** In the random-sign model with fresh signs, `α = 1` and the capped
couplings of §1, for every `λ > 0` and every recovery, one of the two code states `ψ_±` ends at trace
distance at least `1/2 − o(1)` after one averaged data period, as `L → ∞`.

**The dichotomy, for small `λ`.** For `α ≤ 1` there is no memory, for every `λ > 0`
(`zero_mean_field.md` §2 for `α < 1`, and the Corollary). For `α > 1` there is a memory **if `λ` is
small enough**: `random_sign_power_law_memory` needs `512 λ² Z(2α) ≤ e^{−2A}` with `A ≥ 828`. So for
small `λ` the threshold in `α` is exactly `1 = D/2`, and the critical point belongs to the failing
side. Nothing is claimed for `α > 1` and large `λ`.

## 3. Proof

### 3.1 A sufficient event

**Lemma A.** Suppose one cluster `C` of `G` contains (as sets of qubits) a lattice cycle `γ₁` of
class `(1,0)` and a lattice cycle `γ₂` of class `(0,1)`. Then `z ∈ W_G + S_Z`.

*Proof.* Suppose not. Over `𝔽₂` there is then a `u` with `u ⊥ W_G`, `u ⊥ S_Z` and `u·z = 1`.

* `u ⊥ W_G`: `W_G` is spanned by the `e_i + e_j` with `(i,j) ∈ G`, so `u` is constant on every
  cluster, in particular on `C`.
* `u ⊥ S_Z`: `u` has even intersection with every plaquette, so it is a cocycle. Then `u·c`
  depends only on the coset `c + S_Z`.

`γ₁ + γ₂` has class `(1,1)`, as `z` does. Two cycles of the same class differ by a boundary, a
sum of plaquettes. So `z ∈ γ₁ + γ₂ + S_Z`, and `u·z = u·γ₁ + u·γ₂`.

* If `u = 0` on `C`, this is `0`.
* If `u = 1` on `C`, it is `|γ₁| + |γ₂| ≡ |z| (mod 2)`, because plaquettes have even size. A
  cycle of class `(1,1)` has even length: its length is its pairing with the all-ones cocycle,
  which is `L + L` on that class. So this is `0` as well.

Either way `u·z = 0`, a contradiction. ∎

So it suffices to show that, with probability → 1, one cluster contains cycles of both classes.

### 3.2 Sprinkling

Write each edge as the union of two independent edges, each open with probability
`q_p = 1 − (1 − P(p))^{1/2} ≥ P(p)/2 ≥ (β/2) d_p^{−2}`. Call the two independent graphs `G^a`
and `G^b`; then `G ⊇ G^a ∪ G^b`. Set `β' = β/2`.

### 3.3 A linear cluster in a block (the only cited input)

**Lemma B.** For every `β' > 0` there is a `ρ = ρ(β') > 0` such that the following holds. Let
`G^a_Q` be the graph on the qubits of a square `Q` of side `ℓ`, with independent edges of
probability at least `β' d^{−2}`. Then
`P(G^a_Q has a cluster with at least ρ |Q| qubits) → 1` as `ℓ → ∞`.

*Proof.* This uses inhomogeneous random graphs: Bollobás, Janson and Riordan, "The phase
transition in inhomogeneous random graphs", Random Structures Algorithms 31 (2007),
arXiv:math/0504589, Theorem 3.1.

* **Vertex space.** Scale `Q` to `S = [0,1]²`. The types of the `N = 2ℓ²` qubits are their scaled
  positions, whose empirical measure converges to Lebesgue measure `μ` on `S`.
* **Kernel.** For `M > 0` let `κ_M(x, y) = min(M, β'|x − y|^{−2}/2)`. It is bounded, continuous
  and positive, so it is graphical and irreducible.
* **Comparison.** The BJR graph has edge probabilities `min(κ_M(x_i, x_j)/N, 1)`. Since
  `N = 2ℓ²`, these are at most `β' d_{ij}^{−2}`, where `d_{ij} = ℓ |x_i − x_j|`. So `G^a_Q`
  stochastically dominates `G^V(N, κ_M)`, and the event is increasing.
* **Supercriticality.** `‖T_{κ_M}‖ ≥ ⟨1, T_{κ_M} 1⟩_{L²(μ)} = ∫∫ κ_M`. This tends to `∞` as
  `M → ∞`, by monotone convergence, because `∫∫_{S×S} |x − y|^{−2} = ∞` (logarithmic divergence in
  dimension 2). Fix `M` with `‖T_{κ_M}‖ > 1`.
* **Conclusion.** By BJR Theorem 3.1, the largest component of `G^V(N, κ_M)` has size
  `ρ(κ_M) N (1 + o_p(1))`, with `ρ(κ_M) > 0`. Take `ρ = ρ(κ_M)/2`. ∎

(The referee read the hypotheses in the original. A bounded, a.e. continuous kernel on a vertex space
is graphical, Definition 2.7, by Lemma 8.1; a positive one is irreducible; the types may be
deterministic; `ρ(κ) > 0` iff `‖T_κ‖ > 1`.)

### 3.4 One cluster dense at the top scale

Fix `ε = 1/4` and an integer `K` (chosen in §3.5, depending on `β` only). Cut the torus into `K²`
blocks `Q` of side `ℓ = L/K`. If `K ∤ L`, the
blocks are rectangles with sides `⌊L/K⌋` or `⌈L/K⌉`. Lemma B is for squares, so apply it to a square of
side `⌊L/K⌋` inside each block, and write `ρ` for half of the `ρ` of Lemma B; the rest is unchanged.

* **Inside the blocks.** Use the edges of `G^a` inside each block. The blocks have disjoint edge
  sets, and `K` is fixed. So by Lemma B, with probability → 1 every block has a cluster `C_Q` of
  `G^a` inside `Q` with `|C_Q| ≥ ρ|Q|`.
* **Between the blocks.** Use the edges of `G^a` between different blocks. They are independent of
  the edges inside. Torus distances are at most `L/√2`, so given the `C_Q`,
  `P(no edge between C_Q and C_{Q'}) ≤ exp(−β' ρ² |Q||Q'| · 2/L²) = exp(−8β'ρ²ℓ²/K²) → 0`,
  using `|Q| = 2ℓ²`.
* **Merging.** There are `K⁴` pairs, so with probability → 1 all the `C_Q` lie in one cluster
  `S₀` of `G^a`, with `|S₀ ∩ Q| ≥ ρ|Q|` for every block `Q`.

### 3.5 Every qubit attaches with probability at least `1 − ε`

Condition on `G^a`, and so on `S₀`. Use only `G^b`, which is independent of `G^a`.

**Edges from one qubit.** Take a qubit `v ∉ S₀` and an annulus
`A_r = {y : r ≤ d(v, y) < 2r}` with `8ℓ ≤ r ≤ L/4`. Since `2r ≤ L/2`, the annulus does not wrap.
It contains every block whose points all lie at distance in `[r + √2ℓ, 2r − √2ℓ]` from `v`. These
blocks cover area at least `π((2r − √2ℓ)² − (r + √2ℓ)²) − O(ℓ r) ≥ r²` for `r ≥ 8ℓ` and `ℓ`
large. So `|S₀ ∩ A_r| ≥ 2ρ r²` (two qubits per unit area), and

`Σ_{s ∈ S₀ ∩ A_r} q_{vs} ≥ 2ρ r² · β'/(4r²) = β'ρ/2`.

Summing over the dyadic radii `r = 2^k` in `[8ℓ, L/4]`, which number at least
`log₂(K/32) − 1`, gives

`P(v has no G^b-edge to S₀ | G^a) ≤ exp(−(β'ρ/2)(log₂(K/32) − 1)) ≤ ε`

once `K ≥ K(β)`. Fix such a `K`.

**Independence.** For distinct `v, v' ∉ S₀`, the edge sets `{v} × S₀` and `{v'} × S₀` are
disjoint. So, given `G^a`, the qubits that fail to attach form a set of independent events, each
of probability `≤ ε`. Let `Γ = S₀ ∪ {v : v has a G^b-edge to S₀}`. Then `Γ` lies in one cluster of
`G`. Given `G^a`, its complement is stochastically dominated by i.i.d. Bernoulli(`ε`) qubits.

### 3.6 Winding cycles of good qubits (planar duality)

Call a qubit (a lattice edge) *open* if it lies in `Γ`.

* **The dual crossing.** Cut the torus along a horizontal line into a cylinder. If no open lattice
  circuit winds around the cylinder, there is a closed dual path from the bottom boundary to the
  top. This is the standard annulus duality for bond percolation. Such a path has at least `L − 1`
  dual edges, and the dual edges correspond to the closed qubits.
* **Counting.** There are at most `L · 4 · 3^{k−1}` dual paths of length `k` from the bottom
  boundary. Take the closed path self-avoiding, so that its edges are distinct and its probability is
  at most `ε^k`.
* **The bound.** Under the dominating Bernoulli(`ε`) measure, with `3ε = 3/4`, the probability of
  such a path is at most `Σ_{k ≥ L−1} 4L (3/4)^{k−1} = 16L (3/4)^{L−2} → 0`. The event "no open
  winding circuit" is decreasing, so the same bound holds for `Γ`.

An open circuit winding once around the cylinder is a lattice cycle `γ₁ ⊆ Γ` of class `(1,0)`.
The same argument with the roles of the axes exchanged gives `γ₂ ⊆ Γ` of class `(0,1)`. Both lie in
the cluster containing `Γ`.

### 3.7 Conclusion

With probability → 1, all the events of §3.4 to §3.6 hold. Lemma A then gives `z ∈ W_G + S_Z`.
So `P(z ∉ W_G + S_Z) → 0`. ∎

## 4. Remarks

* **No rate.** The proof gives `o(1)`, with no rate: Lemma B is a convergence in probability. The
  other steps have explicit rates: `K⁴ exp(−cβρ²L²/K²)` for the merging and `16L(3/4)^{L−2}` for
  duality. The size of `K` is `exp(O(1/(βρ)))`. A quantitative Lemma B would give a rate.
* **Why the isolated qubits do not matter.** About `L^{2 − cβ}` qubits are isolated. They are among
  the closed qubits of §3.6, whose density is at most `ε = 1/4`, and closed qubits at density
  below `1/3` do not block winding circuits. Only a fixed number of scales is used, `log₂ K`. The
  divergence of `Σ d^{−2}` at small scales enters only through Lemma B, inside a block.
* **What the cited theorem does.** Lemma B is the one place where `s = D` is used beyond a finite
  number of scales: `∫∫ |x−y|^{−2}` diverges, so every truncation `M` large enough is supercritical.
  For `s > D` the integral is finite and Lemma B fails for small `β`, as it should.
* **Literature.** I found no finite-volume (torus) statement for long-range percolation at `s = d`.
  Searches covered Newman–Schulman, Duminil-Copin–Garban–Tassion, Bäumler and arXiv:2509.09589,
  which lists open torus problems; I searched abstracts and titles only. The argument above avoids
  needing one: it uses the inhomogeneous random graph theorem inside blocks of a fixed number `K²`,
  not a statement uniform over all scales.

## 5. What is proved and what is not

* **Proved (paper, refereed):** the Theorem and the Corollary of §2, for the toric code, the capped
  couplings with every `λ > 0`, fresh signs, one averaged data period followed by any recovery.
  With `zero_mean_field.md` §4.1 this
  closes the critical case `2α = D`, `D = 2`: no memory.
* **Cited, not re-proved:** BJR Theorem 3.1 (Lemma B), and the annulus duality of planar
  percolation.
* **Not done:** Lean. Lean would need Lemma B, which is not in Mathlib; a self-contained proof of
  Lemma B would replace the citation. Also not done: other `D`, other codes, quasi-static signs,
  and the full circuit with noisy extraction (`zero_mean_field.md` §3 lists what that needs).
