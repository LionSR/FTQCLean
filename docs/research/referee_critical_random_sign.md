# Referee report: `critical_random_sign.md`

Refereed: the version on `claude/eager-pasteur-1slsni` of 25 December 2026, with the reduction in `zero_mean_field.md` §4.1. I had no part in this work. I read Bollobás, Janson and Riordan (BJR), arXiv:math/0504589, Sections 2 and 3 and Lemma 8.1, in the PDF. My script is `scripts/critical_random_sign_referee.py`.

## Verdict

**The proof is correct. No fatal error and no gap.** For the toric code, fresh random signs, `α = 1` and the capped couplings with any `λ > 0`, no recovery works after one averaged data period, as `L → ∞`.

Four corrections of wording or constants are needed (§1). None of them changes the argument.

| Step | Verdict |
|---|---|
| Reduction, `zero_mean_field.md` §4.1 | correct |
| (1), the edge probabilities | correct for the midpoint distance; **not the distance of the Lean** (point 1) |
| (A) Lemma A | correct |
| (B) Sprinkling | correct, an exact identity of laws |
| (C) Lemma B, use of BJR Theorem 3.1 | correct, all hypotheses hold |
| (D) Merging the blocks | correct; block shapes to be fixed (point 3) |
| (E) Attachment | correct, with independence |
| (F) Duality and counting | correct |
| Corollary, "the threshold is exactly `α = 1`" | **needs "for small `λ`"** (point 2) |

## 1. To be changed

1. **The distance.** §1 says that it uses the couplings of the Lean, with `d_p ≥ 1/√2`. In the Lean (`failCoupling`) the distance is `siteDist`: the maximum norm between the anchor sites, an integer. It is `0` for the two edges at one site. So the constant `β` in (1) is not that of the Lean. The repair is one line. With the midpoint distance `d`, `siteDist ≤ d + 1/2`, and `d ≥ 1/√2`, so `1 + siteDist ≤ (1 + 3/√2) d`. Then (1) holds with `(1 + 3/√2)²` in place of `(1 + √2)²`. The Lean also sums over ordered pairs, so every pair occurs twice, with independent signs. This only adds edges.
2. **"The threshold … is exactly `α = 1`."** For `α > 1` the memory theorem `random_sign_power_law_memory` needs a small `λ`: `512 λ² Z(2α) ≤ e^{−2A}`, `A ≥ 828`. So the true statement is: for `α > 1` there is memory for small `λ`; for `α ≤ 1` there is none for any `λ > 0`. Nothing is known here for `α > 1` and large `λ`.
3. **Blocks that are not squares.** Lemma B is stated for squares. If `K ∤ L`, the blocks are rectangles with sides `⌊L/K⌋` or `⌈L/K⌉`. Apply Lemma B to a square of side `⌊L/K⌋` inside each block, with `ρ/2` in place of `ρ`.
4. **"Every `λ > 0`"** means the class `|g| ≤ λ (1 + d)^{−α}`, with the capped couplings as a member. For the literal couplings `λ (1 + d)^{−1}` with large `λ`, near pairs can have `sin² g > 1/2`, and then the splitting `X = BY` fails for them. This is harmless: only finitely many distances are concerned, so condition on these pairs, which gives the same shift for both states, and apply the proof to the others. Only distances `≥ d₀(λ)` are then available, and Lemma B and §3.5 still work. The note should either say this or say "capped".

## 2. The steps

### 2.1 The reduction

`X = BY` has the right law, and `2 sin² g ≤ 1` for `g ≤ 1/2`. Given `B`, `N` is a uniform combination of generators of `W_B`, so it is uniform on `W_B`. Then `z = w + s` gives equal conditional states. The triangle inequality gives even `(1 − P)/2 ≥ 1/2 − P`.

### 2.2 (A) Lemma A

`u ⊥ W_G` is constant on clusters, and `u ⊥ S_Z` makes `u·c` depend only on the class of the cycle `c`. If `γ₁` and `γ₂` share edges, the sum over `𝔽₂` drops them, and `u·γ₁ + u·γ₂` is still right. The parity argument holds for every `L`, odd too: the all-ones vector is a cocycle, and its pairing with the class `(1,1)` is `2L`. The classes are those over `𝔽₂`.

*Test.* 6000 random graphs on tori with `L = 2, …, 5`, by linear algebra from the definitions: in 3384 cases one cluster contained cycles of both classes, and `z ∈ W_G + S_Z` in all of them.

### 2.3 (B) The two sprinkles

With `q = 1 − (1 − P)^{1/2}` one has `1 − (1 − q)² = P`. So the union of two independent copies has exactly the law of `G`, edge by edge, and `q ≥ P/2`. The activated pairs are independent of each other by the reduction, so this is legitimate.

### 2.4 (C) BJR Theorem 3.1

The original hypotheses, and why they hold:

| Hypothesis | Here |
|---|---|
| Ground space: separable metric space, Borel probability measure | `[0,1]²`, Lebesgue |
| Vertex space (2.2): the empirical measure of the types converges to `μ` in probability. The points may be deterministic; an infinite set of `n` is enough | the `N = 2ℓ²` scaled midpoints; `n` runs over the numbers `2ℓ²` |
| Kernel: symmetric, nonnegative, measurable | yes |
| Graphical (Definition 2.7): (i) continuous a.e., (ii) in `L¹`, (iii) the number of edges is right in the mean | (i), (ii) `κ_M` is continuous, also on the diagonal, where it is `M`, and bounded. (iii) holds for every bounded a.e. continuous kernel on a vertex space, by Lemma 8.1, (8.2) |
| (Quasi-)irreducible, Definitions 2.10 and 2.11 | `κ_M > 0` everywhere |

Conclusion (iii) of the theorem is `C₁/n → ρ(κ)` in probability, and `ρ(κ) > 0` iff `‖T_κ‖ > 1`. The norm is a supremum over `f ≥ 0`, so the test function `1` is allowed.

*From the lattice to the continuum.* There is no problem, for two reasons. The kernel does not depend on `ℓ`. And the discrete graph dominates the BJR graph exactly, for every `ℓ`, not only in the limit: `κ_M(x_i, x_j)/N ≤ β' d_{ij}^{−2}/4`. (The factor `1/2` in `κ_M` is not needed; `2β'|x − y|^{−2}` would do.) The torus distance is at most the distance in the block, so (1) gives at least these probabilities. `M` and `ρ` depend on `β'` only, not on `ℓ` or `K`. **This order of the constants is essential, and the note has it right**: `ρ` is fixed before `K` in §3.5.

### 2.5 (D) Merging

`C_Q` is a function of the edges inside `Q`. The edges between blocks are independent of these. The exponent `8β'ρ²ℓ²/K²` is right, and there are at most `K⁴` pairs, with `K` fixed. `S₀` is a function of `G^a`.

### 2.6 (E) Attachment

* *Area.* Blocks that meet `{r + √2ℓ ≤ d ≤ 2r − √2ℓ}` lie in `A_r`. That ring has the area `π(3r² − 6√2 rℓ)`, which is at least `6 r²` for `r ≥ 8ℓ`. The claimed `r²` is far from sharp. In the test, over random positions, the blocks inside `A_r` had an area of at least `7.8 r²`.
* *Scales.* The annuli for different `k` are disjoint, they do not wrap, and there are at least `log₂(K/32) − 1` of them.
* *Independence.* `G^b` is independent of `G^a`, so `S₀` is fixed after conditioning. For `v ≠ v'` outside `S₀` the edge sets `{v} × S₀` and `{v'} × S₀` are disjoint. So the failures to attach are independent, each with probability at most `1/4`. Edges between two qubits outside `S₀` are not used, which is right.

### 2.7 (F) Duality

The closed qubits are dominated by independent ones with density `1/4`, and "there is a closed dual path" is increasing in the closed set. The dual path has to be taken self-avoiding, so that its edges are distinct and the factor `ε^k` is right; the note should say so. The count `4L·3^{k−1}` and the sum `16L (3/4)^{L−2}` are correct. A simple circuit that winds around the cylinder has the class `(1,0)`. The two directions need only a union bound, conditionally on `G^a`. Both circuits lie in `Γ`, which is in one cluster of `G`, so Lemma A applies.

## 3. Remarks

* For `α < 1` the theorem gives a second proof of the failure, as the note says, since `(1 + d)^{−α} ≥ (1 + d)^{−1}`.
* One scale of an Erdős–Rényi comparison cannot replace BJR: a square of any side `a` has `2a²` qubits and pair probabilities of order `β'/(2a²)`, so the mean degree is of order `β'` at every scale. The divergence over many scales is really used. A Lean proof needs a substitute for this.

## 4. Not checked

* The proof of BJR Theorem 3.1. I read its statement, the definitions, and the statement of Lemma 8.1.
* The section "Literature" of the note, and novelty.
* The annulus duality is standard and was taken as known.
* The Lean files beyond the statements of `random_sign_no_memory`, `random_sign_power_law_memory`, and the definitions of `failCoupling` and `siteDist`.
