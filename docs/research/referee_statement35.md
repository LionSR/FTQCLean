# Referee report: Statement 35 and the extensions of Statement 34 (`local_decoders.md`)

Independent referee, another session. The model is Claude Opus 5.5 (`claude-opus-5-5`). I used paper,
my own Python and the author's scripts, and no Lean. Statement 34 itself (`SweepRule.sweep_threshold`) was not
refereed again. My scripts are in `docs/research/scripts/referee_statement35/`. Run them from that folder. `lat.py`,
`sweep.py` and `sheet.py` are the lattice, the rule and the sheet. The other scripts are the checks named below.

## Summary

| Part | Verdict |
|---|---|
| Statement 35, step 1 (frozen tiles), own implementation, L = 9..16, four outward directions | **no error found** in the result. The text describing the tiles is misleading (**fixable**, wording) |
| Author's lattice against the text of VBK | **no error found**. The lattice is VBK's construction. Two of VBK's own sentences do not fit it (listed below) |
| Step 2 (the noise) | **no error found** |
| Step 3 (the holes are local stochastic) | **no error found** in the result. The independence sentence is loose (**minor**, fix given) |
| Step 4 (the sheet survives VBK's final decoding) | **fixable error.** VBK's Theorem 1 is not proved for local stochastic noise; its proof uses the BK inequality. A second gap: the sentence after the theorem claims more than the theorem |
| Extension (1), changing directions | **no error found** (one step needs a sentence; constants are conservative) |
| Extension (2), rhombic dodecahedral lattice | **fixable error.** Lemma 1' is false for one of the choices that VBK's Definition 1 allows at vertices of type II. It is true when the rule flips one face there |

No fatal error found.

## 1. Statement 35, step 1: own implementation

### The definition used

VBK, arXiv:2004.07247 v2, Section II.3, quoted: "We start with a cubic lattice of size (L−1)×(L+1)×L, with vertices at
integer coordinates (x,y,z)∈[0,L−1]×[0,L+1]×[0,L]." "To construct a rhombic dodecahedral lattice, we create vertices at
the centre of cubes with coordinates (x/2,y/2,z/2) satisfying x+y+z=1mod4 and xyz=1mod2." "Then for each vertex at the
centre of a cube, we create edges from this vertex to all the vertices (x,y,z) of its cube satisfying 0<y<L+1 and 0<z<L."
"Finally, we delete the edges of the cubic lattice and all the vertices (x,y,z) of the cubic lattice with y=0,L+1 or
z=0,L." Qubits are on faces, and the X checks are on edges.

VBK do not define the faces of the lattice with boundaries. I take one face for each cubic edge of the box: the
rhombus formed by the two ends of the edge and the centres of the two odd cubes that contain it. Its boundary is the set of
its lattice edges that exist. I tried two readings:

* (A) only rhombi whose **two** centres exist, kept if at least one edge exists;
* (B) also rhombi with one centre (half faces on the planes x = 0 and x = L−1).

(A) gives a code with k = 1 for L = 3, 4, 5, 6. (B) gives k = 11, 19, 29, 41, so (B) is not VBK's code. Under (A) the
boundaries at the ends of x are smooth and the other four are rough, as in VBK Fig. 3(b). At L = 5 (A) has 227 faces,
the number the author quotes. The rule is Definition 1 of VBK, literally (`sweep.py`):

* *trailing:* `σ|v` is not empty and every one of its edges goes to the future of v;
* *future face:* v ⪯ every vertex of the face, by increasing lattice paths;
* *φ(v):* a set of future faces at v with `[∂φ]|v = σ|v`; the smallest such set, and if there is none, nothing.

Whether a configuration is a fixed point does not depend on the choice of φ. A face is in the future of only one
vertex, so flips cannot cancel.

### What I found before reading the author's scripts

* The sheet S, defined as the faces whose vertices have x ≥ 1/2 with equality for some vertex, has no syndrome. It is a
  nontrivial logical operator: it has odd overlap with an X logical computed by GF(2) elimination.
* The x = 0 face of the box has no faces of its own. So for the four outward directions (ω_x = −1), a centre at x = 1/2
  has one future face instead of three. That is the "missing face" of the paper.
* **Subsets of S are never frozen in the bulk.** For ω = (−1,−1,−1) the rule acts on a subset U ⊆ S exactly when a 1D
  condition fails. Index S as the edges of a square grid; let a(v), b(v) be the numbers of "down" and "up" edges of U at
  the even grid vertices v. The condition is `(a(v), b(v)) ∈ A` and `(b(v), a(v+(1,1))) ∈ A`, with
  `A = {(0,0),(0,1),(1,1),(2,1),(2,2)}`. I checked this prediction against the rule on 3000 random subsets
  (`chain2.py`), with no mismatch. Along each diagonal the counts must be constant 0 or 2, then 1 up to the end. So a
  nonempty bounded subset of S away from the rough boundary is never frozen: the last nonzero count along the diagonal
  fails the condition. 12000 random subsets of the interior, over the four outward directions, gave no fixed point
  (`blobs.py`).

So the tiles cannot be pieces of S. This is what the paper text suggests ("sets of at most 24 faces near one cell", "all
tiles together are exactly S").

### The author's tiles and the comparison

The script (`stagefull.py`) does something different, and it works. A tile is a region of S **relaxed under the rule**:
the region is added to the current base and the rule is run to its fixed point; the tile is the difference. At L = 16,
every tile has faces off S (112 to 144 faces in all, for each direction), tiles overlap (53 to 64 pairs), and S is the
**sum mod 2** of all tiles.

* I built the tiles with the same recipe in my own code (`mytiles.py`). For L = 9..16 and all four outward directions
  they are **identical, face for face**, to the author's (`export_tiles.py` exports the author's).
* My checker (`verify_tiles.py`) confirms the author's condition for L = 9..16 and all four directions: every union of
  family k with families < k complete is a fixed point, and the sum of the tiles is S. Tiles have at most 24 faces.
* It also confirms the condition that Step 2 actually produces, which is stronger. At each vertex it takes every set of
  tiles touching it that is closed under "a tile of family k present ⇒ the tiles of families < k within two cells
  present". All are frozen. Tiles that touch a common vertex are at most one cell apart.
* The author's argument for larger L (period 4 in the bulk, and only L mod 4 matters at the rough boundaries) is not
  proved by the script. I checked directly instead, with the same result, for L = 20, 21, 22, 23, 24 and 28 (all
  residues mod 4).
* I simulated the process of Step 2 directly (`process.py`, L = 16 and 24): tiles are added stage by stage with the
  eligibility rule. In no round did the rule change anything. After VBK's Algorithm 1 (eight directions, 2L rounds
  each, no noise) the syndrome was cleared and the logical class was 1 in all runs with few holes.

**Fix (wording).** Say that a tile is a relaxed region, contains faces outside S, may overlap other tiles, and that S
is the sum mod 2 of the tiles. Say also that the noise flips the faces of the tile.

## 2. The author's lattice against VBK's text

`full.py` (`rdfull`) is reading (A) above: the same box, centres, kept vertices and edges, and faces with both
centres. The sheet `low` (min x over the four corner points = 1) is the same set as mine. `rd.py` (`rdslab`) is a
different lattice: a slab, periodic in y and z. It is used only for the simulations with independent noise, and the text
says so.

Differences from VBK's text. None of them affect Statement 35.

1. VBK: "Some faces in ℒ only have one or two edges". Under (A) the faces have 4 or 2 edges and never 1 (at L = 5: 173
   and 54). One-edge faces appear only with the half faces of (B), which give the wrong code.
2. VBK, smooth boundary: "For each such vertex, there are two problematic directions (both of which point outwards…)".
   With Definition 1 taken literally, every bulk centre at x = 1/2 fails for **all four** outward directions; its one
   future face cannot match most trailing patterns. VBK do not define the "trailing vertex condition" precisely, so this
   may be a matter of definition. For the construction it only matters that outward directions fail, and that agrees
   with VBK.
3. VBK, rough boundaries: "the problematic sweep directions are those that point inwards". With Definition 1 literally
   (a one-edge restriction of a face may be matched), no rough-boundary vertex fails the local test. Still, single
   errors at the rough boundaries stay for the inward directions only, as the author says. At L = 5, 54 of 227 faces stay
   for some direction, the author's number (`single.py`).
4. The author's table keeps at most three faces of φ (`[:3]`). In the bulk and at the boundaries no minimal φ has more
   than three faces, and my tiles are identical to the author's, so this has no effect.
5. The author checks only the boundary at x = 0. The boundary at x = L−1 is its image under a lattice symmetry: x ↦ 2(L−1)−x
   (doubled coordinates) for even L, the point reflection for odd L. So nothing is missing for the statement "points out
   of one of the smooth boundaries".

## 3. Steps 2, 3 and 4

**Step 2: no error found.** A subset, chosen with full knowledge, of an independent rate-p set is local stochastic with
rate p. The rule changes nothing in any round, by step 1 and the process check above. Several tiles added in one round
give the sum of the tiles, which is a subset of the candidates.

**Step 3: no error found (minor wording).** "Independently for different tiles, up to a constant factor for tiles with
common faces" should be replaced by a witness argument. Let W_t be the event that the candidates of tile t were never
complete in a round of its own third; it depends only on candidate bits. A missing tile has a tile within 2·2 cells
with W true (by induction over the families). Tiles meet boundedly many others, so from any set of tiles with W one can
choose a constant fraction with pairwise disjoint faces. Their W events are independent, each with probability at most
`(1−p^24)^{τ/3}`. A tile has at most 24 faces. This gives `P(r given faces in H) ≤ (C ε^c)^r`, as claimed.

**Step 4: fixable error.**

* *(a) VBK's theorem is not proved for local stochastic noise.* The text says the proof of VBK's Theorem 1 "uses only
  that r given faces have errors with probability at most p^r". That is not so. VBK's Supplementary Note 1 refers to
  Kubica–Preskill (arXiv:1809.10145, App. D.2) for the probability bound. There the noise is assumed independent
  ("We assume that the qubits are independently affected by Z error with probability p"), and the recursion for chunks
  uses the van den Berg–Kesten inequality for disjoint occurrence, pr(E∘E′) ≤ pr(E)pr(E′), which needs a product
  measure. H is not a product measure.
  *Fix:* replace the BK step by the usual counting bound. A level-n chunk contains a set of 2^n faces with a tree
  structure at scales Q^k. The number of such sets through a given face is at most `C^{2^n}`, and each set is in H with
  probability at most `ε'^{2^n}`. This gives `(C ε')^{2^n}`, which is what the rest of the proof needs. This is
  standard, but it has to be written down or cited.
  A second point: the part of Note 1 I could read (through a fetch, not in full) does not treat rough and smooth
  boundaries explicitly. Kubica–Preskill's Theorem 3 is on the torus. Statement 35 relies on VBK's Theorem 1 holding for
  the lattice with boundaries as published. That reliance should be stated.
* *(b) The sentence after the theorem claims more than the theorem.* The theorem is right as stated: the final
  decoding comes right after the outward block. But the next sentence says "every schedule with all directions and a
  growing period is covered". In a schedule where other noisy blocks follow the outward block, the adversary can stop
  the noise. Then S, which has no syndrome, is never touched, but H evolves under noiseless rounds in other directions
  before Algorithm 1. Theorem 1 says nothing about this composite decoder.
  *Fix:* either restrict that sentence to schedules whose last noisy block before the final decoding points outward, or
  prove that noiseless sweeps keep a sparse H correctable. Kubica–Preskill's support property (Lemma 2: σ(T) stays in the
  causal diamond) is the natural tool, but it is proved on the torus.

The end-to-end simulations (mine and the author's) agree with the conclusion. They are not a proof of (a).

## 4. Extensions of Statement 34

### (1) Changing directions: no error found

I checked the steps:

* `6(n+r−1) ≥ g + size(S) − Σ span(R)`: the leftover clusters keep their spans.
* `span_new(R) ≤ 3 · 6(n_R−1)`.
* `g + size(S) ≤ 18(ν−1)`. This needs n + r ≥ 1, which holds.
* At most `4g + (n+r−1) + Σ_R (25 + 24)(n_R−1) ≤ 122(ν−1)` edges.
* `g ≥ τ'` when r ≥ 1.
* The piece of `m₀ = ⌊τ'/4⌋` steps with at least `m₀/488` noise points, so `c = 1/(4·28·488) = 1/54656`.
* Sizes outside B′ are below `18 m₀/244 < L/32`.

Points to add:

* The poles of R for the new functionals need not be vertices of R's old graph. The text joins them by "paths". It
  should say that these are walk steps of displacement at most 2 at the time t₀, not paths of arrows; their length is
  bounded by the coordinate differences of R. This is what the walk counting needs, and it works.
* State B′ as an event, with the union over all blocks.
* The noise points `F_t` use `D_ω`, the set D for the direction of that round.

The remark on a constant period is reproduced: with the four in-plane directions, τ rounds each, the smallest square loop
left after 160τ rounds has side 2τ+1, for τ = 1, 2, 4, 8 (`square2d.py`, my own 2D code).

### (2) Rhombic dodecahedral lattice: fixable error

The functionals, the table and the growths 2/3, 1/3, 1/3, 2/3 along the positive edges are correct. I recomputed them
with `z(f₀) = (¼,¼,¼)` and `z(f₁) = (¾,−¼,−¼)` and so on.

**The error.** At a vertex of type II the future faces are `{f₁f₂}`, `{f₁f₃}` and `{f₂f₃}`, and the sum of their
restrictions at v is 0. So every trailing pattern, for example `σ|v = {f₂, f₃}`, has two solutions: the face `{f₂f₃}`,
or the two faces `{f₁f₂, f₁f₃}`. VBK's Definition 1 allows either. With the second, the vertex `v+f₁` (type 8,
`ℓ = (1,0,0)` relative to v) can get a syndrome although `f₁ ∉ σ|v`. Then no syndrome vertex nearby at time t needs to
have `ℓ₁ ≥ 1`, and Lemma 1' fails. The row "II → v+f₁+f₂" of the table and the phrase "the others follow by symmetry"
miss this case.

*Numerical check* (`lemma1p.py`, bulk of the lattice with boundaries, ω = (1,1,1), excuses searched within distance 2):

* with one face flipped: no violation at 5477 points;
* with the larger φ preferred: 881 violations at 8638 points.

At type 8 vertices φ is unique, so the problem is only at type II.

*Fix:* state that at type II the rule flips the single face `{f_i f_j}` with `σ|v = {f_i, f_j}`. The author's
implementation does this; it takes the smallest φ. Alternatively, prove Lemma 1' with other functionals for the other
choice; I have not tried. Then Lemma 1' holds.

The rest of (2) is fine:

* *The count:* the sum of the functionals is `−ψ ∈ [−⅔, 0]`, this costs at most 4/3 for each edge, and the final spans
  are at most 0.
* *The other directions:* the claim that they are images under symmetries is right. Reflection `x_i ↦ 2 − x_i`
  (doubled coordinates) is a symmetry.
* *Step 4:* the change to Step 4, components taken at a larger bounded distance, is plausible but not written out.
  **Minor point:** write it out.

## What I did not do

* I did not prove that the tiles stay frozen for all L. I checked L = 9..16 and 20..24, 28. The periodicity argument is
  the author's, and it is not proved.
* I did not write the counting proof of fix 4(a), or prove fix 4(b).
* I did not read VBK's main-text Theorem 1 proof in full. I read Supplementary Note 1 through a fetch, and only the main
  text and appendices A–D.2 of Kubica–Preskill. The end of D.3 was only summarized.
* For extension (2) I checked Lemma 1' numerically and its table by hand. I did not redo the constants of the Proposition.

## 5. Statement 36 (cubic lattice with rough boundaries)

Read from commit `0c18909` on `claude/eager-pasteur-1slsni` (the text is the same as in `833bac1b`). I did not read
`cubic_wall.py`. My own 3D code is `cubic_height.py`, which builds the lattice and the rule and checks the height model,
and `cubic_noise.py`, which runs the noise of step 2 and then noiseless sweeps.

| Part | Verdict |
|---|---|
| (a) reading of the rule at rough boundaries | **fixable error (wording and consistency)**: the reading is defensible, but it is not what Definition 1 says literally, and Statement 35 uses the opposite reading |
| (b) step 1, height model | **no error found** |
| (c) steps 3–4, deficit recursion and path count | **no error found** |
| step 5 and the theorem as stated (for this reading) | **no error found** |
| the simulation remark for small periods | **minor**: not reproduced |

### (a) The reading of the paper

These quotes are from VBK, Section II.1, read through a fetch. I could not read Supplementary Note 2 word for word: the
fetch returned only a summary of it, so I cannot check what that note says about the rough boundaries of the cubic
lattice.

* Condition 5 for a causal code: "if σ|v is nonempty and σ|v⊂↑(v), then there exists a subset of qubits
  φ(v)⊆𝒬|v∩↑(v) satisfying [∂φ(v)]|v=σ|v and ◊(φ(v))=◊(σ|v)."
* Definition 1: "If v is trailing, then find a subset of qubits φ(v)⊆𝒬|v∩↑(v) with a boundary that locally matches σ
  … Return φ(v)." **Definition 1 has no condition on the causal diamond.**
* Section II.3: "some vertices on the boundaries of ℒ will not satisfy the trailing location condition … some syndromes
  near the boundary are immobile".

At a vertex v in a rough plane with one marked forward edge e = (v, v+e_i), a face {i, j} that is forward of v exists,
and its j-edge at v is missing. Its restriction at v is exactly {e}. So Definition 1, taken literally, **has** a
solution and flips that face. Condition 5 fails there, because ◊(face) ≠ ◊(e), as the statement says. So the reading
"does nothing" is supported by the word "immobile" and by condition 5, but not by the literal Definition 1.

* **The inconsistency with Statement 35.** Statement 35 (its section "Checks and simulations") takes the literal reading
  for the rhombic dodecahedral lattice ("a vertex must be allowed to move a syndrome with one edge if the other edge of
  the face is missing; otherwise the rough boundaries never work"). Statement 36 takes the opposite reading for the cubic
  lattice.
* **What the reading changes.** For the cubic lattice the "do nothing" reading is not absurd. A single error next to a
  rough boundary is still removed by some direction, because the vertex at x = 1 has two marked forward edges. My code
  confirms this. With the literal reading, a straight wall **moves in all eight directions** (`cubic_height.py`), so the
  height model and the theorem do not apply. The statement says this under "Not covered".
* **Fix.** Say that Definition 1, taken literally, flips a face at such vertices, and that Statement 36 is about the
  other rule. Say the same thing in Statements 35 and 36. Do not claim that the theorem is about VBK's decoder unless it
  is known which rule their code uses.

### (b) Step 1, height model: no error found

My own 3D implementation of the lattice and of the rule ("do nothing" at single edges) gives these results:

* I applied one round in a random direction to random height profiles, with L = 5, 7, 9 and random planes z₀, 10800
  rounds in all. The column form was kept every time, and the new heights equal the predicted up and down updates
  exactly: 0 mismatches.
* Straight walls 1 ≤ n ≤ L−1 have a syndrome of L edges and do not move in any of the eight directions. n = L is S, with
  no syndrome. S is not in the span of the cube stabilizers (GF(2) check), so it is a nontrivial logical.
* By hand: at a step, a vertex has two forward marked edges only on the lower side when x' = x − ω_x is the higher
  column (up phase), or the higher side when x' is lower (down phase). The ends at x = 0 and x = L have one marked edge,
  so nothing happens there. ω_z plays no role.

### (c) Steps 3–4: no error found

* **8τ.** Between the noisy up phases of two consecutive cycles there are at most 4 + 4 down phases, even if the order
  changes from cycle to cycle. In s down rounds a height falls at most to the minimum within distance s. So the window
  8τ is right; with a fixed order 4τ would do.
* **The recursion.** Up rounds and noise never lower a height. In the noisy phase every round with a candidate raises
  n(x) by one while n(x) < j, and the rule only helps. So `n ≥ min(j, n_start + K)`. K_j(x) is dominated by Bin(τ, p).
  It is independent over (x, j), because each round's candidate is a fresh bit at a face chosen from the past.
* **The chain.** Follow the argmax back while d > 0. Then `Σ(1 − K) ≥ r` over m terms, so m ≥ r.
* **The probability.** `P(Bin(mτ, p) ≤ m − r) ≤ 2^{m−r}(1 − p/2)^{mτ}` is the exponential Markov bound with λ = 1/2.
  There are at most (16τ+1)^m ≤ (17τ)^m chains, and `Σ_{m≥r} δ^m ≤ 2δ^r` for δ ≤ 1/2.
* **Step 5.** `E Σ d ≤ L Σ_r 2δ^r ≤ 4δL`, and `P(some n(x) = 0) ≤ 2Lδ^L` are right. An all-positive profile stays
  all-positive under noiseless sweeps, because a fall stops at a neighbour's height. It has a syndrome unless n ≡ L. So
  the theorem holds as stated, for the "do nothing" rule.

### The simulation remark: minor

With my code and the order `itertools.product((1,-1), repeat=3)`:

* (8, 0.05, 100) and (16, 0.1, 60): the full sheet S, a logical error, in 5 of 5 runs.
* (12, 0.02, 60), 8 runs: 5 corrected, 2 left a straight wall with a syndrome, 1 gave S.
* (16, 0.05, 30), 4 runs: 2 corrected, 1 straight wall, 1 gave S.

So "the wall does not form, and the state is corrected" is not what happens in general. The outcome depends on the run,
and perhaps on the order of the directions. This does not affect the theorem. Reword the remark or give the order and the
number of runs.

## 6. Re-reading of the corrected Statement 35 and extension (2)

Read from commit `0635c0b` ("Corrections to Statements 34 and 35 after the referee report") on
`claude/eager-pasteur-1slsni`.

| Step | Verdict |
|---|---|
| Statement 35, new step 3 (witness argument with disjoint tiles) | **no error found** |
| Statement 35, new step 4 (chunk count replacing van den Berg–Kesten) | **no error found** (one point to check against the source, below) |
| Extension (2), new Step 4 (components at a larger distance) | **no error found** (two sentences to add, below) |
| the new restriction of the claim about schedules, and the status of the tile check | the fixes asked for in sections 3 and 1 are made |

### Step 3

1. Missing means W or a missing neighbour. A tile of family k that is missing at the end either had all its faces as
   candidates in no round of the k-th third (W_t), or was not eligible in such a round. If it was not eligible, a tile of
   an earlier family within two cells is missing; that tile is fixed during the k-th third. By induction over the
   families, a missing tile has a tile with W within 2 + 2 = 4 cells.
2. W_t depends only on candidate bits. It is about the faces of t in the rounds of its own third. `P(W_t) ≤ (1 − p^24)^⌊τ/3⌋`
   because a tile has at most 24 faces.
3. Choosing the witnesses. Each face of H is in at least one missing tile, since H is the sum of the missing tiles. So r
   faces need at least r/24 missing tiles. Each of these has a witness within 4 cells, and a witness serves boundedly
   many of them. So there are at least c r distinct witnesses. A greedy choice keeps c' r of them with pairwise disjoint
   faces.
4. Independence. Witnesses with disjoint faces have independent W events. So do witnesses of different families, even if
   their faces overlap, because they use different rounds.
5. The union bound. The witnesses lie within a bounded distance of the r faces, so there are at most C^r choices. This
   gives `(C ε^{c'})^r`. The step is correct.

### Step 4

* *The count.* The half that contains the given face f has A_{n−1} choices. The order of the two halves gives a
  factor 2. The other half has a face within distance Q^n/2 of f: at most c Q^{3n} faces, then A_{n−1} choices. So
  `A_n ≤ c Q^{3n} A_{n−1}²`.
* *The solution.* `a_n = log A_n / 2^n` satisfies `a_n ≤ a_{n−1} + (log c + 3n log Q)/2^n`, so `A_n ≤ C₁^{2^n}` with
  `log C₁ = Σ (log c + 3n log Q)/2^n < ∞`.
* *The probability.* A union bound over at most O(L³) faces and C₁^{2^n} chunks, each a fixed set of 2^n faces, gives
  `O(L³)(C₁ε')^{2^n}`. This uses only the local stochastic property.
* *The limit.* `2^{m*} = Θ(L^{log 2/log Q})`, so the bound tends to 0 for `C₁ε' < 1`. The step is correct.
* *To check.* The definition of a chunk used here (a face; or the disjoint union of two chunks of level n−1, with
  diameter at most Q^n/2) is the Bravyi–Haah form. The text should say that this is the definition used in the
  deterministic part of VBK's and Kubica–Preskill's proof (their "level-n chunk"), and cite where. I could not read the
  part of Kubica–Preskill App. D.3 where it is used verbatim. If their definition has a different factor in the
  diameter, only Q and c change.
* The text now says that the deterministic part with boundaries is taken from VBK as published. That is the right status.

### Extension (2), Step 4

1. Every face in the change X has a vertex in U = A_t ∪ A_{t+1}. For a face flipped by the rule, the base v is in A_t.
   For a face of the noise, the corners are noise points.
2. If b ≥ the diameter of a face, all vertices of a face that lie in U are in one component. So each face of X belongs to
   exactly one component.
3. If b > 2·diam(face), two faces with a common edge have their U-vertices within b of each other, so they are in the
   same component. This is the new fact the step needs.
4. So an edge of `∂(X_Q)` is not cancelled by faces of other components. It is therefore in `∂X = σ_t + σ_{t+1}`: both
   its ends are in U, and they are within b of Q, so they are in Q. The boundaries `∂Z_Q` of different components are
   disjoint, their sum is 0, and Lemma 5 goes through.

Two sentences to add:

* The Proposition has to be redone with links of displacement at most b instead of 2. The spans of links and the number
  of steps per link grow with b. "Only the constants change" is right, but say that this includes Lemma 3, the count of
  the steps of a walk.
* The components D_K of A_t are taken for the same relation, as in point 4.

### Still open (unchanged from sections 1–5)

* That the tiles are frozen for all L.
* The deterministic part of VBK's Theorem 1 on the lattice with boundaries.
* Failure at reading times after later blocks; the text now says this is not proved.
