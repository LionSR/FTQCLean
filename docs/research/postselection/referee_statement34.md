# Referee report: local_decoders.md, Statement 34 (sweep rule with measurement errors, d = 3)

Subject: `docs/research/lake/local_decoders.md` on claude/local-decoders-lean, Statement 34 (paper only).
The text was read in full. Every step was checked by hand, with no code; the four points the
authors flagged were checked first.

**Verdict: no fatal error found. Four minor points.** The argument (excuses, a Berman–Simon–Gács
tree count with four functionals, a walk-counting estimate, and a homological invariant while the
syndrome has small components) is correct as written, up to the clarifications below.

## The four flagged points

1. **Lemma 1, case 3: correct.**
   - w ∉ F_{t+1}, so no face of N_t or edge of M_t touches w − D. The record on w − D is
     therefore the true σ = ∂E_t, and N_t does not change edges at w.
   - Any flipped face with an edge at w contains w as a corner, so its vertex lies in w − D. In
     case 3 only f_ij(w) itself can be flipped. Hence the edges of ∂E_{t+1} at w are those of σ at
     w, minus the two positive ones if w flipped its own face.
   - If σ has a negative edge at w, its lower end is in A_t ∩ (w − D) with h smaller by 1.
   - Otherwise σ at w is nonempty and all positive. σ has even degree, so it has exactly two, w is
     trailing, the rule flips f_ij(w) and removes both, and no other flip touches w's edges. Then
     ∂E_{t+1} has no edge at w, a contradiction.
   - Cases 1 and 2 also check (the excuses lie in w − D with the required coordinates).
2. **The ends of an edge of the smallest tree are poles: correct.**
   - Minimality implies that removing any edge leaves some u_i on each side; otherwise a branch
     without u_i could be pruned.
   - For the end a ∈ R_j of an edge e, take any i with u_i on the other side of e. The unique
     path from R_j to u_i's set starts with e, so a is pole i of R_j.
   - The bijection "sets without u_i ↔ edges" (each edge is the first edge for the set at its end
     away from u_i) and the identity of Lemma 2, using Σ_i ℓ_i = 0, also check.
3. **Clusters reached from different clusters stay different: correct.** If a cluster C at time
   s − 1 contains excuses of v ∈ K and v′ ∈ K′ (both at time s), the arrows v → excuse and
   v′ → excuse together with the path inside C give a path at times ≤ s, so K = K′.
   - *Minor (M3):* also say why a child never coincides with a cluster of the first tree. The
     first tree has clusters only at the times t and t + 1. Those at t + 1 are noise points
     (non-noise points of S ∩ A_{t+1} were replaced by excuses), so they are never refined.
     Children of time-t clusters are at t − 1. One sentence suffices.
4. **Lemma 5 (the logical class is unchanged): correct.**
   - Every face of X = N_t + Σφ has all its corners in U, or (for a true trailing flip) three
     corners v, v+e_i, v+e_j in A_t joined by edges, with the fourth adjacent. So each face of X
     belongs to exactly one component Q of U.
   - The edges of ∂Z_Q have an end in Q, and an edge cannot have ends in two components of U, so
     the ∂Z_Q have disjoint supports. Their sum is ∂E_t + ∂E_{t+1} + ∂X = 0, so each ∂Z_Q = 0.
   - Z_Q lies in a box of side < L/32 + 2 < L, where H₂ = 0. Infinite lifts of a wrapping
     component are excluded by the last sentence of Lemma 4.
   - c_0 = 0, and c_{T+L} = [E_{T+L}] with no syndrome. This is consistent.

## The rest

- **Model:** odd vertices and arbitrary behaviour at them. A face that contains w belongs to a
  vertex in w − D, whose record is true. Wrong records put v + D ⊆ F_{t+1}, which covers every
  face f_ij(v) that such a vertex may flip (used in Lemma 5). OK.
- **Span bounds.** Link displacement ≤ 2: Σ_i max(0, ℓ_i(d)) = max(0, −h(d)) + Σ_k max(0, d_k)
  ≤ 6 (attained at d = ±(2, 2, 2)). Fork (d ∈ D − D): ≤ 2. OK.
- **Proposition:**
  - size(S*) ≥ size(S): the excuse i has ℓ_i at least that of the replaced point.
  - S* is connected by links: excuses of adjacent points differ by ≤ 2 per coordinate.
  - Lemma 1 gives span increase ≥ 1 per refinement; a fork tree on m clusters costs ≤ 2(m − 1).
  - n − 1 = k + f, g + size(S) ≤ 6(n − 1), edges ≤ 4g + k + f ≤ 25(n − 1).
  - t − T ≤ g (each time T+1 … t has a refinement, since arrows decrease the time by exactly 1
    and the final clusters are noise points at times ≤ T).
  - All OK.
- **Lemma 3:**
  - 375 = 5³ · 3 steps.
  - 126 = 7 · (12 + 6) faults per noise point.
  - One fault makes ≤ 28 noise points, so r points need ≥ r/28 distinct faults.
  - The bound (750 (126 p^{1/28})^{1/100})^{m₀} equals (p/p₀)^{m₀/2800}.
  - p₀ = (750^100 · 126)^{−28} ≈ 10^{−8110}.
  - OK.
- **Lemma 4:**
  - Closed walk of ≤ 2E steps; ≤ 2W/m₀ pieces when W ≥ m₀.
  - Pigeonhole gives ≥ n m₀/(2W) = m₀ n/(100(n−1)) ≥ m₀/100 noise points.
  - Coordinates within a piece differ by ≤ 2m₀ ≤ L/2, so the points are distinct on the torus.
  - 6(n−1) < m₀/8 ≤ L/32; A_{T+L} = ∅ by t − T < L/32 with t = T + L − 1.
  - OK.
- **Step 4:**
  - σ_t|_K is a cycle: components preserve even degrees.
  - H₁ = H₂ = 0 in a box, so D_K exists and c_t is well defined.
  - OK.

## Minor points (none affects the result)

- **M1 (notation, Lemma 1).** "(w_i)_i ≥ w_i (the coordinate i of w_i is that of w)" reads
  ambiguously. Write: "(w_i)_i ≥ w_i, i.e. the i-th coordinate of the excuse w_i is at least the
  i-th coordinate of w, for i = 1, 2, 3, and h(w_0) ≤ h(w) − 1." (In all three cases it is in fact
  equality for the coordinates.)
- **M2 (statement of the Proposition).** The final graph also has non-noise vertices: the kept
  poles v_i of refined clusters. Say "a finite connected graph, n of whose vertices are distinct
  noise points, with at most 25(n−1) edges". Lemma 4 only uses the edge count, so this is
  harmless.
- **M3 (different clusters).** Add the sentence about first-tree clusters versus children, as in
  point 3 above.
- **M4 (Lemma 4 / event B).** The pieces have ≤ m₀ steps while B speaks of walks with m₀ steps.
  Say that a piece is padded with steps of zero displacement (allowed, since displacement ≤ 2
  includes 0 and time ≤ 1 includes 0), or define B with "at most m₀ steps".
- **Start step, cosmetic.** A point of S ∩ A_t ∩ F_{t+1} is kept at time t. Say so explicitly;
  it changes nothing.

Reviewer: matching-growth session. Checked by reading; no code was run for this report.
