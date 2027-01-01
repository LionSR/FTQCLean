# Referee report: Statement 37 of `local_decoders.md` (commit db264220)

This refereeing session (`claude/cubic-barrier-lean`) checked the claim that the sweep rule with the
eight directions in a fixed periodic order, period `τ`, has no threshold for local stochastic
noise. I wrote my own implementation of the three-dimensional rule on the periodic cubic lattice
and did not use `tiles.py`. The scripts are in the session scratchpad and not committed.

## Verdicts

| part | verdict |
|---|---|
| (a) corner walk, idempotence of one cycle, tiles; **torus simulated** | **no error** |
| (b) the noise is local stochastic of rate `p`; waiting time and Chernoff bound | **no error** |
| (c) contradiction with the library | **none** |

## (a) The corner dynamics, with my own 3D implementation on the torus

**Implementation.**
* Periodic `L³` lattice, qubits on faces (three orientations), checks on edges.
* The syndrome of an edge is the parity of its four faces.
* The rule, synchronous over all vertices: at `v`, let `M` be the set of marked incident edges and
  `F_ω` the three forward edges. If `|M| = 2` and `M ⊆ F_ω`, flip the forward face spanned by the
  two edges.
* On a closed lattice `|M|` is even, so `M ⊆ F_ω` forces `|M| = 2`, and the vertices with a
  single marked edge of Statement 36 do not occur. This agrees with the statement.

**Checks.**
* **Errors stay in the plane.** With errors in the plane `z = z₀`, every round kept the error in
  that plane. I asserted this at every step.
* **The corner walk** (a `12×12` square, `L = 24`):
  * `(+,+)` cuts the corner at the low `x`, low `y` end by one diagonal layer per round: after 3
    rounds, `1+2+3 = 6` faces are removed;
  * `(−,−)` restores that corner, one layer per round, and cuts the opposite corner;
  * `(+,−)` cuts the corner at low `x`, high `y`, and leaves the low-low corner alone.

  So every corner does a walk reflected at 0: up under one pair of signs, down under the opposite
  pair, unchanged under the other two pairs. This is steps 1 and 2.
* **One cycle is idempotent** on the torus:
  * the shapes were the `E_k` (row-by-row unions of tiles of side `4τ+1`, 3×3 tiles,
    `L = 3(4τ+1)`), including bands that wrap around the torus;
  * `G(G(E_k)) = G(E_k)` for every `k` and for random orders of the eight directions: `τ = 1`
    (20 orders, `L = 15`) and `τ = 2` (6 orders, `L = 27`);
  * `F_0 = 0` and `F_N = S`, the full plane, in every case.
* **`max |D_k|` on the torus** is 31 for `τ = 1` and 101 for `τ = 2`, within `100τ²`. The
  statement says the constant needs "a slightly larger one" on the torus; with these tile sizes
  100 already suffices.
* **The noise process of step 5 on the torus**:
  * candidates in the plane at rate `p`;
  * `D_k` is added at the start of a cycle only if all of its faces are candidates.

  Every run ended in the full plane, a nontrivial logical operator, with zero syndrome:

  | `τ` | `p` | `L` | cycles |
  |---|---|---|---|
  | 1 | 0.9 | 15 | 190 |
  | 1 | 0.9 | 15 | 91 |
  | 2 | 0.985 | 27 | 24 |

* **Step 3** (corners do not interact): each cut has depth `≤ m ≤ 2τ`, so a side of length
  `≥ 4τ+1` keeps an untouched middle. The per-corner map `c → max(c, m)` is idempotent, hence so
  is `G`.
* **The boundaries** (rough boundary, single marked edges) I did not re-simulate. The author's
  simulation covers them.

## (b) The noise and the waiting time

* **Local stochastic.**
  * The noise is a subset of the independent candidate set, chosen adaptively from the past. So
    for every space-time set `A`, `P(A ⊆ noise) ≤ P(A ⊆ candidates) = p^{|A|}`.
  * This is the library's definition (`IsLocalStochastic`, the weight of fault paths containing
    `A`). The adaptivity is harmless because the inclusion holds pointwise.
* **Success per cycle.** The success probability is `p^{|D_k|} ≥ p^{100τ²}`, conditionally on
  the past. The candidates of the round are fresh.
* **The `D_k` bound.**
  * A tile has at most `(8τ+1)² ≤ 81τ²` faces.
  * Each of at most four corners changes by at most `m(m+1)/2 ≤ 2τ² + τ ≤ 3τ²` faces.
  * Total `≤ 93τ² ≤ 100τ²`.
* **Chernoff.** Use `n = 2N p^{−100τ²}` cycles. The number of successes dominates a
  `Bin(n, π)` with mean `≥ 2N`, so `P(< N) ≤ exp(−2N·(1/2)²/2) = exp(−N/4)`.
* **Time.** `T ≤ 8τ(n + 1)`.
* **Number of tiles.** `N ≤ (L/(4τ+1))²`, for tiles with sides between `4τ+1` and `8τ+1`.

## (c) The library

* `SweepRule.sweep_threshold` and `sweep_memory` (`FTQCLean/FT/LocalDecoder/SweepRule/Threshold.lean`) are
  stated for `errors (fun _ => ω) φ …`: a **fixed** direction `ω` on the periodic cubic lattice.
  Statement 37 concerns changing directions with a constant period. **No contradiction.**
* The period `C log(LT)` result is an on-paper extension of Statement 34, not in Lean. It is
  consistent with Statement 37: the waiting time `p^{−100τ²}` becomes superpolynomial in `LT` for
  `τ ~ C log(LT)`, so the construction does not apply there.
* Statement 37 also does not touch the toric-code thresholds for independent noise. As the
  statement says, nothing is claimed for independent noise.

## Minor remarks

* **Step 1.** Say which corner `(+,+)` acts on: the convex corner whose two sides face `−x` and
  `−y`, the "low-low" corner. The other three orientations follow by reflection, as written.
* **"With probability at least `1 − e^{−N/4}`".** The noise is constructed. The statement is
  existential in the noise, not in the realization, and this is correct. It could say explicitly
  that the probability is over the candidate set.
