# Lemma NL (no double leak) and Lemma 1′: counterexamples, a reduction, and the real gate

Subject: `lake_window_proof.md` §5 (matching-growth, 7a543ef). Simulator: `lake_nl/nl.c`, an exact
implementation of `LakeFin.stepF` from trivial messages. Each message carries the id-set of the
world-line it hit; in an odd collision the survivor inherits the union of the ids. Checkers:
`lake_nl/xev.py` and `lake_nl/l1check.py`, an independent Python implementation.

## 1. Lemma NL as stated is false

**Counterexample.** `v = 4`, error set `1110000111100110` (edges 0–15).
* At `t = 0` the anyons are `{0,3,7,11,13,15}`. At `t = 1` they are `{1,2,7,12,13,14}`.
* The anyon `x = 7` has neighbours `2` and `12`, both at distance 5 = v + 1. Both neighbours moved
  away from `x` at the step boundary as the rays passed: `3 → 2` and `11 → 12`.
* So `m⁺ = 7` hits anyon 0 (alive, now at 1) and `m⁻ = 6` hits anyon 13 (alive). Both readings come
  from living anyons beyond the neighbours, a genuine double leak.
* `x` then moves right.

**Exhaustive search,** all `2^22` error sets on 22 edges:

| v | strict double leaks (both readings 0 or a hit of a living non-neighbour) | latest t | double non-own including ghosts |
|---|---|---|---|
| 2 | 3132 | 4 | 98 176 |
| 3 | 2668 | 3 | 123 998 |
| 4 | 3072 | 2 | 75 616 |
| 6 | 642 | 2 | 11 810 |

"Ghosts" are hits of world-lines that have since annihilated (e.g. `11011100011010`, `v = 3`,
`t = 1`, `x = 6`). Every strict double leak found is early (`t ≤ 4`).

## 2. Lemma 1′ as stated is false

Lemma 1′ claims that from `t₀′ = τ + ⌈W/(v−2)⌉` every island anyon with an island anyon on a side
has a fresh reading on that side.

**Counterexample.** `v = 6`, the 100-edge set in `lake_nl/l1check.py`'s usage line (also printed
by `nl 6 100 500 3000 6 0.4`).
* At `τ = 3` the island is the single run between anyons `39` and `68`, so `W = 29`. Everything
  else has decoded by then.
* At `t = 11`, `(t−τ)(v−2) = 32 ≥ 29`. The anyons are `{39, 66}`. Anyon 39 has its partner on the
  right, but its right reading is `m⁻ = 56 > (t−τ+1)v = 54`: old, a hit of a pre-τ world-line.

**HC stale lock,** `v = 4`, error set `011010001100000011000110010010111111001110000100000101000100`
(found by hill-climbing).
* From `t = 2` the island is two anyons at distance 13, `W = 13`, `τ = 2`.
* The pair ping-pongs. At `t = 2` both move outward; at `t = 4` the right one moves outward with
  both readings old.
* At `t = 7` the left extreme anyon moves outward with both readings old (`m⁺ = 25`, `m⁻ = 29`),
  with `(t−τ)(v−1)/W = 1.15`.
* Steady approach starts only at `t = 8`.

## 3. Reduction: interior failures come from extreme anyons (paper proof)

Notation:
* `F(s)` is the rightmost island anyon at step `s`.
* A reading is old (relative to τ) iff it is 0 or `> (t−τ+1)v`; by `msgP_of_hit` this means a hit
  before step τ.
* `W = F(τ) − F_L(τ)`.

**Lemma R.** Let `t − τ ≥ W/(v−1)`. Suppose an island anyon `x` has an island anyon on its right
at `t`, but its right reading is old. Then there is a step `u ∈ [τ, t)` such that:
1. the anyon `Z` at `F(u)` moved right at step `u`, with `F(u+1) = F(u) + 1` and
   `F(u) − x(t) = (t−u)v`;
2. the right ray of `x` from step `u` backward coincides with the outer ray of `Z` at `u`. So
   `m⁻_x(t) = (t−u)v + m⁻_Z(u)`, and `m⁻_Z(u)` is old and nonzero;
3. by `MoveRF`, `m⁺_Z(u) = 0` or `m⁺_Z(u) > m⁻_Z(u)`, so `Z` had **both readings old**.
   Call this an X-event `X(u)`.

*Proof.*
* The ray covers `[r_lo(s), r_hi(s)]` at step `s`, with `r_hi(s) = x(t) + (t−s+1)v`.
* No island anyon lies at or left of `r_hi(t)`, or the ray would hit it at step `t`. So
  `F(t) > r_hi(t)`.
* `F(τ) − x(t) ≤ W + (t−τ) < (t−τ)v + 1 = r_lo(τ) − x(t)` when `(t−τ)(v−1) ≥ W`.
* `F(s−1) ≥ F(s) − 1`, since the anyon at `F(s)` came from `≥ F(s)−1`. Taking the first `s`,
  going back, with `F(s−1) < r_lo(s−1) = r_hi(s) + 1`, this forces `F(s−1) = r_hi(s) = F(s) − 1`.
  So the extreme anyon moved right at step `u = s−1`.
* The substep indices match: distance `(t−u)v + j` from `x` is hit at substep `(u+1)v − j + 1`,
  exactly the `j`-th substep of `Z`'s outer ray at `u`. So the two rays coincide.
* `MoveRF` needs `m⁻ ≠ 0`, and `m⁻ < m⁺` or `m⁺ = 0`. So `m⁺_Z` is old too. ∎

**Consequences.**
* **(a) NL is not the gate.** An interior anyon moving with both readings old at
  `t ≥ τ + W/(v−1)` forces X-events on both sides. Exhaustively (22 edges, v ∈ {3,4,6}) there is no
  interior both-old move after `τ + W/(v−2)`.
* **(b) Ping-pong.** Apply Lemma R to the inner side of `Z` at `u`; there is always an island anyon
  there, by parity. An X-event at `u − τ ≥ W/(v−1)` forces an X-event of the opposite extreme
  anyon at some `u' < u`. The chain alternates sides, and each link obeys
  `(u−τ)(v−1) ≤ W + (u'−τ)(v+1)`. This is the stale lock of the erosion note, now arising in
  history-consistent runs.
* **(c) Corrected Lemma 1″, conditional.** Suppose **XB(κ)** holds: in runs from trivial messages,
  X-events occur only at `u − τ < κW/(v−1)`. Then Lemma 1′ holds from
  `t₀″ = τ + (1 + κ(v+1)/(v−1)) W/(v−1)`.

**Numerics for XB.** Exhaustive search on 22 edges, random sets on 100 edges, and hill-climbing on
60–80 edges.

| v | max X-lateness `κ = (u−τ)(v−1)/W` | max Lemma 1′ violation lateness `(t−τ)(v−1)/W` |
|---|---|---|
| 3 | 1.17 | 1.60 |
| 4 | 1.15 | 1.40 |
| 6 | 1.05 | 1.43 |

So XB holds numerically with `κ ≈ 1.2`, and late violations stop by `≈ 1.6 W/(v−1)`.

## 4. What remains (the real gate)

**XB, the extreme-anyon lock bound.** It is open. By Lemma R it is equivalent to a bound on the
length of ping-pong chains between the two frontier anyons, each step outward with both readings
old, in history-consistent runs.
* `LakeFin.Leak.chain_length_le` has the right shape: chains are geometrically short unless in the
  exact lock at gap `v+1`.
* The HC example shows that chains of length ≥ 2 do occur.
* **Chain monotonicity (proof idea).** For an old reading write `m(u) = (u−τ)v + c(u)`, where
  `c ≥ 1` is the distance the ray travels before step τ. Lemma R gives
  `inner_R(u) = (u−u')v + m_L(u')` exactly. `MoveRF` needs `m_R(u) < inner_R(u)`, which is
  `c_R(u) < c_L(u')`. So along a chain, `c` strictly decreases forward in time, alternating sides,
  and the chain length is at most `max c ≤ (τ+1)v`. This bound depends on τ. Hence a proof may need
  a `λτ` term, as in §5, even though the data do not show one.
* **Data.** In random runs on 240 edges with τ up to 19, the excess `(u−τ) − W/(v−1)` of late
  X-events is at most 2 steps and shows no growth with τ.

For ErosionHC this only changes constants: the hole and fronts arguments can start at `t₀″`
instead of `t₀′`, provided XB is proved with some explicit `κ`.

## 5. XB: proof attempt (paper; not closed)

Setting: a run from trivial messages; island span `W` at τ; `t₀ = τ + ⌈W/(v−2)⌉`, after which
every fresh reading (`≤ W + 2(s−τ) + 1`) is smaller than every old nonzero one (`> (s−τ+1)v`).
`F_R(s)`, `F_L(s)` are the frontier anyons. An **X-event** `X_R(s)` means `F_R` moves outward at `s`
with both readings old.

**Step 1 (frontier drift, proved).** For `s ≥ t₀`:
* `F_R(s+1) ≤ F_R(s) − 1 + 2·[X_R(s)]`, and symmetrically for `F_L`.
* Reason: a frontier with a fresh inner reading `f` and outer reading `o` moves inward. Either
  `o = 0` and it moves toward `f`, or `o` is old and `o > f`. Annihilation only moves the frontier
  further inward.
* Hence `S(T) ≤ S(t₀) − 2(T − t₀) + 2·#X[t₀, T)`.
* So the island is gone by `T ≤ t₀ + S(t₀)/2 + #X[t₀, T)`, with `S(t₀) ≤ W + 2(t₀ − τ)`.

**Step 2 (injective partner map, proved).** By Lemma R, every `X_R(s)` with
`s − τ ≥ W/(v−1)` has a partner `X_L(s')`, `s' < s`, with `(s − s')v = F_R(s) − F_L(s')`.
* The map `s ↦ s'` is injective: as `s` grows by 1 the left side changes by `≤ 1`, while the right
  side changes by `v ≥ 2`.
* So the late X-events form disjoint alternating chains, each ending in the early window
  `[τ, τ + W/(v−1))`. That window holds at most `2⌈W/(v−1)⌉` X-events.
* Therefore `#X ≤ 2⌈W/(v−1)⌉·ℓ`, where `ℓ` is the maximal chain length, and the erosion time is
  `≤ t₀ − τ + S(t₀)/2 + 2ℓ⌈W/(v−1)⌉ = O(ℓ·W)`.

**Step 3 (c-monotonicity, proved).**
* Write an old outer reading at `s` as `(s−τ+1)v + c(s)`, where `c ≥ 1` is the distance travelled
  before step τ. X-events have nonzero outer readings, so `c` is finite.
* Lemma R gives the leaked inner reading exactly, and `MoveRF/LF` gives
  `c_R(u₀) < c_L(u₁) < c_R(u₂) < …` along a chain `u₀ > u₁ > u₂ > …`.
* So `ℓ ≤ c(u_last) ≤` the extra distance from the frontier's outer ray at the chain's first event
  to the first pre-τ world-line. This is at most `(u_last + 1)v`, i.e. `O(v·W/(v−1))` for the early
  window, **if** the first event lies in the early window.

  This gives `ℓ = O(W)` and an erosion time `O(W²/v)`, which is **too weak** for ErosionHC: it
  needs linear time.

**What is missing (the precise open lemma).**
* **Lemma C:** along a chain the excess decreases by a fixed fraction of the link length,
  `c(u_i) ≤ c(u_{i+2}) − α·(u_i − u_{i+2})v`, or the chain ends.
* With Lemma C, `ℓ = O(log W)` and the links shrink geometrically. Combined with Step 1 this gives
  ErosionHC with time `O(W)`.
* Lemma C holds heuristically while both outer rays track a single pre-τ world-line each. Two
  parallel rays offset by `ΔP ≥ (u_i − u_{i+2})(v−1)` hit a Lipschitz world-line with `c` smaller by
  about `ΔP·v/(v+1)`.
* It fails when a ray switches to a farther world-line, after passing one that died before τ.
  Excluding repeated switches is a reachability statement about the pre-τ history. It is the same
  kind of statement as matching-growth's Lemma S.

Status: Steps 1–3 are paper proofs. XB with linear time is reduced to Lemma C, which is open.
Numerically chains have length ≤ 2 (κ ≈ 1.2).

**Step 4 (the partner map is order-preserving, proved).**
* For late X-events `s₁ < s₂` on the right, their Lemma R partners satisfy `s₁' < s₂'`.
* Reason: the two inner rays are parallel lines of slope `v`. Since `F_R(s₂) ≤ F_R(s₁) + (s₂ − s₁)`,
  the `s₂`-ray lies weakly left of the `s₁`-ray at every common step. So going back in time it
  crosses the left frontier no earlier. Injectivity (Step 2) makes the inequality strict.
* So chains are non-crossing, parallel sequences.

**Assessment after matching-growth's E1/E2 data (chain_c.py).**
* c-monotonicity together with E1 (`c ≤ W + v` at a chain's first link; τ-free if proved) bounds the
  chain length by `W + v`.
* Lateness then grows per link by at most the factor `(v+1)/(v−1)`, from
  `a_i ≤ a_{i+1}(v+1)/(v−1) + W/(v−1)`. This is exponential in the chain length, so it is useless
  as a bound.
* E2, a per-step drop of `c`, is false: on the HC lock `c` drops 10 → 9 over 3 steps at `v = 4`.
* So any of the following gives no `κW/(v−1) + λτ` bound:
  * Steps 1–4;
  * c-monotonicity;
  * E1.
* What is needed is a **direct link-duration bound**. For example, the inner ray at the second link
  of a chain is already fresh. Equivalently, chains of length ≥ 3 do not occur after
  `τ + W/(v−1)`. Numerically no chain has length ≥ 3.
* Concrete next test: an exhaustive search for length-3 chains on 22–24 edges (nl.c can be extended
  to walk the Lemma R partners). A counterexample would show that XB needs a genuinely
  history-dependent `λτ` term.

**Step 5 (link duration and span, proved; conditional XB).** Let `c₁` be the largest outer excess
`c` at the earliest X-event of a chain, i.e. at the event in the early window `[τ, τ + W/(v−1))`.
* **Chain length.** By c-monotonicity (Step 3), every chain has `≤ c₁` links.
* **Number of X-events.** The early window holds `≤ 2⌈W/(v−1)⌉` X-events, and chains are disjoint
  (Step 2). So `#X ≤ 2c₁⌈W/(v−1)⌉`.
* **Span.** Frontier drift (Step 1) and `S(t₀) ≤ W + 2(t₀ − τ)` give, for all `s`,
  `S(s) ≤ S_max := W(1 + 2/(v−2)) + 4c₁⌈W/(v−1)⌉`.
* **Link duration (LD).** A link satisfies `(u − u')(v − 1) ≤ S(u') ≤ S_max`. This uses
  `(u−u')v = F_R(u) − F_L(u')` and the fact that a frontier moves outward by at most 1 per step.
* **Lateness.** Every X-event satisfies `u − τ ≤ W/(v−1) + c₁·S_max/(v−1)`.

Consequences, using matching-growth's tolerance (§11: lateness `O(W^a)` with `a < 2` suffices):
* if `c₁ = O(v)`, then `S_max = O(W)` and the lateness is `O(W)`, so `a = 1`;
* if `c₁ = O(W^b)`, the lateness is `O(W^{2b+1}/v²)`, which suffices for `b < 1/2`.

So the remaining open input is a bound on `c₁`, the excess of the stale outer reading at a chain's
first X-event: `O(v)`, or `O(W^b)` with `b < 1/2`. On the HC lock, `c₁ ≈ 10` with `W = 13` and
`v = 4`. `c₁` measures pre-τ debris beyond the island; it is an environmental quantity and needs a
reachability argument.

**Update (matching-growth, lake_window_proof.md §12–§13).**
* **Lemma C3 is false.** Hill-climbing finds length-3 chains at `v = 3` and `v = 4` (120–250 edges).
  At `v = 3` there are late X-events at lateness 1.4, 1.8 and 2.2 (`τ = 4`, span 10). Exhaustive
  search on 22–24 edges finds none.
* **The `c₁` route of Step 5 fails.** `c₁` grows like `vτ` (the trivial bound `(τ+1)v` is nearly
  attained) and is not controlled by `W`. Step 5 then gives lateness `O(τ²W)`, which is too weak.
* **Data:** chains have `≤ 3` links, and κ stays `≈ 2.2`, still creeping up slowly at `v = 4` and
  `v = 6`. So the per-link drop of `c` is large in practice.
* **Remaining targets:**
  * **Lk:** chain length `≤ L₀`, a constant. With Steps 1–2 it gives linear erosion.
  * **Lemma C:** a geometric decay of `c` every two links. It gives `ℓ = O(log W)`, i.e.
    `O(W log W)` erosion, which §11 tolerates.
