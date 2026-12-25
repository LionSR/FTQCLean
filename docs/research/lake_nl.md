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
