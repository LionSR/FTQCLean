# Plan: background noise for Lake's decoder in two dimensions at `v = ∞`

**Status: a plan. Proved so far: `FTQCLean/FT/LocalDecoder/Lake/TwoDInf.lean`, which contains the decoder
(Lake, arXiv:2506.03266v4, Def. 3.4, `D = 2`, `v = ∞`), the reduction of one row to the line,
and the slowness of the isolated pattern (`LakeTwoD.pattern_slow`). Everything below is not
proved.**

## Goal

The 2D analogue of `LakeRing.exists_log_rpow_le_mean_time`, on `ℤ_L²` with i.i.d. noise on the
links. The pattern lies on one row inside a box window, and the rest of each window is i.i.d.
background.

## What has to be built

| Piece | Content | Reuse | Estimate (lines) |
|---|---|---|---|
| P1 Kinematics | Every anyon moves at most one site per step. Any decoder that flips links only next to anyons keeps partners: if no anyon is left at `T`, each anyon at time `t` has another within `2(T - t) + 1` in the `∞`-norm. | Copy `LakeFin.LocalRule` to 2D. | 150 |
| P2 Decoupling | Two parts at `∞`-distance `≥ 3` whose anyons have a nearer partner in their own part than in the other evolve independently. This is the 2D `step_union` and `three_parts`. | Same structure as `InfDecouple` and `InfThreeParts`, with cones in place of left/right. | 500–700 |
| P3 Torus | The step on `ℤ_L²` is the step on `ℤ²` of a periodic lift. | `RingInf` lift argument, applied per axis. | 400 |
| P4 Cluster erosion (dynamics) | An isolated cluster of diameter `w`, with no other anyon within `c w`, clears within `c' w` steps and stays in its `w`-box. | None in the library. Lake Sec. 4.2.2 says this holds at `v = ∞` for `(W, W)_1` clusters with the original rules ("straightforward adaptation") but proves it only for modified rules. | unknown; research. At least 800 if a potential-function proof exists. |
| P5 Sparse hierarchy | Under i.i.d. noise of small rate, w.h.p. every window's background splits into clusters isolated at all scales. | Connected-set counting (`SimpleGraph.card_connectedFinset_le`) and the Peierls bounds (`FT/Counting/Peierls`). These count clusters, but the multi-scale isolation needs its own argument, as in the 1D `BackgroundProb`. | 800–1200 |
| P6 Assembly | Box windows, forced zones, Bonferroni, asymptotics. | `InfProb`, `InfHBG`, `InfAsymp` almost verbatim. Windows become `W × W` boxes. The exponent changes: the pattern has `5^l` errors in a box of `6^l × W`. | 600 |

**Total:** about 3300–3800 lines plus P4. The 1D chain was about 2000 lines (`Background*` about
1570, decoupling about 450). The 2D version is about twice as large, and P4 is a research risk.

## Evidence for P4

`lake_2d/erode2d.py` simulates the 2D decoder exactly as defined in `LakeTwoD.Move`: cones,
tie-break `-σ (a + 1)`, no move on an axis tie, OR feedback. In 3000 random clusters (box side
`w ≤ 8`, link density `0.15`–`0.6`), every cluster cleared within `1.67 w` steps and no error
ever left its box. The obvious worry is a diagonal neighbour, where a move along one axis keeps the
`∞`-distance. The tie-break resolves it: the two anyons of a diagonal pair pick different axes and
meet.

## Recommendation

- Start with P4. It is the only piece that could fail.
- First, prove it for clusters of at most 4 anyons with an explicit potential.
- Then look for a general argument, for instance the sum over anyons of the distance to the
  nearest partner, or Lake's erosion of `(W, W)_1` clusters.
- P1–P3 and P6 are mechanical and can follow.
