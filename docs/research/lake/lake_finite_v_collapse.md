# Lake's Gerrymandered pattern at finite speed: collapse to one pair

Status: plan and numerics. **Nothing here is proved.** This note covers the last missing
input to `LakeFin.pattern_slow_of_perturb` (`FTQCLean/FT/LocalDecoder/Lake/FiniteVGerry.lean`), which turns
the `v = ∞` analysis of `LakeInf` into a lower bound at finite speed `v`.

Source: E. Lake, arXiv:2506.03266, proposition "Gerrymandering" and Definition 3.1. Lake does the
computation for infinite message speed only.

## What is needed

`pattern_slow_of_perturb` needs a time `t₀` at which the anyons of
`LakeFin.run v (pat n l) t₀` are the anyons of the `v = ∞` run at time `a_l`, each moved by at most
`w`. At `v = ∞` that configuration is a single pair `{a_l, n^l − c_l}` (`LakeInf.iter_A`). So the
target is:

> **Collapse lemma (target).** For `n = 6` (or `n ≥ 5`), `v ≥ v₀` and every `l ≥ 1`, there are
> `t₀` and `x < y` with `anyons (run v (pat n l) t₀).E = {x, y}`, `|x − a_l| ≤ w_l` and
> `|y − (n^l − c_l)| ≤ w_l`, where `2 w_l + 2 < n^l − a_l − c_l` (for example `w_l ≤ ε n^l`).

With `n = 6`, `n^l − a_l − c_l ≈ (3/4) 6^l`. The lower bound then reads: anyons remain up to time
`t₀ + d` whenever `2 (w_l + d) + 2 ≤ n^l − a_l − c_l`. That is `Ω(6^l)` as soon as `w_l ≤ ε 6^l`
with `ε < 3/8`.

## Numerics (isolated pattern, `n = 6`, trivial initial messages)

These are the first time the finite-`v` run has exactly two anyons, and its pair. The deficit is
`(n^l − c_l − a_l) − (y − x)` as a fraction of `6^l`.

| l | `v = ∞`: t, pair | v = 2 | v = 3 | v = 4 | v = 6 | v = 11 |
|---|---|---|---|---|---|---|
| 3 | 6, (6, 167) | −0.028 | −0.019 | −0.009 | 0 | 0 |
| 4 | 34, (34, 1003) | 0.029 | 0.034 | 0.036 | 0.009 | 0.006 |
| 5 | 198, (198, 6023) | 0.104 | 0.058 | 0.048 | 0.030 | 0.009 |
| 6 | 1174, (1174, 36151) | 0.162 | 0.063 | — | 0.036 | — |

The two ends move inward symmetrically, by about the delay `t₀ − a_l`. At `v ≥ 3` the relative
deficit appears to level off, at about 0.06 for `v = 3` and 0.036 for `v = 6`. At `v = 2` it was
still growing at `l = 6`, though by less each level. Between the two ends nothing else survives.
In all runs tried (`l ≤ 4`, `v ∈ {2, 3, 4, 6, 11}`), the leftmost and rightmost anyons move by at
most one site per step and are never annihilated except with each other. So the decoding time is at least
`(R₀ − L₀)/2`. The kinematic bound `max_t (t + D(t))` (with `D(t)` half the largest anyon-free
error run) equals the decoding time exactly at `l = 3, 4, 5`.

**What fails.** A move-by-move comparison with `v = ∞` fails, and so does any domination of
wall positions. After an annihilation, the ends of the merged run follow the stale messages of the
vanished walls for a while. That moves them towards the vanished walls, which can be towards the
facing block. Example: `l = 4`, `v = 11`, an inward excursion of 2 sites, then the `v = ∞`
trajectory 4 steps late. The excursion is bounded, so the lemma has to allow a displacement `w`.

## Plan of proof

**Phase structure at `v = ∞`** (`LakeInf.slo`, `shi`). In phase `k` the runs are
`[n^k spread m + a_k, n^k spread m + n^k − c_k)`. Inside a group of `n − 1` consecutive runs the
gaps are `g_k = a_k + c_k`; between groups they are `G_k = n^k + a_k + c_k`. The span is
`s_k = n^k − a_k − c_k`. For `n = 6`, `g_k ≈ n^k/4`, `s_k ≈ 3n^k/4` and `G_k ≈ 5n^k/4`. The
`v = ∞` decisions are comparisons with fixed margins: `s_k / g_k → 3` for walls facing an inner
gap, and `G_k / s_k → 5/3` for walls facing an outer gap.

**Messages are retarded distances** (`LakeFin.msgP_of_hit`, `run_msg`). From trivial messages,
`m⁺` at `x` is the least `k` such that `x − k` held an anyon `k` substeps earlier. A message never
passes a live anyon, so a run's interior sees only its own walls. Anyons move at most one site per
step while messages cover `v` sites per step. So the retarded distance to a world-line now at
distance `D` lies between `D v/(v+1)` and `D v/(v−1)`, as long as that world-line existed
throughout the window.

**Error sources at finite `v`.**
1. *Retardation:* distances are distorted by a factor in `[v/(v+1), v/(v−1)]`. The comparisons
   above survive if `(v+1)/(v−1)` is below the margin ratio. That holds for `G/s = 5/3` once
   `v ≥ 5` (at `v = 4` the two are equal), and with room to spare when the perturbation from earlier phases is small.
2. *Ghosts:* after two facing walls annihilate, the outer ends of the merged run keep receiving
   their messages for at most `(s_k + g_k)/v` steps. During that time they may move the wrong
   way. The cost is displacement and delay `O(n^k / v)` per phase.
3. *Start-up:* before the first messages arrive, anyons do not move. The delay is `O(1)` at
   phase 1, and `O(g_k / v)` at the start of phase `k` for walls whose facing neighbour is
   beyond `v`.

4. *Leaks:* when an anyon moves away from a reader, the message stored at its old site, which is
   its own reading on its far side, travels on towards the reader. If that one-substep slice
   arrives at a reading substep, the reader sees "distance to the old site + the receding anyon's
   far reading" instead of the distance to the anyon (`LakeFin.Mp_continue`). An anyon recedes only
   when its far reading is smaller than its reading of the reader, which bounds the leaked value.
   But leaks can bounce between two mutually receding anyons. Numerics (pattern alone): leaks occur
   at every `v` tried. They land on the deciding (near) side only at small `v`: 16 times at
   `l = 5, v = 6`, and never at `l = 5, v = 20, 30` (all leaks there are on the far side, which is
   harmless). There are no single-step reversals at `l = 4, 5`, `v = 11, 20`. The proof has to
   control leaks at phase transitions, where the two facing ends recede from each other before
   they turn. That is the delicate step.

**The transition, in detail (open).** Take a facing pair of phase `k`: `x`, the right end of group
`A`, and `y`, the left end of group `B`, at distance `D ≈ g_k`. During phase `k − 1` both moved
inward in their groups, away from each other. After the merges of phase `k − 1` (time `t_d`), each
sees the ghosts of its own group's inner walls for a while, then its group's far end at about
`s_k ≈ 3 D`. It turns once its far reading exceeds its reading of the other. The difficulty is the
following.
- While `y` still recedes, `x`'s reading of `y` can leak. The leaked value is the distance plus `y`'s
  own far reading at emission, which is smaller than `y`'s reading of `x`, since `y` receded.
- Right after `x` turns, it moves in lockstep with the receding `y`. In lockstep a leak can recur at
  every step (`LakeFin.Leak.leak_spacing` on the matching-growth branch excludes this only off
  lockstep).
- Leaked values add about `D` per bounce, so a leak can turn `x` back only after about two bounces,
  given the margin `s_k / g_k → 3`. A proof needs either a bound on the number of bounces during a
  transition, or a better upper bound on the far reading of a receding anyon. The latter is natural,
  because a receding anyon recedes only while its far reading is small.
Numerically this never bites at `v ≥ 20`: at `l = 5`, `v = 20, 30` no leak lands on a deciding
side.

**Bound on the far reading of a receding anyon** (from the matching-growth session). Suppose `y`
is right of `x`, recedes at step `s` (`MoveRF`), and its slice is read by `x` at step `t` through
block `q` (`LakeFin.Mm_continue`). By the move rule, `y`'s far reading `mm_y` is nonzero and
`mm_y < mp_y` unless `mp_y = 0`. The leaked value is `L = (q+1) v + mm_y`.
- If `x` did not move away from `y` during `y`'s look-back, `mp_y ≤ (Y s − X s) + j`
  (`Mp_pos_le_of_track`), so `L < (q+1) v + (Y s − X s) + j ≤ 2 (q+1) v + 1 + j`. A bounce at most
  doubles the distance term.
- If `mp_y = 0`, nothing bounds `L` this way; that case needs `x`'s own far reading.

**Numerics on leaks that land on the deciding side** (pattern alone). For `n = 6`, near-side
leaks occurred 16 times at `l = 5, v = 6`, causing 16 single-step reversals, and 8 times at
`l = 5, v = 10`, with no reversal. There were none at `l = 5` with `v ∈ {8, 12, 16, 20, 25, 30, 40}`,
none at `l = 6` with `v ∈ {12, 30}`, and 8 at `l = 6, v = 20`. They are rare and not monotone in
`v`, so a proof must handle them. For `n = 8` they are much more frequent: 96 at `l = 4, v = 10`
and 672 at `l = 5, v = 10`. A larger `n` gives a larger margin `s_k / g_k = n − 3`, but more
leaks.

**Why the turn is marginal.** Groups are mirror-symmetric, so the two facing ends see their ghosts
clear at the same rate. A leak read by `x` at `t` carries about `D` plus `y`'s far reading at
`t − D/v`, which by symmetry is about `x`'s own far reading at `t − D/v`. While ghosts clear, far
readings grow by about `v` per step, so the two sides of the comparison differ by about `D − D`:
leaked values are borderline exactly during the turn. A proof needs either the resonance
arithmetic (`LakeFin.Leak` on the matching-growth branch) applied to approach-mode ping-pong, or a
variant pattern where the two facing ends turn at clearly different times. For example, the left
block could clear its ghosts faster than the right one, so that the end that turns first reads only
small leaks.

**Geometry at a merge, `n = 6`** (`v = ∞`, phase `k − 1` → `k`, `N = 6^{k−1}`):
`s ≈ 0.75 N`, `g ≈ 0.25 N`, `G ≈ 1.25 N`. At the merge time `t_d` the facing pair `x` (right end of
group `A`) and `y` (left end of group `B`) are at distance `D ≈ G + g ≈ 1.5 N = g_k`. The ghosts on
`x`'s far side form a ladder: the annihilation points of `A`'s inner pairs at distances
`P_i ≈ i s + (i − 1) g ≈ (i − 1/4) N`, for `i = 1, …, 4`. `A`'s left end is at `s_k ≈ 4.75 N`. The
ladder on `y`'s side is the mirror.
- Ghost `P_i` is visible to `x` while `t − t_d < P_i / v`. Both ends recede towards `P_1` while it is
  visible, since `0.75 N < D`. They turn at about `t_d + 0.75 N / v`, when `P_2 ≈ 1.75 N > D`
  becomes the far reading. By the mirror symmetry of the groups, they turn at about the same time.
- With `LakeFin.Turn.merge_turn` one needs `K > D + Q + F` and a clear far side up to `K`, where `F`
  bounds the far reading at every receding step. A purely value-based bound fails here. A leak adds
  about `D ≈ 1.5 N`, more than the ladder spacing `N`, so a ping-pong of leaks could climb the
  ladder: a receding step with far reading at rung `i` allows a leak that exceeds rung `i + 1`.
  What stops it must be the resonance arithmetic (`LakeFin.Leak`, `LakeFin.Turn.not_dvd_both`), not
  the margins. Numerically nothing like this happens for `v ≥ 11`: no landed leak changes a decision
  at `l = 5, 6`.

**Top-level induction (plan, revised).**
1. *Certified steps are exact.* At a step where every anyon's decision is certified, the finite-`v`
   step equals the `v = ∞` step: the near track is approaching and the far ray is clear by the margin
   (`LakeFin.Turn.moveRF_of_margin`, `LakeFin.moveRF_of_linear`, `LakeFin.linear_iter`). So between
   transitions no error accumulates. In particular, blocks of the same level whose decisions are all
   certified evolve as exact translates of each other. Their environments differ only in far readings
   that never decide.
2. *Errors come only from transitions.* At each merge of level `k`, the two turning ends (a) recede
   towards their first ghost while it is visible, which is about `P₁ / v ≈ 0.75 · 6^{k−1} / v` steps
   and is a legitimate `v = ∞` move at the retarded positions; and (b) make at most
   `m = 1 + log_{(v+1)/2}(D / v)` further wrong steps through leak chains. The chain recursion
   `u_{k+1}(v+1) = u_k (v−1)` is matching-growth's argument; the lock `u = 0` needs `D = v + 1` and is
   excluded because `D ≈ 1.5 · 6^{k−1} ≫ v`. Each wrong step costs 2 sites of gap, i.e. 1 step of
   delay.
3. *Delay accounting.* The transient (a) shifts both turning ends outward by `O(6^{k−1}/v)` and
   delays the level-`k` merge by the same amount. (b) adds `O(k)`. Summed over levels, the final pair
   is within `w_l = O(6^l / v) + O(l²)` of `{a_l, 6^l − c_l}`. That is `≤ ε 6^l` for `v ≥ v₀`, all
   large `l`, and an explicit finite list of small `l`.
4. *Asynchrony.* Different facing pairs may run different chain lengths, so blocks of the same level
   stop being exact translates after a transition. The invariant therefore carries per-anyon offsets
   bounded by the accumulated delay, and every certificate is checked with these offsets. The margins
   (`s/g → 3`, `G/s → 5/3`) absorb offsets that are `≤ ε 6^k`.

**Induction (original plan).** Phase `k` at finite `v` is described by `ε_k`-perturbed runs: the same combinatorial
structure, ends displaced by at most `w_k`, and a per-group delay of at most `δ_k`. Each phase adds
`O(n^k / v)` to both. So `w_k ≤ Σ_{j<k} c n^j / v ≤ c' n^k / v`, which is `≤ ε n^k` for
`v ≥ c'/ε`. With `ε` small enough, the margins in item 1 keep every decision as at `v = ∞`
outside the ghost windows. A proof along these lines gives a special case `v ≥ v₀` with an explicit
but probably large `v₀`. Pushing it down to `v = 3` would need sharper constants than this crude
accounting gives.

**Background noise.** This note concerns the pattern alone. Robustness to independent background is
a separate step (see `LakeFin.ErosionV`, `FiniteVDecoupleMin` and `docs/research/lake/lake_conjecture2.md`).

## Status

- Interface: `LakeFin.pattern_slow_of_perturb` (matching-growth branch, commit abb6752).
- Milestone 1, proved (`FTQCLean/FT/LocalDecoder/Lake/FiniteVRetard.lean`): retarded distance to an
  approaching track, clear back-cones, ray continuation and leaks, and the independent motion of
  separated anyons.
- Collapse lemma: not proved. Next steps: one clean phase (all ends move as at `v = ∞` while the
  near neighbours approach), then the transitions with leaks.

## State (paused)

**Decision.** Paused for Lean on the coordinator's decision. The open question is kept on paper for a
bounded time.

**Proved in Lean** (standard axioms only):
- `FTQCLean/FT/LocalDecoder/Lake/FiniteVRetard.lean` (this branch):
  - retarded distance to an approaching track: `Mp/Mm_pos_le_of_track`, with bound
    `min ((j+1) v) (distance + j)`;
  - clear back-cones and clear rays: `Mp/Mm_eq_zero_or_lt(_of_ray)`;
  - ray continuation and leaks: `msgP/msgM_continue`, `Mp/Mm_continue`;
  - separated anyons move independently: `mem_An_succ_iff_of_sep`, `An_succ_eq_image`;
  - clean decisions in a linear history: `moveRF/LF_of_linear`;
  - clean evolution of a certified configuration: `LinCert`, `linear_step`, `linear_iter`.
- `FiniteVLeak.lean` and `FiniteVTurn.lean` (matching-growth):
  - the exact leak condition, its uniqueness and spacing;
  - decisions from a margin with general tracks: `moveRF/LF_of_margin`;
  - bounded leaks: `moveRF/LF_of_leak_bound`;
  - the quiet-window turn `approach` and the merge step `merge_turn`;
  - the chain-length bound `chain_length_le`.

**Not proved: the collapse lemma.** The missing lemma is a count of wrong steps at a merge.
- A wrong step costs `O(1)` (one step of delay), so what matters is how many wrong steps a merge of
  level `k` produces.
- A chain of leak-caused recessions has at most `m ≤ 1 + log_{(v+1)/2}(D/v)` links, from the
  recursion `u_{k+1}(v+1) = u_k (v−1)` with integrality. That grows like `k / log v`.
- The leaked seeds per end obey `S ≤ 1 + 2 W / (v+1)`: the congruence of the leak equation under
  unit-speed recession is broken by each wrong step and restored only after `(v+1)/2` of them.
- Together with `W ≤ S·m`, this closes only if `m < (v+1)/2`, i.e. for `v ≳ k / log v`. That gives
  the lemma for `v` growing slowly with `l`, not for a fixed `v₀`, and it does not refute the
  conjecture at fixed speed.
- Needed instead: either **`O(1)` leaked seeds per end** (then `W = O(k)` per merge and `O(l²)` in
  total), or a **chain bound independent of `k`**.

**Why patterns without turning fail.** An end recedes before the turn because its outer gap exceeds
its current span. Sparsity requires empty stretches longer than the initial spans, so the outer ends
of every block must contract before its merges (matching-growth's `v = ∞` count of gap recessions
grows geometrically with the level for every gap ratio `c` tried). Patterns in which every gap is
shorter than the adjacent spans never turn, but they have weight `Θ(r)`. Dust placed in the gaps
costs linear weight, and ties are fragile at finite `v`.

**A candidate that avoids the count** (not checked). In the family `S(O) = O^{n−1} 0^{c|O|}`:
- *Claim:* first-generation leaks cannot cause a wrong step after the transient if
  `D + 3Q < |O_{k−1}|`, where `D` is the gap at the merge and `|O_{k−1}|` is the spacing of the
  ghost ladder.
- *Why:* a receding emitter's far reading is at most its first ghost plus `Q`, while the receiver's
  far reading after its first ghost vanishes is at least the second rung.
- *Consequence:* a time induction then excludes every wrong step after the transient, so there are
  no chains, and a fixed `v₀` would follow.
- *Values:* Lake's `c = 1` violates the condition (`D ≈ 1.5 |O|`). `c ≈ 0.5` satisfies it with margin
  `≈ 0.25 |O|` for `v ≳ 12`, and keeps slow decoding (growth exponent `≈ 1.058` per level at `n = 6`).
- *Unchecked:* both the claim and a numerical test for late wrong moves.

**Numerics at `v ≥ 11`** (`n = 6`, pattern alone). No leak that lands on the deciding side changes a
decision: none land at `v = 11` (`l = 5, 6`); at `v = 20`, `l = 6`, 8 land and change nothing. For
`v ≥ 11`, every move opposite to the `v = ∞` rule happens within `0.41 · d / v` steps of a
neighbourhood change (matching-growth), i.e. pure retardation. So the fixed-`v₀` statement is very
likely true.

**Time-induction sketch for the `c < 1` candidate** (paper; not checked). Fix a merge of level `k`
with facing ends `x < y`, gap `D` and lookback `Q = ⌈(D+1)/(v−1)⌉ + 1`. Let `P₁ < P₂` be the first
two rungs of each end's ghost ladder, so that `P₂ − P₁ = |O_{k−1}|`. Let `t_e` be the first step at
which `P₁` is invisible to both ends, i.e. `t_e − t_d ≥ P₁ / v + 1`.
1. *Transient* (`t < t_e`): each end moves by at most one site per step. When it recedes, its far
   reading is at most `P₁ + Q`: it hits the approaching world-line that annihilates at `P₁`
   (`Mp/Mm_pos_le_of_track`).
2. *Induction claim:* for `t ≥ t_e`, neither end recedes at step `t`. Suppose `t` is the first
   counterexample, say at `x`. Its far reading is at least `P₂ − Q`, by the clear ray up to the
   second rung (`Mp_eq_zero_or_lt_of_ray`). Its near reading is either genuine, hence at most `D + Q`
   (`Mm_le_of_lip`), or leaked from a receding step `e` of `y` with `e ≥ t − Q`. By minimality of
   `t`, that step lies in the transient. So the leaked value is at most `D + Q + (P₁ + Q)`
   (`Mm_le_of_leak_bound` with `F = P₁ + Q`).
3. *Conclusion:* if `D + 3Q < P₂ − P₁` (with slack for the retardation `Q` on the far side), both
   bounds are below the far reading, so `x` approaches, a contradiction. Hence both ends approach
   from `t_e` on: `LakeFin.Turn.merge_turn` with `t₁ = t_e` and `F = P₁ + Q`, and the claim
   discharges its hypothesis `hF` on `[t_e, T₁]`.
4. *Cost per merge:* the transient only, `O(P₁ / v) = O(|O_{k−1}| / v)` steps. Summed over levels
   this is `O(|O_l| / v)`, so `v₀` is fixed by the margin `|O_{k−1}| − D` relative to `|O_{k−1}| / v`.
