# The turn of two facing ends at finite speed

**Status: a lemma proved in Lean (`FTQCLean/FT/LocalDecoder/Lake/FiniteVTurn.lean`), an obstruction found
numerically, and the reason it arises. This is part of the finite-`v` collapse of Lake's
Gerrymandered pattern (`docs/research/lake/lake_finite_v_collapse.md`).**

## Setting

E. Lake, arXiv:2506.03266v4, Definition 3.1, at speed `v`:
- Two world-lines `X < Y` of anyons face each other at gap `D`.
- Their far readings (`m⁺` at `X`, `m⁻` at `Y`) are larger than `D` plus the retardation.
- Nothing lies between them.

The question is whether, after the transient of a merge, both ends move towards each other from
some time `T*` on.

## Proved: after a quiet window both ends approach

`LakeFin.Turn.approach`:
- **Hypotheses.** For `R` steps before `T₀` neither end moved away from the other. From `T₀` to `T₁`
  the gap satisfies `D + R ≤ (R + 1) v`, and each far reading is `0` or larger than `D + R`.
- **Conclusion.** Both ends approach at every step from `T₀` to `T₁`.
- **Why.** Each end's near ray hits the other's world-line (`LakeFin.Mm_pos_le_of_track`), so the
  near reading is at most `D + R`.

## Obstruction: a leak resonance locks the gap at `v + 1`

An end can move away (recede) only if its near reading is not the retarded distance. With large
far readings this means a *leak* (`LakeFin.Mm_continue`, `LakeFin.Leak`): the ray jumped over the
other end at the step boundary at which the other end receded.

Suppose the recessions alternate and each is caused by a leak of the previous one. Let `δ_k` be
the delays between successive recessions. The two leak equations
`Y(t₂) - X(t₁) = δ₁ v` and `Y(t₂) - X(t₃) = δ₂ v` give:
- the gap `D = δ (v - 1) + 2` at each recession;
- `δ_{k+1} (v + 1) = δ_k (v - 1) + 2`.

So `δ → 1`, and the gap locks at `v + 1`. In the locked state one end recedes and the other
approaches at every step, and the gap never closes.

**Numerics** (`lake_finite_v_turn/lock.py`, `lock2.py`). Four anyons `a < X < Y < b`, with
`|X - a| = |b - Y| = s` and random stale message states near the pair:

| `v` | gap locked at | lock lasted (`s ∈ [3D, 5D]`) |
|---|---|---|
| 3 | 4 | ≥ 10 steps |
| 6 | 7 | ≥ 20 steps |
| 11 | 12 | ≥ 50 steps |

With `s = 40 D` the lock died after 4–5 steps. During the lock the far readings are genuine
(`≈ s ≥ 2.5 D`). So hypotheses on positions and far readings alone do not imply the turn. The
lemma needs control of the message history, and the quiet window above is the simplest such
control.

**From trivial messages** (`lake_finite_v_turn/turn.py`): the toy model has merge debris in the gap
and `T₀` = debris cleared `+ (2D + 2)/(v - 1) + 2`. In 1200 trials at `v = 3, 6, 11, 20` there was
no wrong step after `T₀`. This agrees with the pattern numerics of the collapse note, where no
near-side leaks occur at `v = 20, 30`.

## Open

- Show that the pattern's transitions provide a quiet window, or that the resonance is never
  seeded from a trivial start.
- Neither is proved.

## Is a lock reachable from trivial messages?

**Line, finite error sets, trivial start** (scripts `exh.py`, `rnd.py`):
- *Exhaustive search*: all error sets of width `w ≤ 12` at `v = 2, 3, 4, 6, 11`. Every set
  decodes within `w` steps. The slowest is the full run.
- *Random search*: 4000 sets per `v`, at `v = 2, 3, 6, 11`. The sets are i.i.d. of width
  16–64; runs separated by gaps `v, v + 1, v + 2, 2v + 1`; and two runs with debris in a gap. The
  largest ratio `T / w` was `1.0, 0.82, 0.65, 0.59`. No set failed to terminate.
- *Conclusion*: no lock or cycle is reachable from trivial messages in this search.

**Ring `ℤ_N`, all error sets, trivial start, `m_max = N`** (`ring.py`, `ringcls.py`, exact cycle
detection). At `N = 14` there are cycles. Every one of them is a symmetric tie:
- two anyons at cyclic distance `N / 2` that never move (994 sets at `v = 3`);
- two anyons at cyclic distance `N / 2` rotating together, with period 7 at `v = 3` (84 sets);
- the alternating set, in which every site is an anyon (2 sets).

The same happens at `v = ∞` (`ringinf.py`, `LakeRing.step`): never-decoded sets exist at
`N = 12, 14` (636 and 1976 sets) and none at `N = 11, 13, 15`. The cause is the no-move rule on a
tie, combined with a ring of even length. These events have probability exponentially small in
`N`. Still, they make `T_dec` infinite on an event of positive probability for every even `N`.
They also make any statement that quantifies over stopping times decoding every error set
vacuous. `LakeRing.exists_log_rpow_le_mean_time_cap` (`FT/LocalDecoder/Lake/RingMeanCap.lean`) states the ring
bound for decoding times capped at `N`, so it holds non-vacuously for every `N`.

## Where finite `v` deviates in the pattern, and how the deviation depends on `v`

Setting: the isolated pattern, `n = 6`, trivial start (`lake_finite_v_turn/gaps.py`, `birth2.py`,
`wrongmoves.py`, `wrongage.py`).

- **Gaps.** No gap between runs is born after `t = 0`. Every recession at a gap end happens while
  the end's other neighbour is strictly nearer, so it is the correct `v = ∞` move. The "turn of
  facing ends" is therefore not a transient after merges.
- **Deviations.** The real deviations are moves opposite to the `v = ∞` rule at the current
  positions.
- **Their age.** For each deviation, `age` is the number of steps since the anyon's left or right
  neighbour (by identity) last changed, and `d` is the distance to its `v = ∞` target. The table
  gives the number of deviations and `max (age + 1) / (d / v)`:

| `l` | `v = 3` | `v = 6` | `v = 11` | `v = 20` |
|---|---|---|---|---|
| 3 | 8 | 0 | 0 | 0 |
| 4 | 160 | 24; 0.31 | 16; 0.39 | 8; 0.36 |
| 5 | — | 544; **1.39** | 184; 0.40 | 96; 0.41 |

- **For `v ≥ 11`** every deviation happens within `0.41 d / v` steps of a neighbourhood change,
  before a message from the new target can have arrived. It is pure retardation, with no leak.
- **At `v = 6`, `l = 5`** some deviations happen later (ratio `1.39`). Those are leaks, so the
  argument below needs `v ≥ v₀`, with `v₀ ≤ 11` on this evidence.

**Proved** (`FiniteVTurn.lean`):
- `moveRF_of_margin` and `moveLF_of_margin`. The anyon makes the `v = ∞` move if the near
  neighbour did not move away over the ray window and the far side was clear within
  `K > D + j` over its own window.
- `Mm_le_of_receding`. A receding near neighbour is read at most at its current distance unless
  the ray leaks (`LakeFin.Leak.leak_of_misses`).

**Open.** A receding near neighbour that leaks. The leaked value is
`(q + 1) v` plus the neighbour's own far reading at emission. A wrong decision needs that value to
exceed the anyon's far reading. Bounding this needs the far readings along the pattern's phase
structure, which is cubic-barrier's induction.

## The turn after a merge (configuration from cubic-barrier)

**The merge (phase `k - 1 → k`).**
- The inner pairs of a level-`k` group annihilate at `a_k`.
- The turning ends are `x = hi_{5g+4}` and `y = lo_{5(g+1)}`, across the old outer gap.
- During phase `k - 1` both receded from each other, legitimately. Their ghosts (the annihilation
  points) lie on their **far** sides.
- So after `a_k` both keep receding towards the ghosts until the ghosts become invisible. A ghost
  at distance `d` from `x` is invisible to `x`'s ray once `t > a_k + d / v` (clear back-cone,
  `LakeFin.Mp_eq_zero_or_lt`).

**What is now proved** (`FiniteVTurn.lean`):
- `moveRF_of_noLeak`: once `x`'s far side is clear within `K > D + Q`, `x` moves towards `y` unless
  its ray leaks through `y`. This holds whatever `y` does.
- `dvd_of_leak_receding`: while `y` recedes at unit speed, a leak needs `v + 1 ∣ D`.
- `not_dvd_both`: under mutual recession `D` grows by `2` per step, so two consecutive steps cannot
  both leak when `v ≥ 2`.

**Plan for the turn.**
- Let `t₁` be the first step after both ghosts are invisible to the respective ends, with clear far
  sides.
- At `t₁` or `t₁ + 1` neither end leaks, so both move towards each other.
- From then on, a leak needs a recession inside the lookback window `Q ≈ D / (v - 1)`. The only such
  recessions are the ones before the turn.
- This is the remaining step. It bounds how long the pre-turn recessions stay visible as leaks. It
  is where the ping-pong analysis of the first section applies, and where `v ≥ v₀` enters.

**Bounded leaks** (`Mm_le_of_leak_bound`, `moveRF_of_leak_bound`). A leaked reading equals the
distance to the emitter's position at the emission step plus the emitter's far reading there.

Suppose:
- in the window, the far readings that `y` emitted at its receding steps are nonzero and at most
  `F`;
- nothing lies between the two ends;
- `x`'s far side is clear beyond `D + Q + F`.

Then `x` approaches at every step of the window, leak or no leak. No arithmetic on the leak
equations is needed.

**Applied to the merge.** Before the turn, `y` recedes towards its ghost, so its far reading is the
retarded distance to its ghost, about `d_g + Q`. After the turn `y` does not recede, so it emits no
leaks. The post-turn leaks therefore carry `F ≈ d_g + Q`. The condition becomes
`x`'s far side clear beyond `D + 2Q + d_g`, where `d_g` is the ghost distance.

**Margins in the pattern.** From cubic-barrier's configuration, `D ≈ g_k`, `d_g ≈ s_{k-1} +
g_{k-1}/2`, and the far partner is at `≈ s_k ≈ 3 g_k`. With `Q ≈ D / (v - 1)`, the condition
`g_k (1 + 2/(v - 1)) + d_g < s_k` holds with room to spare for `v ≥ 3`, if `d_g < g_k`.

**Not proved:** that the pattern supplies these readings and clear sides. That is cubic-barrier's
induction.

## Counting wrong steps after the turn (towards `merge_turn_chain`†)

The ghost ladder makes `merge_turn`'s single bound `F` too coarse. The ladder is in
`lake_finite_v_collapse.md`, "Geometry at a merge": `D ≈ 1.5N`, far-side ghosts at
`(i - 1/4) N`. A leak adds about `D`, more than one rung, so values alone allow a chain to climb.
The level accounting pays per wrong step: each wrong step costs a delay of 1.

**Proved:**
- `leak_of_not_moveRF`: every wrong step after `t₁` is a leak of a recession of the other end
  within the lookback `Q`.
- `link_unique`: each recession feeds at most one reading (`v ≥ 2`).
- `Leak.chain_length_le`: for a single ping-pong chain, in which the other end approaches between
  links, the delays obey `u_{k+1} (v + 1) = u_k (v - 1)`. So the chain has at most
  `log u₁ / log ((v + 1) / 2)` links unless `u₁ = 0`, which is the lock at gap `v + 1`.

**Open:**
1. *Seeds.* Each recession before `t₁` inside the lookback can seed a chain, and there can be up
   to `Q ≈ D / v` of them. I expect `O(1)` of them to actually leak, by the exact-equation and
   `not_dvd_both` arguments, but this is not proved.
2. *Interleaving.* With `r` other wrong steps of the emitter between two links, the recursion
   becomes `δ' (v + 1) = δ (v - 1) + 2 + 2r`. This needs a potential argument rather than a
   recursion per chain.
3. *Extracting the recursion.* Deriving the per-link recursion from `Leak.leak_identity` on
   consecutive links.

## The accounting, and the fallback statement

These are the conclusions agreed with cubic-barrier.

**Cost of a wrong step.** A wrong step (an end moving away instead of approaching) costs `O(1)`:
the gap closes by 2 sites less, a delay of one step. The quantity to bound is the number `W` of
wrong steps per merge at level `k`. At fixed `v` the budget is one of:
- `O(1)` leaked seeds per end, so `W = O(k)` per level and `O(l²)` in total;
- `W ≤ C D / v` with `C` independent of `k`.

**What the leak arithmetic gives.** This is on paper; the pieces marked are in Lean.
- *Seeds.* Seeds are recessions in the transient before the turn. While the reader approaches and
  the emitter's past recession had unit speed, the leak equation becomes
  `e (v + 1) = w (v + 1) + C - 2 r_X(w)`, where `r_X` counts the reader's wrong steps. So seeds
  leak in lockstep runs, and each leaked seed causes a wrong step that breaks the congruence. The
  congruence returns only after about `(v + 1) / 2` more wrong steps. Hence
  `S ≤ 1 + W / ((v + 1) / 2)` per end.
- *Chains.* `W ≤ S m` with `m ≤ 1 + log_{(v+1)/2} (D / v)` (`LakeFin.Leak.chain_length_le`).
- *Together.* The bound closes only if `m < (v + 1) / 2` up to constants, that is
  `v ≳ log (6^k) / log v`.

**Fallback statement**, if the asymmetric route below fails. The finite-`v` collapse, and with it
the lower bound on the decoding time, would hold for speeds `v ≥ c · l / log l` that grow slowly
with the level `l ≈ log_6 log N`, i.e. `v` of order `log log N / log log log N`. That is weaker
than the target and does **not** refute Conjecture 1 at any fixed finite `v`. It is not proved:
the per-link recursion and the seed count above are not yet formalised.

**Values do not stop chains.** A leaked value is `D` plus the emitter's far reading, so it climbs
by about `D` per link. That is more than the spacing `N` of the ghost ladder (`D ≈ 1.5 N`).

**A worry at `v = 11`.** There `(v + 1) / 2 = 6 = n`, so the pattern's natural distances are the
`u₁` that allow long chains. cubic-barrier's numerics show no landed leak at `v = 11` (`l = 5, 6`),
but this is not proved.

**Next (approved).** An asymmetric pattern in which the facing ends never recede before the turn.
Then `LakeFin.Turn.approach` applies from the merge on, with no leaks at all. The numerics come
first:
- the slow growth at `v = ∞`;
- that no end recedes before the turn at `v = 3, 6, 11` for `l = 4..7`.

## Asymmetric-pattern screening (v = ∞)

Scripts: `lake_finite_v_turn/fam.py`, `varB.py`, `gapsz.py`. A *gap recession* is a step at which an
anyon whose side toward its neighbour is error-free moves away from that neighbour. At finite v
these steps are the leak seeds.

- **Shrinking the outer gaps** (S(O) = O^{n−1} 0^{⌊c|O|⌉}, with c = 1 Lake's pattern): smaller c
  delays the first recession by one level, but recessions still grow geometrically with the
  level, and the exponent log(T-growth)/log(n−1) falls toward 1. At n = 6 it is 1.113, 1.058 and
  1.024 for c = 1, 0.5 and 0.2.
- **Reflecting copies** (alternate, last copy, palindromic): the exponent is unchanged
  (1.113 at n = 6, 1.161 at n = 5). The recession counts change by at most about 30%.
  Centring the gaps destroys the slow growth.
- **Structure** (n = 6, c = 1): at level j ≥ 4 there are exactly 8 recessing anyons per
  sub-pattern. Each recedes in lock step with its partner: the gap grows by 2 per step, for
  ≈ 0.13·d steps starting from gap d ≈ 6^j/30 (d = 43 at l = 4, 259 at l = 5).

Conclusion: pre-turn recession of facing ends is intrinsic to the Gerrymandered mechanism at
v = ∞. A recession lasts a constant fraction (≈ 0.13) of the gap, so it lies inside one light
crossing exactly when v ≳ 8. No variant tried meets the criterion "facing ends never recede
before the turn". The fallback statement above (v ≳ k/log v) stands.

## Late wrong moves on the c-family (script `lake_finite_v_turn/late.py`)

This checks cubic-barrier's criterion (gap at the merge + 3Q < ladder spacing) on the family
S(O) = O^{n−1} 0^{⌊c|O|⌉} at n = 6.

- A *wrong move* is a move opposite to the v = ∞ rule.
- Its *ratio* is (age+1)/(dist/v), where age is the time since the anyon's neighbour pair last
  changed and dist is the distance to the nearer neighbour.
- A wrong move is *late* if its ratio exceeds 3.

**v = ∞ exponent** log₅(T_{l+1}/T_l), at l = 3..6:

| c | exponent |
|---|---|
| 0.5 | 1.056, 1.058, 1.059 |
| 0.6 | 1.068, 1.070, 1.070 |
| 0.7 | 1.079, 1.081, 1.081 |
| 1.0 | 1.113 |

**Max ratio over all wrong moves** at l = 4, 5, 6:

| c | v = 3 | v = 6 | v = 11 | v = 12 | v = 20 |
|---|---|---|---|---|---|
| 0.5 | 2.06, 2.06, 2.55 | 0.80, 0.80, 0.80 | 0.50, 0.83, 0.85 | 0.55, 0.83, 0.86 | 0, 0.67, 0.71 |
| 0.6 | 1.11, 1.11, 1.11 | 0.62 (all) | 0.67 (all) | 0.73 (all) | 0.74, 0.74, 0.93 |
| 0.7 | 0.49, 1.06, 1.06 | 0.56 (all) | 0.56 (all) | 0.62 (all) | 0.54, 0.62, 0.62 |
| 1.0 | 1.47 (all) | 0.31, 1.39, 1.39 | 0.39, 0.40, 0.40 | not run | not run |

There are **no late wrong moves in any case**, Lake's c = 1 included. Every wrong move happens
within 2.6 light crossings of a neighbourhood change. Apart from c = 0.5 at v = 3 (2.06 → 2.55 at
l = 6), the max ratio does not grow with l.

**Decoding time** at v ≥ 6 equals the v = ∞ decoding time in every case run, for example
13379 / 14507 / 15291 / 18663 at l = 6 for c = 0.5 / 0.6 / 0.7 / 1. At v = 3 the run lags by
≤ 1%.

Numerically, then, the ladder is not climbed up to l = 6, even at c = 1. The leak seeds exist but
die within one light-crossing window. This supports (a), "O(1) leaked seeds per end, no chains".
It is not a proof. Level l = 7 is too costly here (≳ 1 h per run); only c = 0.5, v = 12 was
attempted.

## L2: localization by hierarchical decoupling (cubic-barrier, paper)

The decomposition of the Lean work is L1–L4: L1 and L3 to matching-growth, L2 and L4 to
cubic-barrier. The worry in L2 was that groups merge at different times, so the configuration is
never globally synchronized. Exact decoupling removes that worry. `LakeFin.decoupleMin`
(`FiniteVDecoupleMin.lean`) states that `run v (P ∪ G) = run v P ∪ run v G` up to time `T + 1`,
provided:
- the two isolated runs stay `Apart`, and
- for each piece, at every anyon `x` of its isolated run, the other piece's history stays off the
  backward rays of `x` within `minNZ` of `x`'s own messages (`DomOKMin`).

**Statement L2 (hierarchical decoupling).**
- Notation:
  - `O_k` is the level-`k` block of the `c`-pattern.
  - `R_k(t) := run v O_k t` is its isolated run from trivial messages; translates are written
    `R_k(t) + p`.
  - Write `O_{k+1} = ⋃_{i < n−1} (O_k + i N_k)`, where `N_k = |O_k|` is the block length.
- Define the **decoupling window** `T_k` as the largest `T` such that, for all `t ≤ T`:
  - (a) the `n − 1` translated copies `R_k(t) + i N_k` are pairwise `Apart`;
  - (b) at every anyon `x` of `R_k(t)` (equivalently of each copy), the other copies' anyon
    histories avoid `x`'s backward rays within `minNZ(m⁺_x, m⁻_x)` of its isolated messages at
    step `t + 1`;
  - (c) `x` receives some message.
- **Conclusion.** For `t ≤ T_k + 1`, `R_{k+1}(t) = ⋃_i (R_k(t) + i N_k)` *exactly*. The same holds
  for the whole pattern at the top level, with `run v (patc l) t` in place of `R_{k+1}(t)`.

**Consequences.**
- *No asynchrony.* All copies of `O_k` evolve as exact translates of one object `R_k` until `T_k`.
  So the only finite-`v` analysis is of the single run `R_{k+1}` after `T_k`, which starts from `n−1`
  identical copies of the state `R_k(T_k)`, and of its history (ghosts included).
- *Offsets do not accumulate across copies.* The per-level error `w_k` is the deviation of
  `R_k`'s own trajectory from `v = ∞`. The recursion `w_{k+1} ≤ w_k + C N_k / v` comes from the
  transitions inside `R_{k+1}` (L3) and the clean phases (L2 certificates), as before.
- *Ordering requirement (margin).* `T_k` must come after the time `A_k` (shifted by `w_k`) at which
  `R_k` has become a single pair, so that the level-`(k+1)` merge starts from pairs. On paper
  (`v = ∞`):
  - while `R_k` is unmerged, its outer ends have `minNZ ≤` their current near distance `≤ s_{k−1}`
    (own partner or a closer ghost);
  - the nearest anyon of a neighbouring copy is at distance at least the inter-copy gap
    (`c N_{k−1} + a + c` offsets), and growing;
  - so (b) needs `s_{k−1}(1 + 1/(v−1)) + slack <` that gap. This is the analogue of `G/s > 1` and
    must be checked for `c ≈ 0.5`. Matching-growth's L1 margins should export it.
- *Hypothesis (c).* It holds from step 1 on, since every anyon has a neighbour within `v ≥ 5` at
  `t = 0`. After that, `minNZ` is defined because both runs keep partners.

**Lean shape (L2).**
- A theorem `block_decouple`†, from `decoupleMin`, by induction over the `n − 2` binary splits
  `O_{k+1} = (first copies) ∪ (last copy)`. Each split uses (a)–(c) for that pair of unions.
- Estimate ≈ 250 lines; ×1.5 ≈ 400. The certificates for (b) come from the L2 per-object analysis.

**Interfaces (i)–(iii), proposal.**
- **(i) L1 exports**, for the `c`-pattern at `v = ∞`:
  - `N_k`;
  - the run ends `lo_m(k, s)`, `hi_m(k, s)` for `s ≤ τ_k` (as `slo`/`shi`);
  - the gaps `g_k`, `G_k` and the spans `s_k`;
  - the ladder positions `P_i(k)`;
  - the margins as inequalities with explicit constants:
    - `s/g`, `G/s`;
    - the criterion `D + 3Q < N_{k−1}`;
    - the inter-copy gap versus `s_{k−1}` for (b).
- **(ii) L3** (`merge_turn` instantiated), stated for an abstract facing pair:
  - inputs: tracks `X, Y`; `D`; the ghost ladder `P₁ < P₂` on each far side (as clear-ray
    distances after the ghost-visibility times); `F = P₁ + Q`;
  - output: approach from `t₁ = t_d + ⌈(P₂ + Q)/v⌉ + 1`, and displacement `≤ t₁ − t_d`.
- **(iii) L2/L4** use only (i), (ii), `decoupleMin`, and the FiniteVRetard and FiniteVTurn
  certificates.

**What L4 then proves.** By induction on `k`: `R_k` reaches a single pair at time `A_k + δ_k`,
within `w_k` of `{a_k, N_k − c_k}`, and the history up to then is clean except in the transition
windows. At the top level this gives the hypotheses of the `c`-family `pattern_slow_of_perturb`.

**Final statement.**
- The deterministic statement is what L1–L4 give.
- `E[min(T_dec, N)] ≥ (log N)^{1+κ}` under independent background noise additionally needs the
  robustness step: the background as extra ghost sources with `T_bg`, `D − T_bg` clearances, via
  `decoupleMin` between the pattern and the background islands.
- That step is not covered by this plan. It should be stated as a separate open item until a paper
  proof exists.

## Paper attempt: cubic-barrier's criterion on the c-family (negative)

Scripts: `lake_finite_v_turn/runsev.py` (runs and gaps over time at v = ∞), `turns.py` (for
every end that recedes and then turns: the facing gap D, the far-neighbour distance F1 while
receding, and F2 at the turn).

**What makes the c-family slow.** At v = ∞ the pattern *coalesces*. For n = 6, c = 0.5, l = 5
(length 5473):

| t | runs | spans | gaps |
|---|---|---|---|
| 0 | 625 | 5 | 1, 4, 20, 110 |
| 1 | 125 | 29–31 | 2, 22, 112 |
| 2 | 25 | 159–161 | 20, 114 |
| 12 | 5 | 881–901 | 94 |
| 59 | 1 | 4747 | — |

The run counts change only at these times. After t = 59 a single pair at distance 4747 decodes
by t = 2433. Lake's c = 1 pattern behaves the same way, with T ≈ 0.4·n^l. The growth exponent is
log(n−1+c)/log(n−1).

So the finite-v target can be weakened. It is enough to show that some error edge is at distance
≥ ε·|O_l| from every anyon at some time; `LocalRule.anyons_ne_empty_of_far` (FiniteVGerry) then
gives the lower bound. Exact tracking of the v = ∞ run is not needed.

**The criterion fails in this geometry.** The turning ends and their ghost ladders at v = ∞:

| c | l | D | F1 | F2 | rung spacing (≈ F2/5) | D / spacing |
|---|---|---|---|---|---|---|
| 0.5 | 5 | 114 | 29 | 159 | 33 | 3.5 |
| 0.5 | 6 | 632 | 159 | 881 | ≈ 180 | 3.5 |
| 0.6 | 6 | 807 | 163 | 917 | ≈ 180 | 4.5 |
| 0.3 | 5 | 68 | 29 | 155 | 33 | 2.1 |

An end faces a tail gap D. It recedes while its run's span is below D and turns when the run
merges into one whose span exceeds D. The rungs are the merge points, spaced by the previous span
plus the inner gap. Recession means D > previous span, so D + 3Q < P₂ − P₁ needs D inside the
narrow window (s_prev, s_prev + g_prev − 3Q). In the c-family D lies several rungs out. At finite
v, every rung below D keeps the end receding while it is visible: this is the transient of length
≈ D/v. After that, a leak from the receding partner carries up to D + (a rung < D). This exceeds
the next rung beyond D, so first-generation leaks can cause wrong steps. The time induction of
lake_finite_v_collapse.md does not close. **No paper proof results**, and the accounting fallback
(v ≳ k/log v) stands.

Numerically these leak-caused wrong steps do occur, but all within ~2.5 light crossings
(previous section); no chain extends beyond. Two routes remain, neither checked:

1. *A tuned pattern* whose tail gaps sit inside the window (s_prev, s_prev + g_prev − 3Q) at
   every level. This needs inner gaps g_prev of order the margin, and tail gaps ≈ s_prev + g_prev/2.
   A numerical search over (copies, inner-gap ratio, tail ratio) would decide whether such a
   family also coalesces and keeps exponent > 1.
2. *Coalescence without counting.* Show only that each gap eventually closes and spans never
   shrink by more than a fixed fraction. The number of wrong steps per gap then needs to be
   O(gap/v) rather than O(1). This is weaker than (a), but it still requires excluding
   arbitrarily long leak chains, which is the open core.

## Open lemma: no late wrong move (status after the paper attempt)

**Lemma (open).** Fix the isolated pattern (Lake's `c = 1`, or the `c`-family) and `v ≥ v₀`.
Then every move of the finite-`v` run opposite to the `v = ∞` rule at the current positions happens
within `C · dist / v` steps of the moving anyon's last neighbourhood change. Here `dist` is the
distance to its `v = ∞` target, and `C` is independent of `l`. Equivalently: after the transient
of a merge, no recession is caused by a leak.

**Evidence** (previous sections). There are no late wrong moves (ratio > 3) anywhere:
- `n = 6`, `l = 4..6`, `c ∈ {0.5, 0.6, 0.7}` at `v ∈ {3, 6, 11, 12, 20}`, and `c = 1` at
  `v ∈ {3, 6, 11}`;
- the maximal ratio does not grow with `l`: 0.4–1.5 for `v ≥ 6`, and at most 2.55 at
  `c = 0.5, v = 3`;
- for `v ≥ 6` the decoding time equals the `v = ∞` time exactly.

**Why the paper proofs fail.**
- *Value bounds.* A leak carries the distance plus the emitter's far reading, which is a rung below
  `D`. That can exceed the receiver's next rung beyond `D`.
- *The time induction* closes only if `D + 3Q < P₂ − P₁`, and the `c`-family has `D` at 2–4.5
  rungs.
- *Clear-ray refinement (verdict: does not help).* The leak's continued ray reaches the emitter's
  ghost earlier in time than the emitter's own ray did, so the ghost is at least as visible to it.
  The clear stretch on the emitter's far side is exactly the stretch the leak already crosses, so a
  clear ray adds no constraint. Symmetric clearing is borderline: a leak arriving at time `τ` after
  the merge has value `≥ vτ`, while the receiver's far reading is `≤ vτ +` one rung spacing.
- *Arithmetic* (chain length and seed congruence) gives the lemma only for `v ≳ k / log v`.

**What would settle it.**
- A pattern with `D` inside the window at every level: matching-growth's search.
- Or an argument that uses the exact resonance structure *together with* the geometry: leaks need
  `Y(t−q) = X(t) + (q+1)v + 1` at a receding step. In the pattern, emitter and receiver are
  translates of each other's environment, shifted by one block. That might pin the resonance
  times.

## Route (a): a window family (numerics; scripts in `docs/research/lake/lake_window/`)

This searches for a pattern whose turning ends satisfy the criterion. For each turning end x, let
R_i < D < R_{i+1} be the two ghost rungs around the gap D at its turn, i.e. the distances to the
far-side sources whose stale signals x reads after the merge: every other far-side anyon, just
before the merge. The criterion asks for **μ = (R_{i+1} − R_i − D)/D > 3Q/D ≈ 3/(v−1)**.
`win2.py` computes μ at v = ∞. This corrects the previous section's reading of the c-family:
there only the rungs adjacent to D matter, and they give μ < 0.

**Family.** Two copies per level (m = 2) and level-dependent gaps:
O_0 = 1^b, O_{j+1} = O_j 0^{G_j} O_j, with G_j = round(α_{j mod 2}·|O_j|). This is palindromic, so
facing ends are mirror images. A constant α always gives μ < 0 (α ∈ [0.1, 0.3] tried); the scan
is in `grid.py`. Alternating ratios work:

| (α_even, α_odd), b = 3 | μ (all levels with turns) | growth exponent per level |
|---|---|---|
| (0.20, 0.02) | 0.765 | 1.074 |
| (0.26, 0.02) | 0.346 | 1.093 |
| **(0.26, 0.08)** | **0.423** | **1.116** |
| (0.29, 0.08) | 0.276 | 1.124 |
| (0.32, 0.11) | 0.147 | 1.144 |

Here exponent = log(T growth over 2 levels)/(2 log 2). The criterion trades margin against slow
growth.

**(0.26, 0.08) in detail** (`deep.py`):
- **Margin:** μ = 0.423 exactly at every level from l = 5 to l = 11. The turning gaps are
  D = 26, 121, 563, 2634, growing ×4.66 every two levels, and the structure is self-similar.
- **Decoding:** the pattern coalesces fully, T = |O_l|/2. T grows by 2.08 and then 2.26 per
  level: exponent 1.116, comparable to Lake's n = 6 pattern (1.113).
- **Weight:** 3·2^l.

**Finite v** (`late_win.py`, late = ratio > 3), l = 7..10, v ∈ {3, 6, 11, 12, 20}: **no late
wrong moves**. The max ratio is flat in l (1.71 at v = 3; 0.52–0.63 at v = 6, 11, 12; 1.27 at
v = 20). **Decoding time equals the v = ∞ time exactly at every v, including v = 3.**

**For a proof** (not done):
1. The criterion with μ = 0.423 closes for 3Q < 0.42 D, i.e. v ≳ 9 for large D. Small D (≤ v)
   are read exactly.
2. Decisions away from turns still need margins under retardation. At v = ∞ the smallest relative
   gap |d_l − d_r|/min(d_l, d_r) over decisions with both distances ≥ 10 is 0.079 (`ties.py`,
   l = 9). It occurs at t = 4, i.e. in the start-up phase, where finite-v messages have not
   arrived yet. The start-up has to be handled separately.
3. The v = ∞ analysis of this family (the coalescence schedule, spans and rungs per level) has to
   be done from scratch. It is not Lake's pattern, so InfGerry does not apply. It is a two-copy
   recursion with T = |O_l|/2, which should be simpler than Lake's.
