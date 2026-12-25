# The turn of two facing ends at finite speed

**Status: a lemma proved in Lean (`FTQCLean/FT/Lake/FiniteVTurn.lean`), an obstruction found
numerically, and the reason it arises. This is part of the finite-`v` collapse of Lake's
Gerrymandered pattern (`docs/research/lake_finite_v_collapse.md`).**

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
vacuous. `LakeRing.exists_log_rpow_le_mean_time_cap` (`FT/Lake/RingMeanCap.lean`) states the ring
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

## Counting wrong steps after the turn (towards `merge_turn_chain`)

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
