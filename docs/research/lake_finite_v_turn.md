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
