# Erosion of an isolated island from arbitrary messages (Lake, Cor. 4.6, in 1D)

**Status: `LakeFin.ErosionV` is false for every `v ≥ 2` and all `C, C₀`. This is proved in Lean
(`LakeFin.not_erosionV`, `FTQCLean/FT/LocalDecoder/Lake/FiniteVErosionFalse.lean`).**

The gap in Lemma 1 below is real. A two-anyon island of width `v + 1` oscillates for about `2N` steps
when its initial messages have size about `2N` (see "Counterexample" at the end). So the sketch
below cannot be completed for uncapped messages. `background_decodedV` and
`iterate_eq_empty_of_islandsV'` hold only vacuously as stated.

## Setting (library definitions)

- `LakeFin.runFrom v s t` (`FiniteV.lean`): `t` steps of `stepF v` from the state `s = ⟨E, mp, mm⟩`.
  Here `E ⊆ [c, d)`, `W = d - c`, and the fields `mp, mm : ℤ → ℕ` are arbitrary.
- One step does `v` message substeps and then the feedback.
  - Substep (`substepP`): `m⁺(r) ← 1` if `r - 1` is an anyon, else `0` if `m⁺(r - 1) = 0`, else
    `m⁺(r - 1) + 1`. Mirror for `m⁻`.
  - Feedback: an anyon moves right iff `MoveRF`: `m⁻ ≠ 0 ∧ (m⁺ = 0 ∨ m⁻ < m⁺)`. Mirror for left.
- Write `Mp t r`, `Mm t r` for the fields after the `v` substeps of step `t`, i.e. after `(t+1)v`
  substeps in total.

## Genuine and stale readings

Call a value `m` of `Mp t r` or `Mm t r` **genuine** if `1 ≤ m ≤ (t+1) v`, and **stale** otherwise
(`m = 0` or `m > (t+1) v`).

**(G)** `Mp t r` is genuine iff the backward ray from `r` hits an anyon within `(t+1)v` substeps, and
then it is the distance of the first hit. Otherwise it equals `0` or `m₀(r - (t+1)v) + (t+1)v`, which
is stale. This is `msgPi_of_hit` / `msgPi_of_no_hit`, with arbitrary initial field `m₀`.

**(D) Decisions.** Let an anyon have a genuine reading on at least one side. Then its move is the same
as with trivial initial messages, given the same readings on its genuine sides:
- one side genuine, the other stale: it moves towards the genuine side, since genuine `<` stale or the
  stale value is `0`;
- both genuine: the usual comparison.

So stale messages can change a decision only for an anyon with **no** genuine reading.

**(M) Motion.** Every anyon at `t + 1` is within distance `1` of an anyon at `t` (`LakeFin.prov`).
This does not depend on the messages. Hence at time `t` all anyons lie in `[c - t, d + t]`.

## Lemma 1 (genuine messages from `t₀ = ⌈W/(v-1)⌉` on)

**Claim.** If `t (v - 1) ≥ W`, then every anyon `x` at time `t` with an anyon `b > x` has a genuine
`Mm t x`. Mirror: an anyon `a < x` gives a genuine `Mp t x`.

**Proof.** This is the hole argument of `LakeFin.hole_mm` with "`= 0`" replaced by "stale". Suppose
`r` lies between two anyons at time `t + 1`, `a ≤ r < b`, and `Mm (t+1) r` is stale.
- No anyon of time `t + 1` lies in `r + 1 … r + v`; otherwise the value is `≤ v`, which is genuine.
- So `Mm (t+1) r` is `0` or `Mm t (r+v) + v`, and in both cases `Mm t (r+v)` is stale.
- The flanking anyons persist to time `t` on both sides of `r + v`. This uses `prov` exactly as in
  `hole_mm`; the case `b - 1 = r + v` needs `Mm t (r+v) ≠ 0`, which a stale nonzero value satisfies.

Iterating down to time `0` puts `r + (t+1)v` between two anyons of `E ⊆ [c, d)`, so
`r + (t+1)v < d`. By (M), `r ≥ a ≥ c - (t+1)`. Hence `c - (t+1) + (t+1)v < d`, that is
`(t+1)(v-1) < W`, a contradiction. ∎

The only change from the trivial case is `r ≥ c - t` (from (M)) in place of `r ≥ c`. That is why the
threshold time is `W/(v-1)` and not `W/v`.

## The gap in Lemma 1

In `hole_mm` the right neighbour `b` of the hole may have come from `b - 1 = r + v`, moving right.
With trivial messages that needs `Mm t (r+v) ≠ 0`, which contradicts the hole. With stale messages a
nonzero stale `Mm t (r+v)` allows the move, provided `Mp t (r+v)` is stale as well. Then the anyon
at `r + v` had **no genuine reading on either side**, the chain loses its right flank, and the trace
stops at time `t` without a contradiction.

Such anyons exist: their rays leak past a receding neighbour (`LakeFin.Leak`, the ping-pong lock of
`lake_finite_v_turn.md`). So Lemma 1 as stated is **not proved**. To close the gap one must show that
anyons with no genuine reading cannot persist past `t₀` near the island's interior. That is
presumably where the leak machinery of `FiniteVLeak` and `FiniteVTurn` is needed, together with an
argument that a lock cannot outlast the stale messages that seeded it. The numerics show locks that
die out, but this is not proved.

What remains valid: (G), (D) and (M), Lemma 2 given Lemma 1, and the theorem given Lemma 1. So
Lemma 1 is the whole difficulty.

## Lemma 2 (the fronts)

**Claim.** For `v ≥ 2` let `f(t) = c - t` for `t ≤ t₀` and `f(t) = c - t₀ + (t - t₀)` for `t ≥ t₀`.
Then for every `t`:
1. every anyon at time `t` lies at `≥ f(t)`;
2. every stored `m⁺` at a site `r` with `r + v ≤ f(t) + 1` is stale (at the start of step `t`, i.e.
   `0` or `> t v`).

The mirror holds on the right with `g(t) = d + t` for `t ≤ t₀` and `g(t) = d + t₀ - (t - t₀)` after.

**Proof.** Induction on `t`.

*Phase 1 (`t ≤ t₀`).*
- Part 1 is (M).
- Part 2: during step `t` the substeps at a site `r ≤ f(t+1) + 1 - v` see no anyon in
  `r - v … r - 1`, because those sites are `< f(t)`. So the new value is the old value at `r - v`
  plus `v`, or `0`, and stale stays stale. This is `iterate_substepP_of_none`.
- At `t = 0` every value counts as stale, since `t v = 0`.

*Phase 2 (`t ≥ t₀`).* This is exactly `LakeFin.erosion_left`, with "`mp = 0`" replaced by "`mp`
stale" and `mm_ne_zero` replaced by Lemma 1. Take an anyon `x ≤ f(t)`, so `x = f(t)`.
- Its `Mp` is stale, by part 2 and the empty strip.
- Its `Mm` is genuine, by Lemma 1, since some anyon lies to its right (the number of anyons is even).
- By (D) it moves right.
- No flip creates an anyon left of `f(t) + 1`.
  - A `MoveLF` at `x + 1` would need a stale `Mp` to beat a genuine `Mm`, which is impossible.
  - Or it would need `Mm(x+1)` to be stale; Lemma 1 rules that out, because an anyon at `x + 1 ≤ f+1`
    with the anyon at `x` gone has an anyon to its right.

The case analysis of `erosion_left` carries over line by line. ∎

## Theorem (erosion from arbitrary messages)

For `v ≥ 2`, `E ⊆ [c, d)` and arbitrary `mp, mm`:
- at time `t₀ + s`, with `t₀ = ⌈W/(v-1)⌉`, every anyon lies in `[c - t₀ + s, d + t₀ - s]`;
- the error set is empty from `t₀ + s` on as soon as `2s > W + 2t₀`.

So the clearing time is `T ≤ W/2 + 2⌈W/(v-1)⌉ + 1`. During the transient the island stays inside
`[c - t₀, d + t₀]`, a window of width `W (v+1)/(v-1)` up to rounding: **Lake's buffer**.

**Consequence (given Lemma 1).** `LakeFin.ErosionV v C C₀` holds with `C = 3`, `C₀ = 3` for every `v ≥ 2`, and with
`C = 1`, `C₀ = 3` for `v ≥ 5`. With it, `background_decodedV` becomes unconditional.

## Numerics

`lake_conjecture2/finite_v_erosion.py` covers trivial messages. Random stale fields and the
lock-seeded configurations of `lake_finite_v_turn.md` (4 anyons, stale fields near the pair, `v = 3, 6,
11`) gave the following, all far inside the bound:
- `T/W ≤ 0.61`;
- no excursion outside `[c, d)`;
- no configuration failed to clear.

## Lean plan (not started)

A new module `FiniteVErosionStale.lean`, adapting `FiniteVErosion.lean` without editing it:
- `Mp, Mm` for `runFrom`;
- `Stale`†;
- `hole_mm`/`hole_mp` with stale holes and the drift bound;
- `mm_genuine`/`mp_genuine` (Lemma 1);
- the two fronts with the two-phase `f`;
- `erosion_clear_stale`†;
- the instance of `ErosionV`.

Estimate: 700–1000 lines, most of them adapted from `FiniteVErosion`. The leak and turn machinery
(`FiniteVLeak`, `FiniteVTurn`) is not needed: Lemma 1 makes every decision genuine after `t₀`, and
the fronts do the rest.

## Counterexample (proved in Lean)

Take `v ≥ 2` and `N ≥ 1`.
- **Error set:** `E = [0, v + 1)`, so the anyons are at `0` and `v + 1`.
- **Initial fields:** `m⁺₀(r) = 2N + 1 + ⌊r / v⌋`, with `m⁺₀(1) = 1`, and `m⁻₀(r) = 2N + 2 - ⌊r / v⌋`.
  Both are truncated at `0`.

The anyon positions alternate:

| time `t` | anyons | rays | move |
|---|---|---|---|
| even | `{0, v + 1}` | `0`: both stale, `m⁺ = 2N - t + τ < m⁻ = 2N + 1 - t + τ`. `v + 1`: reads `-1` at distance `v + 2` (or stale `m⁺₀(1)` at `t = 0`) | both left |
| odd | `{-1, v}` | `-1`: reads `v + 1` at distance `v + 2`. `v`: both stale, `m⁻ = 2N - t + τ < m⁺ = 2N + 1 - t + τ` | both right |

Here `τ = (t + 1) v`.
- **Moves away from the partner:** each is a leak in the sense of `LakeFin.Leak`. The ray jumps the
  partner at the step at which the partner had moved away.
- **Moves towards the partner:** each reads the partner.
- **Positions:** the pair stays inside `[-1, v + 1]`, so there is no excursion.
- **Clearing:** the error set is not empty at time `2N`.

The compared stale values `2N - t` decrease. Comparing two stale values compares `m₀` at the two
far ends of the rays, so the oscillation cannot last forever. It lasts about as long as the initial
messages are large. The simulation (`lake_erosion_stale/osc4.py`) clears at `2N + O(v)` for
`v = 2 … 20`.

**Lean.** `LakeFin.not_erosionV (hv : 2 ≤ v) (C C₀ : ℕ) : ¬ ErosionV v C C₀`.
- Proof: an induction on the history, using `runFrom_msg` and `msgPi_of_hit` / `msgPi_of_no_hit`.
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.

**Relation to Lake.** Lake's Cor. 4.6 says "let the initial pattern of messages be arbitrary".
However:
- Sec. 4 caps all messages at `m_max = ⌈log₂ L⌉`;
- the corollary is stated for the modified feedback rules (Def. 4.3).

With capped messages, the lock above lasts `O(m_max)` steps, which is not covered by `c_v W` for
small `W`. Lake's statement may still hold for the modified rules, or with `C₀` depending on
`m_max`; this is not checked.

**What a usable hypothesis could look like (not proved).**
- (a) A clearing time `C W + C₀ + C' B` for initial messages bounded by `B`. In the library's
  background argument the messages entering an island are genuine readings of the global run, of
  size up to the global time, so this bound is too weak there.
- (b) An erosion statement for messages that are consistent with some earlier history, which is
  what the light-cone restriction actually supplies.

Both need a new argument.

## Does the lock survive Lake's cap and modified rules? (numerical check)

**Rules.**
- *Modified feedback (Def. 4.3, Eq. 38).* The extra motion along `-x̂` is triggered only by moves
  along axes `a ≠ 1`, normal to `x̂`. In 1D there are none, so the rule reduces to the original
  feedback. This reading is ours; the paper does not say it.
- *Cap (Eq. 13, Sec. 4).* `m± ∈ {0, …, m_max}` with `m_max = ⌈log₂ L⌉`. The overflow rule is not
  stated in the parts read, so both natural ones are tested:
  - sat: `m + 1 > m_max ↦ m_max`;
  - `reset`: `m + 1 > m_max ↦ 0`.

**Result** (`lake_erosion_stale/capped.py`, `capped2.py`, `capped3.py`). The Lean counterexample's
fields, clipped to the cap, with `W = v + 1` fixed, clear at:

| `m_max` | 16 | 32 | 64 | 128 |
|---|---|---|---|---|
| `v = 3` (sat = `reset`) | 6 | 10 | 18 | 34 |
| `v = 6` (sat; `reset`) | 5 | 6 | 10 | 16 |

For `v = 6` the two rules agree except at `m_max = 32`, where `reset` gives 7.

So the lock survives the cap, but only for about `m_max / (v + 1)` steps. A stale value `m₀ + (t+1)v`
can stay below the cap only while `(t+1) v < m_max`. After that:
- under `reset`, every stale message has become `0`, so the field is trivial;
- under sat, stale messages read `m_max`, which never beats a genuine reading.

A short random search with hill climbing (`v = 3`, `m_max = 24`, `W = 3, 4, 6`) found nothing slower
than the clipped lock, and no configuration that never clears.

**Consequence for Lake's Cor. 4.6.** The clearing time `c_v W` has no `m_max` term. With `v = 3`,
`W = 4` gives `c_v W = 14`, but the clipped lock at `m_max = 128` clears at `34`. So for islands with
`W ≲ m_max / (c_v (v + 1))` the stated time fails. The bound found numerically is
`c_v W + O(m_max / v)`, which is `c_v W + O(log L / v)`. This is a small correction, but it is not
in the statement.

For `m_max < v + 2` the cap is below the island's own reading distance, and the runs are degenerate:
non-clearing or escaping runs occur. Such caps are excluded above.

**Not proved.** The `O(m_max / v)` bound. The step "after `m_max / v` steps the field is
effectively trivial" is easy under `reset`. Under sat it needs an argument about saturated values.
