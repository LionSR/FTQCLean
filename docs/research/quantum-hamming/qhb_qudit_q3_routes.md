# Routes to the qutrit (`d = 3`) quantum Hamming bound: a short proposal

**Update.** The [completed Lean proof](../../new-results/qutrit-hamming.md)
covers all qutrit lengths. It uses the shell recurrence and a bound on
the increment to settle the middle range. The proposal and numerical
exploration below record the earlier approaches.

**Original proposal.** The ranking and the line estimates are judgments, not
measurements. The numbers quoted from Zhang–Chen are from arXiv:2606.22538v2, which I read for this
note (main text and Supplemental Material §§S5–S6). I have not checked their proofs.

## What Zhang–Chen do for `q = 3`

They do **not** use a length bound beyond quantum Singleton. They split the length line
(eq. (8); SM (S158)–(S160)):

| range | condition | method |
|---|---|---|
| short | `17n ≤ 72t` (`n ≲ 4.235t`) | quantum Singleton `K ≤ 3^{n−4t}` plus the volume estimate `V_t(n) ≤ 3^{4t}` (SM (S161), by `∑_{j≤t} 8^j C(n,j) ≤ λ^{−t}(1+8λ)^n`, `λ = t/(8(n−t))`, and an endpoint check at `α = 17/72`) |
| long | `84(n−1) ≥ 373t` (`n ≳ 4.44t`) | the plain Lloyd square `f = L²` (Li–Xing), `L > 0` for `n − 1 ≥ (27+6√2)t/8`, a Jacobi comparison giving `R(s+1) ≤ R(s)` for `s ≥ 2`, and endpoint bounds at `s = 1, 2` |
| bridge | `72t/17 < n < 1 + 373t/84` | a **quadratic-filtered Lloyd square** `f_i = h(i) L(i)²`, `h(i) = (n−i)(9i + n + 7t − 1)` (eq. (9)) |

The filter keeps `F(0)/f₀ = 9ⁿ/V_t(n)`, because `E_μ h = h(0)` under the Lloyd-square shell
measure (SM (S225)–(S232)). It changes the sign pattern of the transform `Γ_s` on the distance
side. The bridge conditions are `Φ_s = h(s)L(s)² − V Γ_s ≥ 0` for `1 ≤ s ≤ 2t` and `Γ_s ≤ 0` for
`s > 2t` (Theorem 3). They are proved as follows:
- a core/tail split at `200(2t − s) = 29t`;
- for `t ≥ 100`, two estimates (eq. (17)) and Bernstein-polynomial certificates (SymPy);
- an exact finite check of **251 602** triples `(t, n, s)`: all bridge shells with `2 ≤ t < 100`,
  and the tail shells with `100 ≤ t < 225`.

## Our numbers on the long range

The crude route (`B_q` in place of the exact intersection `c_t`) holds at the start of their long
range, `n = ⌈1 + 373t/84⌉`. This is exact, `qhb/qudit_q34.py` functions.

| `t` | 2 | 10 | 40 | 60 | 100 | 160 |
|---|---|---|---|---|---|---|
| `max_s V B₈/L²` | 0.37 | 0.43 | 0.47 | 0.47 | 0.471 at `s = 2` | 0.474 at `s = 2` |

For `t = 100, 160` only `s ∈ {1, 2, 2t−3, …, 2t}` were evaluated. So the long range is probably
within reach of our machinery, with `n ≥ 4.44t` in place of `n ≥ 4t + 1`. One caution: Lemma 3
with `β` must be re-derived at `ν = n/t ≈ 4.44`; at `ν = 4` it fails for `c = 8` (`qhb_qudit_q34.md`
§2).

## Routes, ranked

1. **Zhang–Chen's three ranges, formalized.** The only route in sight. It needs no all-`t` length
   bound.
   - **(a) Quantum Singleton for every `K`.** The library has `n ≥ 4t + 1` for `K ≥ 2` and
     `singleton_bound_pow`, which assumes `K = |α|^k`. The short range needs
     `K ≤ 3^{n−4t}` for every `K`. If `singleton_bound_pow`'s proof extends, about 150–300 lines.
     Otherwise an entropy-free proof via `finrank_le_one_of_detects_compl`-style dimension
     counting, about 300–500. Risk: moderate.
   - **(b) Volume estimate `V_t(n) ≤ 81^t` for `4t < n ≤ 72t/17`.** A real-analysis inequality in
     `α = t/n`: the `λ`-trick, monotonicity in `α`, and an endpoint at `17/72`. It can be done
     in `ℚ` by taking `λ` rational and an exact endpoint check, or by an exact finite check for
     small `t` plus monotonicity. About 200–300 lines. Risk: low to moderate.
   - **(c) Long range by our crude route at `c = 8`, `n ≥ ⌈1 + 373t/84⌉`.** This is the `d = 4`
     machinery: Lemma 3 with a new `β` and a length-dependent analysis, a step certificate in
     `x = s/t`, and monotonicity in `n` from `n₀(t) = ⌈1 + 373t/84⌉` in place of `4t + 1`.
     The margins are thinner than at `d = 4` (0.47 against 0.45), and the root of `L` lies close
     to `s = 2t`. About 600–1000 lines. Risk: moderate to high. Lemma 3 near the root is the
     unknown.
   - **(d) Bridge by the filtered square.** This needs:
     - the Li–Xing bound with a general `f` (in the library: `QCode.quditLiXing`);
     - a new transform identity for `h(i)L(i)²`, via the adjacency operator, in terms of the exact
       intersections `C_s` and their increments (SM (S233)–(S259));
     - **exact intersection numbers `C_s`**, not the crude `B_q`, with the balanced increment formula
       `I_s = [uᵗvᵗ](u + v + 7uv)^s(1 + 8uv)^{n−s−1}`;
     - the core/tail estimates.

     About 1500–3000 lines. The certificates are the obstacle: 251 602 exact triples with
     `n ≤ ~1000` (integers of hundreds of digits) plus Bernstein certificates are far beyond the
     present kernel budget (`d = 4`: 31 s). A Lean version would need a coarser certificate, like
     ours for `d ≥ 4`. Risk: high. The paper is also unrefereed.

   Total: about 2500–4500 lines. Plausibility: perhaps 30%, almost all of the risk in (d).
2. **A length bound `n ≥ (4.44 + ε)t` for impure qutrit codes (shadow LP).** No all-`t` certificate
   pattern is known (`qhb_qudit.md` §6). Risk: very high. Not recommended.
3. **Finite-`t` exact checks plus asymptotics.** In the bridge this still needs explicit
   `O(1/t)` error terms for an LP bound. It is no easier than 1(d). Not recommended.

## Recommendation

Do not start Lean for `d = 3` yet. First spend 2–3 hours on paper:
1. Run the crude route at `c = 8` on the long range: Lemma 3 with `β` at `n ≥ 1 + 373t/84`, then
   a float survey of the step certificate, as for `d = 4`.
2. Reproduce Zhang–Chen's bridge conditions `Φ_s ≥ 0`, `Γ_s ≤ 0` numerically for `t ≤ 40`. Then
   ask whether a coarse interval certificate in `(x = s/t, n/t)` with uniform bounds can replace
   their 251 602-triple check. This decides feasibility.
3. Check whether `singleton_bound_pow` generalizes to any `K`.

If (2) gives a certificate of a few thousand intervals, route 1 is a multi-session project of
about 3000–4500 lines. Otherwise `d = 3` is not in reach of this library's methods.

## Results of the paper phase (go/no-go)

Scripts and logs: `qhb/qutrit_bridge/`. Exact rational arithmetic throughout. `C_s = c_t(n, s)`
is the exact two-ball intersection, computed as `9⁻ⁿ ∑ L(i)² K_i(s)`. `B_q` is our crude count
(`QuditCrude.Bq`, `B ≥ C`).

### Item 2 (first): the bridge `72t/17 < n < 1 + 373t/84`

**What holds numerically.**
- *Plain Lloyd square with the crude count.* `max_s V B₈(s)/L(s)² ≤ 0.540` for every `n` in the
  bridge and every `2 ≤ t ≤ 160` (2 797 pairs `(t, n)`, `scan_crude_bridge.log`). The maximum is
  always at `s = 2`. With exact `C_s`, `≤ 0.49` for `t ≤ 45`. Spot checks: `t = 339`, `n = 1436`
  gives `0.540`.
- *But `L` changes sign inside `s ≤ 2t`* for `t ≳ 60` at the lower end of the bridge, for
  example `L(s) ≤ 0` for `s ≥ 158` at `t = 80`, `n = 339`. The ratio is small there only because
  `B(s)` is tiny. An integer `s` can fall arbitrarily close to the root, as at `t = 25`,
  `n = 101`, just below the bridge. So **the plain square cannot be certified uniformly in `t`**:
  a proof needs a lower bound on `|L(s)|` near its root. This is why Zhang–Chen filter.
- *Zhang–Chen's filter* `f = hL²`, `h(i) = (n − i)(9i + n + 7t − 1)`, at `t ≤ 100` (three `n` per
  `t`), is checked exactly:
  - the core ratio `VΓ_s/(h(s)L(s)²)` is at most `0.65`, at `s = 1`, and about `0` beyond
    `s ≈ 0.3t`;
  - `Γ_s` changes sign at `s/t ≈ 1.83`–`1.90`;
  - `−Γ_s/(h(s)C_s) ≥ 1` for `s ≥ 1.87t`, rising to `125` at `s = 1.99t`;
  - `Γ_s ≤ 0` for every `s > 2t` checked.
- *`Γ_s` in terms of `C`.* From the dual Krawtchouk recurrence
  `9iK_i(s) = (8(n−s) + s)K_i(s) − 8(n−s)K_i(s+1) − sK_i(s−1)`, `9⁻ⁿΓ_s = ∑_{|d|≤2} a_d(s) C_{s+d}`
  with explicit `a_d(s)` (`gop.py`, checked against the direct transform). The coefficient
  `a_{+2}` is negative.

**Can an interval certificate in `(s/t, n/t)` replace the 251 602-triple check?**
- *Core, with crude upper bounds only* (drop the negative terms, `C ≤ B`). For Zhang–Chen's `h`
  this **fails** at small `s`: `1.03`–`1.15` at `s = 1, 2, 3` for `t ≥ 10` (`corecrude.py`).
  - A **blended filter** `f = (A + h(i))L(i)²` keeps the origin normalization
    `F(0)/f₀ = 9ⁿ/V`, since both terms have it.
  - With `A = h(1)` it gives a crude core bound `0.82, 0.81, 0.75, 0.69, 0.65, 0.60` at
    `s = 1, …, 6` (`t = 80`, `n = 339`).
  - It still satisfies the exact conditions at every `s`, with `AC_s + Γ_s ≤ 0` from `s = 1.875t`
    (`blend.py`).
  - So the **core is certifiable by our existing kind of argument**: the crude count, the
    `L`-chain of Lemma 3 while `L > 0` with room (`s ≲ 1.9t`), and `x`-intervals. This is a new
    design, not Zhang–Chen's. It is tested only at `t = 80`, `n = 339`, with no scan yet.
- *Tail, `s ≳ 1.9t` up to `2t`, where `L` may vanish.* Here one needs `AC_s + Γ_s ≤ 0`, that is
  `|a_{+2}|C_{s+2} + |a_{−2}|C_{s−2} ≥ a_{−1}C_{s−1} + (a₀ + A)C_s + a₁C_{s+1}`. This needs
  **lower bounds** on ratios such as `C_{s−2}/C_{s−1}` for the exact intersection numbers near
  `s = 2t`. The library has only upper bounds (`B_q`). An injection argument of the `κ` type
  (`QuditStep.kappa_step` gives lower bounds `N(x+2) ≥ κN(x)`) is the natural tool, but for the
  exact `C_s` (two radius constraints, three letter classes) it is new mathematics, and the
  margins near `s = 2t` are not yet measured as ratios.

**Verdict on item 2: conditional no-go.** A coarse certificate in `(s/t, n/t)` looks feasible
for the core with the blended filter. It does not replace Zhang–Chen's finite check until the
tail has two-sided estimates of the exact intersections near `s = 2t`. These do not exist yet.
That is the one open mathematical piece.

### Item 1: the long range `n ≥ ⌈1 + 373t/84⌉`

The crude route at `c = 8` (`long.py`, `long2.py`, exact, `t ≤ 60`):
- **Lemma 3 with `β = 3`** (`B = 6`, as in `hyps6`). At the worst corner the `t`-coefficient is
  `(β−1)(c(ν−3) − 2β) − (β + c)`. At `ν = 373/84` it is `+0.048` for `β = 3` and `+0.08` for
  `β = 25/8`: positive, but thin. No failure for `t ≤ 40`.
- **(S) fails only at `s = 1`**, by `1.2`–`4.1%` (`t = 10`–`40`). But
  `E(1) = VB(1)/L(1)² ≤ 0.45`, so a chain that absorbs the first step works. It needs an `s = 1`
  bound `E(1) ≤ 0.95`; `vol_mul_Bq_one` gives only `≤ 1`.
- **(*) with the fractional `θ`, `s ≥ 2`:** margin `0.084, 0.065, 0.065, 0.064` at
  `t = 10, 20, 40, 60`. As at `d = 4`, the exact neighbour sums give room; the uniform-`μ` and
  per-cell versions are not yet surveyed.

**Verdict on item 1: go.** It is the `d = 4` machinery with the length line starting at
`n₀(t) = ⌈1 + 373t/84⌉` instead of `4t + 1`, `c = 8`, `β = 3`, and a sharper `s = 1` bound.
About 900–1200 lines. Risk: moderate, because the Lemma 3 coefficient is thin.

### Item 3: quantum Singleton for every `K`

**Already in the library.** `QCode.singleton_bound` gives `K · q^{2δ} ≤ qⁿ` for every `K ≥ 2` and
distance `δ + 1`. With `δ = 2t`, `K ≤ 3^{n−4t}`. The short range then needs only
`V_t(n) ≤ 81^t` for `n ≤ 72t/17`. Monotonicity in `n` and the `λ`-trick with the fixed
`λ = 17/440` reduce it to one exact integer inequality,
`(440/17)^{17} (72/55)^{72} ≤ 81^{17}`, which holds: the ratio of the two sides is `0.99688` (checked exactly).

**Verdict on item 3: go.** About 100–150 lines, low risk.

### Revised estimate and recommendation

| piece | lines | risk |
|---|---|---|
| short range (Singleton + `λ`-trick) | 100–150 | low |
| long range (crude route at `c = 8`, `n ≥ n₀(t)`, first-step absorption) | 900–1200 | moderate |
| bridge core (blended filter, transform identity via `T`, crude bounds, `x`-intervals) | 800–1200 | moderate |
| bridge tail (two-sided exact-intersection estimates near `s = 2t`) | 600–1500 | **high, mathematics open** |

Total: about 2400–4000 lines, over several sessions.

**Overall: no-go for a full `d = 3` proof now; go for a partial theorem.**
- The full proof waits on one open piece, the bridge tail. That should be one day of paper work
  first: bound `C_{s−2}/C_{s−1}` and `C_{s+2}/C_{s+1}` from both sides near `s = 2t`, and
  measure the margins.
- Meanwhile, the short and long ranges (about 1000–1350 lines) would give a correct partial
  theorem: the qutrit quantum Hamming bound for every code with `n ≤ 72t/17` or
  `n ≥ 1 + 373t/84`. It would be stated as such a special case.

## Short range: done in Lean

`QCode.quditHammingBound_three_short`, in `Qudit/QutritShort.lean`, gives `K V_t(n) ≤ 3ⁿ` for
every qutrit code with `K ≥ 2` and `17n ≤ 72t`.

## The bridge tail (time box 3 h): verdict

Scripts: `qhb/qutrit_bridge/tail.py`, `tailphi.py`, `signroot.py`, `corelarge.py`,
`coremid.py`. Zhang–Chen's filter `h` (`A = 0`) throughout; the blended `A > 0` moves the tail
start right, which is the wrong direction asymptotically.

**Exact intersections and increments.** With `r = 2t − s`, the exact count is
`C_s = ∑_{e+2j≤r} 7^e 8^j C(n−s, j) C(s, e) ∑_{a=t−r+j}^{t−e−j} C(s−e, a)`. It agrees with
`9⁻ⁿ∑L²K_i(s)`. Zhang–Chen's balanced increment becomes the single sum

    I_s = C_s − C_{s+1} = ∑_{j ≤ r/2} C(n−s−1, j) 8^j 7^{r−2j} s! / ((t−r+j)!² (r−2j)!).

Both formulas were checked exactly against the Krawtchouk transform, for every `s ≤ 2t + 1` at
`(t, n) = (5, 22), (10, 44), (20, 85)`.

**The tail inequality in increments.** Using `C_{s+d} = C_{s+2} + ∑ I`,
`9⁻ⁿΓ_s = k₂C_{s+2} + k₁I_{s+1} + k₀I_s + k₋₁I_{s−1} + k₋₂I_{s−2}`. In the tail every
coefficient is positive except `k₋₂ ≈ −0.006 h(s)`. So `Γ_s ≤ 0` needs only **lower bounds on the
consecutive ratios** `I_{s−2}/I_{s−1}`, `I_{s−1}/I_s`, `I_s/I_{s+1}`, which are about 15–1000, and
upper bounds on the rest. These are `κ`-type bounds. The tolerance is the largest uniform factor
by which the three ratio lower bounds may undershoot:

| `t`, `n` | `s = 1.83t` | `1.85t` | `1.88t` | `1.90t` | `1.95t` | `2t` |
|---|---|---|---|---|---|---|
| 320, 1356 (`ν = 4.237`) | 0.94 | 0.82 | 0.63 | 0.52 | 0.25 | 0.02 |
| 320, 1421 (`ν = 4.44`) | 0.98 | 0.86 | 0.66 | | | |
| 640, 2711 | 0.86 (`1.84t`) | 0.80 | 0.74 (`1.86t`) | | | |
| 100, 424 / 445 | | 0.88 / 0.92 | 0.69 / 0.73 | 0.58 / 0.61 | | |

**A provable ratio bound.** The termwise comparison `j ↦ j` gives
`I_{s−1}/I_s ≥ 7(t−r)²/(s(r+1))`, the `j = 0` term being the minimum. Its accuracy, lower bound
over true ratio, is `0.85` at `1.85t` and `0.89` at `1.88t` (`t = 100`–`640`), and it improves with
`t`, because the dominant `j` is about `0.006t ≪ r`.

**Where to split core and tail.**
- *Core.* The crude core (positive part, `C ≤ B`) has astronomically large slack away from small
  `s`: `≈ 10⁻⁷⁴` at `s = 1.82t`, `t = 320`. So the core reaches as far as `L` has a lower bound.
  - Lemma 3's corner condition `(β−1)(c(ν−σ−1) − βσ) ≥ β + c` at `c = 8`, `ν = 4.237` holds up to
    `σ = s/t ≈ 1.855` (`β ≈ 3.1`), asymptotically. At finite `t` the root of `L` is further
    right: `1.96t, 1.93t, 1.91t` at `t = 100, 160, 320`.
- *Tail.* `Γ_s` turns negative at `1.840t, 1.831t, 1.822t` (`t = 100, 160, 320`), drifting left.
- *Split.* Take `σ* ≈ 1.88` for moderate `t`: the `j = 0` bound gives `0.89` against tolerance
  `0.63`–`0.73`, with room. For large `t`, take `σ* ≈ 1.85`, inside Lemma 3's range: `0.856`
  against `0.80` at `t = 640`, improving with `t`. The thin spot is `t` of a few hundred at
  `σ* ≈ 1.85`. There the two margins are 5–10%, and `σ*` can be raised while Lemma 3 holds at
  that finite `t`.
- *Small `s`.* With `A = 0`, the core needs **exact** `C_s` at `s ≤ 4`. The crude positive part is
  `1.16, 1.10, 1.02, 0.96` at `t = 320`; the exact value is `≤ 0.66`. For fixed small `s`, `C_s`
  is a finite combination of truncated volumes `∑_{j≤t−k} 8^j C(n−s, j)`, `k ≤ 4`. Their ratios
  have two-sided geometric bounds within a few percent.
- *`s > 2t`.* `Γ_{2t+1}, Γ_{2t+2} ≤ 0` need `C_{2t−1}/C_{2t} ≳ 5`; the truth is about `10³`.

**Verdict: the tail closes**, numerically and with a concrete provable mechanism: termwise
`κ`-type ratio bounds and a split `σ*(t)`. The margins are comfortable for `t ≲ 300` and thin
(5–10%) in a band of `t` around a few hundred to a thousand. All of this is measured, not proved;
no interval certificate has been run.

**Revised estimate for a full `d = 3` proof:**

| piece | lines | risk |
|---|---|---|
| short range | done (109) | — |
| long range (`n ≥ n₀(t)`, crude route, first-step absorption) | 900–1200 | moderate |
| bridge: the transform `9⁻ⁿΓ = ∑ a_d C_{s+d}` (dual Krawtchouk recurrence) | 150–250 | low |
| bridge: exact `C_s` and `I_s` as sums (equality, not just `≤ B_q`) | 200–400 | moderate |
| bridge core: crude for `s ≥ 5`, exact small-`s` expansions, `L`-chain with Lemma 3 to `σ*` | 500–800 | moderate |
| bridge tail: `j = 0` ratio bounds and the tail inequality | 300–500 | moderate |
| bridge certificate in `(t, ν, σ)`, exact small-`t` region | 300–600 | moderate–high (thin band) |

Total: about 2400–3700 more lines, over several sessions. Plausibility: perhaps 55–65%, with
the risk in the thin `t` band at the split.

## Handover: what the long range must prove

The long range is assigned to another session. This section lists what it must prove and every
number measured here. Scripts: `qhb/qutrit_bridge/long.py`, `long2.py`; functions in
`qhb/qudit_q34.py`.

**Target.** With `c = 8` (`q = 3`), `n₀(t) = ⌈1 + 373t/84⌉`, i.e. `84(n − 1) ≥ 373t`
(Zhang–Chen eq. (8)): for every `t ≥ 1`, `n ≥ n₀(t)` and `1 ≤ s ≤ 2t`, prove the crude
inequality `V_t(n) B₈(t, n, s) ≤ L_t(s)²`, the hpoly of `QCode.quditHammingBound_of_crude`.
With it, `quditHammingBound_of_crude` gives `K V_t(n) ≤ 3ⁿ` on the long range. Monotonicity in
`n` must start from `n₀(t)`, not from `4t + 1`.

**Lemma 3 with `β = 3`** (`B = 6`, `QuditLloyd.kpc_ratioB`). The hypothesis
`(B − 2) H⁶_{t−1} ≥ 2(t − 1)(2c + B)` at the worst corner `s = 2t` reads
`4(16n − 60t + 22) ≥ 44(t − 1)`, i.e. `n ≥ (284t − 132)/64 = 4.4375t − 2.06`.
- It holds for every `n ≥ n₀(t) ≥ 4.4405t + 1`, with slack about `0.003t + 3`: thin, but exact.
- `H⁶_t > 0` holds with room.
- As a rate, the `t`-coefficient of the bracket at `ν = 373/84` is `+0.048` (`β = 3`) and `+0.08`
  (`β = 25/8`, not an integer `B`).
- Checked exactly, no failure: `P_k > 0`, `u_s ≤ ū_s`, `(c+1)ū_s < 1` for `t ≤ 40`, every `s`, at
  `n = n₀(t)`.
- `QuditLloyd.hyps6` is written for `c ≥ 15`, `n ≥ 4t + 1`. A `c = 8`, `n ≥ n₀(t)` version is
  needed.

**The step (S) `B(s+1) ≤ ρ_s B(s)`, `ρ_s = fac(s)²`, `β = 3`.**
- It **fails at `s = 1`**, by the ratio `B(2)/(ρ₁B(1)) = 1.012, 1.035, 1.035, 1.041` at
  `t = 10, 20, 30, 40`, presumably rising slowly with `t`. It holds at `t = 2, 5`.
- It holds for every `s ≥ 2`, `t ≤ 40`.
- The first step must be absorbed: `E(1) = V B(1)/L(1)² = 0.366, 0.396, 0.426, 0.443, 0.444,
  0.448` at `t = 2, 5, 10, 20, 30, 40`. So an `s = 1` bound `V B(1) ≤ γ L(1)²` with, say,
  `γ = 0.9` suffices, together with a chain variant whose first factor is `fac(1)²/γ`. The present
  `QuditChain.vol_mul_Bq_one` gives only `γ = 1`, and `crude_of_factors` has no slot for `γ`.

**Condition (*) for `s ≥ 2`**, with the fractional neighbour-sum `θ` of `qhb_qudit_uniform.md` §8,
**exact** `R₂`, `κ = c(2n − 2t − s − 1)/(2t − s)` and `β = 3`: minimum margin
`ρ − rhs = 0.085, 0.066, 0.065, 0.064` at `t = 10, 20, 40, 60`, `n = n₀(t)`. With `β = 25/8`
the values are `0.084, 0.065, 0.065, 0.064`. Not measured:
- the uniform-`μ` and per-cell versions used in `Cert4.lean` (at `d = 4` these cost
  `0.088 → 0.022 → 0.043`);
- a `t`-uniform interval survey;
- `n > n₀(t)`; monotonicity in `n` is expected, as at `d = 4`.

**The crude inequality itself**, for comparison: `max_s V B/L²` at `n = n₀(t)` is
`0.37 (t = 2), 0.40 (5), 0.43 (10), 0.47 (40, 60), 0.471 (100), 0.474 (160)`, always at `s = 1`
or `2`.

**Small `t`.** Zhang–Chen treat `t = 1` separately: `n ≥ 6`,
`(8n − 17)² − 2(8n + 1) > 0` (SM, after (S159)).

## Bridge interval survey: go

Scripts: `qhb/qutrit_bridge/survey_tail.py`, `survey_all.py` (log `survey_all.log`),
`survey_core.py`. Zhang–Chen's filter (`A = 0`). The tail check is exact rational arithmetic
with only **provable** ingredients:
- the exact coefficients `a_d(s)` of `9⁻ⁿΓ_s = ∑ a_d C_{s+d}`;
- the termwise ratio bounds `I_{k−1}/I_k ≥ ℓ_k = 7(t − r_k)²/(k(r_k + 1))`;
- the geometric tail bound `C_{s+2}/I_{s+1} ≤ (1/ℓ_{s+2})/(1 − 1/ℓ_{s+2})`;
- the sign structure, checked at each point: every increment coefficient except `k₋₂` is `≥ 0`.

**Thresholds.**
- `s_F(t, n)` is the least `s` such that the provable tail inequality holds for every
  `s ≤ s' ≤ 2t + 2`. This includes `s' = 2t + 1, 2t + 2`, where it reads `Γ ≤ 0`.
- `s_L3(t, n)` is the largest `s` at which Lemma 3's corner hypothesis
  `(B − 2)H^B_{t−1} ≥ 2(t − 1)(2c + B)`, `H^B_t > 0` holds, for some `B ∈ {5, 6, 7, 8}`. It is
  then valid for every smaller `s`.

**Result: the split works whenever `s_F ≤ s_L3`.**

| `t` range | `n` | failures | worst `s_L3 − s_F` |
|---|---|---|---|
| 21–120 | every `n` in the bridge | 3: `(t, n) = (25, 106), (33, 140), (38, 161)`, each by one | `−1` |
| 121–400 | every `n` | 0 | `0` (`t = 127`, `n = 538`) |
| 401–5000, step 37 | `lo`, `lo + 1`, mid, `hi` | 0 | `0.0102t` (`t = 586`) |
| samples `t = 300`–`2000` | `lo`/mid/`hi` | 0 | `0.0115t` / `0.083t` / `0.15t` |

So the gap is about `0.0115t` at the lower end of the bridge, stable as `t` grows, and larger
for larger `n/t`. The thin band is the lower end, `ν ≈ 4.236`. For `t ≲ 200` the integer gap is
`0`–`2` steps, so a certificate should check `t ≤ T₀ ≈ 200`–`400` pointwise. That is cheap: the
tail check involves no binomials, only `a_d(s)`, the `ℓ_k`, and the polynomial Lemma 3 condition.
For `t > T₀` it should use cells in `(ν, σ = s/t, 1/t)`, with `σ`-width well below the gap
`0.01`.

**Core** (`survey_core.py`). Bound `L(s) ≥ L(1)∏ fac6(σ)` with the `β = 3` factor, and
`V · ∑_{a_d>0} a_d B(s+d) ≤ h(s) L(1)² Λ(s)²`. The maximum over `5 ≤ s ≤ s_F` is `0.862` at
`t = 100` and `0.897` at `t = 320`, both at `s = 5`. It decreases fast in `s`, to `10⁻¹⁹` and
`10⁻⁵⁶` near the split. So the chain lower bound on `L` costs nothing that matters. `s ≤ 4` needs
the exact small-`s` expansions (exact ratio `≤ 0.66`). The `s = 5` value creeps up with `t`
(`0.86 → 0.90`). Its limit, about `0.91` by extrapolation, must be checked in the certificate;
otherwise include `s = 5, 6` among the exact small `s`.

**Verdict: GO for the bridge.** The provable tail bound meets the Lemma 3 range at every `t` from
121 to 400 and every `n`, and at sampled `t` up to 5000. The integer gap is `≥ 0`, and the
continuous gap is about `0.01t`. Small `t` (`≤ 120`) has three off-by-one points and belongs in
the pointwise region anyway. Remaining risk: a `t`-uniform cell certificate must resolve
`σ`-cells of width well below `0.01` near the split; this is a matter of size, not of truth.

## Bridge core: the step chain is too weak at the lower end (survey, after the Lean tail)

Scripts: `qhb/qutrit_bridge/bridge_star.py`, `bridge_star2.py`, exact.

The core inequality `V·Qq(s) ≤ 81 h(s) L(s)²` for `s` up to the split was planned like
`Cert4`:
- the `L`-chain from Lemma 3, `L(s) ≥ L(1)∏ fac`;
- the crude step `(S)` `B(s+1) ≤ fac(s)² B(s)` through condition (*), giving
  `V B(s) ≤ Ẽ L(1)²Λ(s)²` with `Ẽ ≈ 0.45`–`0.49`;
- the positive filter coefficients.

On the bridge (*) is thin or fails:

| `t`, `n` (lower end) | (*), `β = 3`, exact `R₂` | (*), best `β` per `s`, exact `R₂` | (*), best `β`, uniform `μ` (Lean form) |
|---|---|---|---|
| 20, 85 | `−0.0063` (`s = 29`) | `+0.0085` | `−0.0435` (`s = 35`) |
| 40, 170 | `+0.0011` | `+0.0100` | `−0.0387` (`s = 67`) |
| 100, 424 | `+0.0039` | `+0.0066` | `−0.0520` (`s = 182`) |

At the upper end (`n ≈ 1 + 373t/84`) the exact margins are about `0.06`. The step (S) itself holds
exactly for `s ≥ 2`; only the sufficient condition (*) is too weak.

**Why the chain cannot use the large true slack.** The chain bound
`Ẽ(s) = V B(s)/(L(1)Λ(s))²` stays near `0.45`, because Lemma 3's factor `fac(σ)` underestimates
the true ratio `L(σ+1)/L(σ)`. Meanwhile the true `V B(s)/L(s)²` is `≈ 10⁻⁴³` at `s = 1.5t`
(`t = 320`). So the core needs either a sharper lower bound for `L(σ+1)/L(σ)` in the bridge, or
two-sided estimates of the exact `C_s` and `L(s)` in the style of Zhang–Chen's Jacobi
comparisons. Neither is available.

**Status.** The bridge bound is proved in Lean conditional on `BridgeCore t n`
(`QCode.quditHammingBound_three_of_core`). The tail half of `BridgeCore` is proved
(`QuditBridge.core_of_tail`, under the computable `TailOK`). The core half (`1 ≤ s ≤` split) is
**open for every `(t, n)` in the bridge with `t ≥ 2`**.

## Bridge core: Zhang–Chen's route, read and re-surveyed (paper, about 2 h)

Source: arXiv:2606.22538v2, Supplemental Material §S5 (Lloyd contiguous step, (S188)–(S208))
and §S6 (Lemmas 4–5, (S266)–(S285)). Scripts: `qhb/qutrit_bridge/exactchain*.py`,
`zcjacobi.py`, `lemma5.py`.

**How they bound the core.** The core is `200(2t − s) ≥ 29t`, i.e. `s ≲ 1.855t`. It uses two
lemmas, then combines them as `VΓ_s ≤ 2H_s V C_s < H_s L_s²`.
- **Lemma 4 (core half-gap), `L_s² > 2V C_s`, `t ≥ 10`.** It propagates the **exact** ratio
  `R(s) = V C_s / L_s²`:
  - `R(s+1)/R(s) = (1 − I_s/C_s)/(1 − Δ_s)²` with `Δ_s = 9M_s/L_s` (S190);
  - so `R` decreases once `C_s/I_s ≤ T = 1/(2Δ − Δ²)` (S192);
  - `Δ_s ≤ 9t/D_n(t,s)` comes from a ratio bound for the coefficients `P_j`, the degree
    recurrence under (S273); it is about as strong as our Lemma 3 (`D_n ≈ 8n − 11.2s`
    against `8n − 11s`);
  - `C_s/I_s ≤ A(q*) + B(q*) max_c (z_{c−1} + z_{c+1})` (S271) comes from the exact node
    decomposition of `C_s` and `I_s` (S61)–(S70) and shell-tail bounds (S46): a "Jacobi"
    charging bound;
  - the endpoints are explicit: `R(1) ≤ 1088/2209`, and `R(2) < 1/2` for `t ≥ 10`.
- **Lemma 5, `Γ_s ≤ 2H_s C_s`, `t ≥ 100`.** A local node residual `U ≤ 0` (S280)–(S284),
  certified by Bernstein polynomials, plus exact checks for smaller `t`.

**Why our attempt failed and theirs does not.** Our chain used the crude `B` and the step (S)
`B(s+1) ≤ fac² B(s)`, through (*). Theirs uses exact `C` with a lower bound on `I_s/C_s`. The
`L` side is the same in both.

**Re-survey with our Lemma 3** (best `β` per `s`) and their bounds, exact rational arithmetic,
core `2 ≤ s ≤ s_F − 1`:

| `(t, n)` | `R(1)`, `R(2)` | node bound `× (2Δ − Δ²)`, must be `< 1` | node bound accuracy (exact / bound) | `max Γ/(HC)`, must be `≤ 2` |
|---|---|---|---|---|
| (20, 85) | 0.488, 0.382 | **0.970** (`s = 22`) | ≥ 0.895 | 1.26 |
| (40, 170) | 0.489, 0.385 | **0.968** (`s = 67`) | ≥ 0.904 | 1.30 |
| (100, 424) | 0.491, 0.389 | **0.986** (`s = 182`) | ≥ 0.910 | 1.33 |
| (100, 445) | 0.453, 0.339 | 0.896 (`s = 101`) | ≥ 0.918 | 1.35 |

- Their node bound is valid at every point checked: it is never below the exact `C_s/I_s`.
- With the exact `C_s/I_s` in place of the node bound, the product is at most `0.93`.
- Our own provable bound `C_s/I_s ≤ ℓ_{s+1}/(ℓ_{s+1} − 1)` (`geom_tail`) is useless for
  `t < s ≲ 1.6t`: the product reaches 3–27 there. The node bound is necessary.

**Verdict.**
- Zhang–Chen's core argument can be followed as stated. Its ingredients are explicit, and the
  numbers reproduce.
- It is certificate-friendly in kind: rational functions of `(t, n, s)` and local node
  residuals. But **Lemma 4's margin is thin**: 1.5–3% at the lower end of the bridge, near the
  split. The cells in `(ν, σ, 1/t)` must be fine there, or the split must move left. That is
  possible, because our tail holds from `s_F` with room once `s ≥ s_F + 0.02t`.
- Lemma 5 has a comfortable margin, about 33%.

**Go, as a separate multi-session stage. Line estimate on top of the present 1141:**

| piece | lines |
|---|---|
| Lemma 3 with the corner at `s` and a per-`s` `β` | 60 |
| exact-`C` chain, `R(s+1)/R(s)` and the monotonicity step | 80 |
| node decomposition and the node bound for `C_s/I_s` (S61)–(S70), (S46), (S271) | 400–600 |
| endpoints `R(1)`, `R(2)` (volume estimates) | 120 |
| Lemma 5 local residual (charging on nodes) | 250–400 |
| certificates (cells and pointwise small `t`) | 400–700 |

Total: about 1300–2000 more lines. That is beyond this stage's 2100 cap, which leaves about 950.
Risk: moderate. The node-bound identities are the largest piece, and Lemma 4's thin margin is the
main risk.

### The split and the `Δ` bound (20-minute survey before stage B1)

Scripts: `qhb/qutrit_bridge/split.py`, `zcdelta.py`.
- **The split cannot move left.** `TailOK` holds only from `s_F` on. Moving the core end right
  to `s_F + 0.02t` makes Lemma 3 fail at `t = 20`, `n = 85`, and does not lower the worst Lemma 4
  product.
- **The worst Lemma 4 product sits inside the core**, not at the split: `0.970` at `s = 22`
  (`t = 20`), `0.968` at `s = 67` (`t = 40`), `0.986` at `s = 182` (`t = 100`), `0.979` at
  `s = 111` (`t = 60`). Jumps such as `0.954 → 0.985` come from the per-`s` integer `B = 2β`
  switching.
- **Zhang–Chen's own `D_n` bound for `Δ` is slightly weaker** than our per-`s` Lemma 3: worst
  `0.981, 0.985, 0.990, 0.985`. Taking the better of the two at each `s` gains nothing.
- **So the margin is 1.5–3%, whatever the split.** As in Zhang–Chen, the certificate should use
  monotonicity in `n` and check at the endpoint `n = 72t/17` with fine cells in `σ = s/t`.
  Their monotonicity argument is in the text after (S276). A finer, non-integer `β` (for example
  `B/4`) is a possible source of extra room; not tried.
