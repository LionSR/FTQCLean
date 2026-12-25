# Routes to the qutrit (`d = 3`) quantum Hamming bound: a short proposal

Status: **proposal, paper only.** The ranking and the line estimates are judgments, not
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
