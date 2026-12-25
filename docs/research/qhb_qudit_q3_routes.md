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
