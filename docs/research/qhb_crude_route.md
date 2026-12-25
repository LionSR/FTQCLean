# A direct route to the quantum Hamming bound for every qubit code (partial)

Status: **partial.** Sections 1–5 are complete proofs. Section 6 is a computer check, exact for
`t ≤ 40`. The step that closes the argument for `t ≥ 41` (Section 7) is checked only numerically
and has no analytic proof yet. Every Python check is in `qhb/crude_bounds.py` and
`qhb/uniform_t.py`.

The target is Zhang–Chen (arXiv:2606.15558), Theorem 1: every qubit code `((n, K, d))` with
`K > 1` satisfies `K V_t(n) ≤ 2ⁿ`, with `t = ⌊(d − 1)/2⌋`.

The route has three parts:
- the Li–Xing linear program (`QCode.liXing`);
- the two-centre identity (`Pauli.sum_lloyd_sq_mul_krawtchouk`);
- Rains' bound `n ≥ 6t − 1` for `d = 2t + 1`.

Together they reduce the theorem to the inequality below, for every `t ≥ 1`, `n ≥ 6t − 1` and
`1 ≤ s ≤ 2t` (`QCode.hamming_bound_of_lloyd`, proved in Lean for every `t`):

    (★)   V_t(n) · B_t(n, s) ≤ L_t(s)².

Here `B_t(n, s)` is the crude bound on `c(s)` defined in §1. Zhang–Chen prove `V c ≤ L²` with
the exact count `c(s)` instead, in their supplement (S2–S8).

## 1. Notation and closed forms

- `w_i(N) = 3^i C(N, i)` and `V_k(N) = ∑_{i ≤ k} w_i(N)`.
- `V = V_t(n)`.
- `N = n − s`.

**Ratios.** For `1 ≤ i ≤ k`, `w_i(N) / w_{i−1}(N) = 3(N − i + 1)/i`. This decreases in `i`.
Write `ρ_k(N) = 3(N − k + 1)/k` for its value at `i = k`, the smallest ratio up to `k`. Two
consequences, used throughout:
- `w_{k−h}(N) ≤ ρ_k(N)^{−h} w_k(N)`;
- `V_{k−h}(N) ≤ w_k(N) ρ^{−h} · ρ/(ρ − 1)` for `ρ = ρ_k(N) > 1`.

**The Lloyd value.** `L(s) := L_t(s) = ∑_{k ≤ t} K_k(s)`, where `K_k(s) = [z^k](1+3z)^{n−s}(1−z)^s`
is the quaternary Krawtchouk polynomial. Summing coefficients up to `t` divides the series by
`1 − z`, so

    L(s) = [z^t] (1 + 3z)^{n−s} (1 − z)^{s−1}.                    (1.1)

In particular:
- `L(1) = w_t(n−1)`;
- `L(2) = w_t(n−2) − w_{t−1}(n−2)`;
- `L(3) = w_t(n−3) − 2w_{t−1}(n−3) + w_{t−2}(n−3)`.

**The crude count.** `B(s) := B_t(n, s)` is the Lean `QHBGen.B`. It bounds `c(s)`
(`QHBGen.card_inter_le_B`). Index the terms by `h = t − j`:

    B(s) = 2^s ∑_j w_j(N) S_s(2t − s − 2j) = 2^s ∑_h w_{t−h}(N) S_s(2h − s),   (1.2)

where `S_s(m) = ∑_{0 ≤ r ≤ m} C(s, r)`, which is `0` for `m < 0`. Directly:
- `B(1) = 4 V_{t−1}(n−1)`;
- `B(2) = 4 [4 V_{t−2}(n−2) + w_{t−1}(n−2)]`;
- `B(3) = 8 [8 V_{t−3}(n−3) + 4 w_{t−2}(n−3)]`.

## 2. The step in `s`

**Lemma 2.** `L(s) − L(s+1) = 4 M(s)`, where `M(s) := [z^{t−1}] (1+3z)^{n−1−s} (1−z)^{s−1}`.

*Proof.* `(1+3z)^{n−s}(1−z)^{s−1} − (1+3z)^{n−s−1}(1−z)^s` equals
`(1+3z)^{n−s−1}(1−z)^{s−1} · ((1+3z) − (1−z))`, and `(1+3z) − (1−z) = 4z`. Take `[z^t]`. ∎

Fix `s` and put `a = n − 1 − s`, `b = s − 1` and `P_k = [z^k](1+3z)^a(1−z)^b`. Then:
- `L(s) = P_t + 3P_{t−1}`, from `(1+3z)^{a+1} = (1+3z)(1+3z)^a`;
- `M(s) = P_{t−1}`.

## 3. The ratio bound (self-contained)

**Lemma 3.** Let `t ≥ 1`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`. Then:
- `P_k > 0` for `0 ≤ k ≤ t`;
- `L(s) > 0`;
- `u_s := M(s)/L(s) ≤ ū_s := t / (3n − 5s + 2)`.

At `n = 6t − 1`, `ū_s = t/(18t − 5s − 1)`. That is the bound attributed to Zhang–Chen (Eq. 8–9 as
summarized); this proof does not use theirs.

*Proof.*
1. **Recurrence.** Let `f = (1+3z)^a(1−z)^b`. Then `(1+3z)(1−z) f' = ((3a − b) − 3(a + b) z) f`.
   Comparing the coefficients of `z^k` gives
   `(k+1) P_{k+1} = (3a − b − 2k) P_k − 3(a + b − k + 1) P_{k−1}`, with `P_{−1} = 0` and `P_0 = 1`.
   This is the Krawtchouk three-term recurrence; `crude_bounds.py` checks it.
2. **Claim.** Put `G_k = 3a − 2b − 3k + 3`. Then `P_k ≥ (G_k / k) P_{k−1}` for `1 ≤ k ≤ t`.
   - `G_k` decreases in `k`. Its smallest value is
     `G_t = 3n − 5s − 3t + 2 ≥ 3(6t−1) − 10t − 3t + 2 = 5t − 1 > 0`.
     So all `G_k > 0`, and the claim gives `P_k > 0` by induction.
   - *Base.* `P_1 = 3a − b ≥ 3a − 2b = G_1`.
   - *Step* (`1 ≤ k ≤ t − 1`). Put `ρ_k = P_k / P_{k−1} ≥ G_k / k`. By the recurrence,
     `(k+1) ρ_{k+1} = (3a − b − 2k) − 3(a + b − k + 1)/ρ_k`, and the right side increases in
     `ρ_k`. So `(k+1) ρ_{k+1} ≥ (3a − b − 2k) − 3k(a + b − k + 1)/G_k`. This is `≥ G_{k+1}` iff
     `(3a − b − 2k − G_{k+1}) G_k ≥ 3k(a + b − k + 1)`.
   - Since `3a − b − 2k − G_{k+1} = b + k`, the condition is
     `(b + k)(3a − 2b − 3k + 3) − 3k(a + b − k + 1) ≥ 0`. Expanding, the left side is
     `b (3a − 2b − 8k + 3)`.
   - Here `b ≥ 0`. Substituting `a` and `b` gives `3a − 2b − 8k + 3 = 3n − 5s + 2 − 8k`, and
     `3n − 5s + 2 − 8k ≥ 3(6t−1) − 10t + 2 − 8(t−1) = 7`.
3. **Conclusion.** Since `P_{t−1} > 0`, `L(s) = P_t + 3P_{t−1} > 0`. Also
   `u_s = P_{t−1}/(P_t + 3P_{t−1}) = 1/(ρ_t + 3)`, and `ρ_t ≥ G_t / t`. So
   `u_s ≤ t/(G_t + 3t) = t/(3n − 5s + 2)`. ∎

Exact check: no violation for `t ≤ 24` and `6t − 1 ≤ n < 6t + 40` (`crude_bounds.py`).

**Corollary 3.** For `1 ≤ s ≤ 2t`, `L(s) ≥ w_t(n−1) · Λ(s)`, where
`Λ(s) = ∏_{σ=1}^{s−1} (1 − 4ū_σ)`. Each factor is positive: `3n − 5σ + 2 ≥ 8t + 4` for
`σ ≤ 2t − 1`, so `4ū_σ ≤ 4t/(8t + 4) < 1/2`.

*Proof.* `L(σ+1) = L(σ)(1 − 4u_σ)` by Lemma 2, and `L(1) = w_t(n−1)`. ∎

## 4. The bases `s = 1, 2, 3` (closed form, every `n ≥ 6t − 1`)

Write `R(s) = V B(s) / L(s)²`. In each case `ρ` below is `ρ_t(n − s)`.

**`s = 1`, every `t ≥ 1`.**
- Put `W = w_t(n−1)`, `q = V_{t−1}(n−1)/W` and `ρ = 3(n − t)/t ≥ 15 − 3/t ≥ 12`. Then
  `q ≤ 1/(ρ − 1) ≤ 1/11`.
- From `V_t(n) = V_t(n−1) + 3V_{t−1}(n−1)`, `V = W(1 + 4q)`. Also `B(1) = 4qW` and `L(1) = W`.
- So `R(1) = 4q(1 + 4q) ≤ (4/11)(15/11) < 0.50`.

**`s = 2`, every `t ≥ 2`.**
- Put `W = w_t(n−2)` and `ρ = 3(n − t − 1)/t ≥ 15 − 6/t ≥ 12`.
- `V_t(n) = V_t(n−2) + 6V_{t−1}(n−2) + 9V_{t−2}(n−2)`. So
  `V ≤ W (ρ/(ρ−1) + 6/(ρ−1) + 9/(ρ(ρ−1))) = W (ρ+3)²/(ρ(ρ−1))`.
- `B(2) ≤ 4W (4/(ρ(ρ−1)) + 1/ρ) = 4W(ρ+3)/(ρ(ρ−1))`.
- `L(2) ≥ W(1 − 1/ρ)`.
- So `R(2) ≤ 4(ρ+3)³/(ρ−1)⁴`. This decreases in `ρ` and equals `0.922` at `ρ = 12`; it tends to
  `0.607` as `ρ → 15`. (`t = 1` is exact: `R(2) ≤ 1`, with equality at `n = 5`.)

**`s = 3`, every `t ≥ 3`.**
- Put `W = w_t(n−3)` and `ρ = 3(n − t − 2)/t ≥ 15 − 9/t ≥ 12`.
- `V ≤ W (ρ/(ρ−1))(1 + 3/ρ)³`, from `(1+3z)³`.
- `B(3) ≤ 8W (8/(ρ²(ρ−1)) + 4/ρ²) = 32W(ρ+1)/(ρ²(ρ−1))`.
- `L(3) ≥ W(1 − 2/ρ)`, dropping the positive term `w_{t−2}`.
- So `R(3) ≤ 32(ρ+3)³(ρ+1)/(ρ²(ρ−1)²(ρ−2)²)`.
- This decreases in `ρ`, since `3/(ρ+3) + 1/(ρ+1) < 2/ρ + 2/(ρ−1)`. It equals `0.806` at
  `ρ = 12` and tends to `0.401` as `ρ → 15`.

## 5. Two upper bounds on `B(s)` for `s ≥ 4`

Put `ρ = ρ_t(n − s) = 3(n − s − t + 1)/t`. Since `s ≤ 2t` and `n ≥ 6t − 1`, `ρ ≥ 3(3t)/t = 9`.

**Lemma 5A (geometric).** `B(s) ≤ w_t(n−s) · ρ/(ρ−1) · γ^s`, where
`γ = 2ρ^{−1/2}(1 + ρ^{−1/2})`.

*Proof.* In (1.2), use `w_{t−h} ≤ ρ^{−h} w_t` and let `h` run to `∞`. This gives
`∑_r C(s, r) ∑_{h ≥ ⌈(s+r)/2⌉} ρ^{−h} = (ρ/(ρ−1)) ∑_r C(s, r) ρ^{−⌈(s+r)/2⌉}`, and this is at most
`(ρ/(ρ−1)) ρ^{−s/2}(1 + ρ^{−1/2})^s`. ∎

**Lemma 5B (Chernoff).** For every `0 < y ≤ 1`,
`B(s) ≤ 2^s y^{s−2t} (1+y)^s (1+3y²)^{n−s}`.

*Proof.* `S_s(m) ≤ y^{−m}(1+y)^s` for `y ≤ 1`. Then
`∑_j w_j(N) y^{2j} ≤ (1+3y²)^N`. ∎

Also `V ≤ w_t(n) ρ₀/(ρ₀ − 1)`, with `ρ₀ = 3(n − t + 1)/t`.

**Reduction.** For `4 ≤ s ≤ 2t`, `R(s) ≤ min(E_A, E_B)`, where:
- `E_A = [w_t(n) w_t(n−s) / w_t(n−1)²] · [ρ₀/(ρ₀−1)] · [ρ/(ρ−1)] · γ^s / Λ(s)²`;
- `E_B = [w_t(n) ρ₀/(ρ₀−1)] · 2^s y^{s−2t}(1+y)^s(1+3y²)^{n−s} / (w_t(n−1) Λ(s))²`, for any
  `y`.

## 6. Small `t`: an exact computer check

For each `t ≤ 40` and each `1 ≤ s ≤ 2t`, `L_t(s)² − V_t B_t(n, s)` is a polynomial in
`x = n − (6t − 1)`. The check computes it exactly, in rationals, from the closed forms (1.1) and
(1.2) (`qhb/uniform_t.py`). All its coefficients are `≥ 0`. The output for
`t = 31, …, 40` is in `qhb/uniform_t_31_40.txt`; `t ≤ 30` is in `qhb_frontier.md` §8. So (★) holds for every `n ≥ 6t − 1`
when `t ≤ 40`.

## 7. Large `t`: what is missing

(★) for every `t` would follow from:

    (†)   min(E_A, E_B) ≤ 1   for t ≥ 41, n ≥ 6t − 1 and 4 ≤ s ≤ 2t, with a suitable y = y(t, n, s).

**Numerical evidence** (floating point, `y` on a grid, `crude_bounds.py`):
- At `n = 6t − 1`, `max_s log min(E_A, E_B)` is negative for `t ≥ 33` except `t = 34`: `−0.009` at
  `t = 34`, `−0.107` at `t = 36`, and about `−0.40` for `t ≥ 60`. It is `+0.065` at `t = 31` and
  `+0.004` at `t = 32`; those `t` are covered by §6.
- The worst `s` is about `0.55t`, where the two bounds cross. `E_A` alone covers `s ≲ 0.55t` at
  `n = 6t − 1`, and `E_B` covers the rest.
- For larger `n` both bounds improve. No increase in `n` was seen for `t = 70`, with `n` from
  `6t − 1` to `6t + 59` in steps of 3.

**Not done.** An analytic proof of (†) for every `t ≥ 41` and every `n ≥ 6t − 1`, with an explicit
`y` (for example the saddle point of `E_B`). It needs:
1. monotonicity in `n` of `E_A` and of `E_B` at the chosen `y`, or a direct estimate in `n`;
2. uniform estimates in `x = s/t` at `n = 6t − 1`, with Stirling-type bounds on `C(n, t)` ratios.

At the crossover the margin is small, about `e^{−0.4}` for large `t`. The bounds must be sharp
there, but no harder than standard binomial estimates. I estimate 4–8 pages of calculus.

## 8. Comparison with Zhang–Chen

What this route keeps:
- the reduction to (★) (their Eq. 2–4);
- Rains' bound;
- the ratio bound, which is the same as theirs at `n = 6t − 1`.

What it replaces:
- their exact intersection count, and their node–edge charging with certificates P1–P4 (S4–S8);
- their length monotonicity (Eq. 6), by bounds valid directly for every `n`.

What it adds:
- a self-contained proof of the ratio bound (Lemma 3), for every `n ≥ 6t − 1`;
- closed-form bases;
- two explicit bounds on `B`;
- an exact check for `t ≤ 40`.

Whether the final proof is shorter depends on §7, which is open. Zhang–Chen's own text was read
only through their main text and a summary of S2–S8. No step here uses their supplement.

## 9. Lean estimate

| Part | Lines |
|---|---|
| Lemmas 2 and 3 and Corollary 3 (generating functions, recurrence, induction) | 300–500 |
| Bases `s = 1, 2, 3` | 200–300 |
| Lemmas 5A and 5B | 200–300 |
| (†), if a paper proof is found (real analysis, Stirling bounds) | 1000–2500 |
| Rains for every `t` and every code (see `qhb_frontier.md` §8) | 1500–3000, low confidence |

`t ≤ 40` by the per-`t` route costs degree-`2t` polynomial checks in Lean. That is feasible for
small `t` only. `ring_nf` on degree 80 is doubtful.
