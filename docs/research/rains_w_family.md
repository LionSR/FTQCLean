# The `w` family of the Rains certificate at `n = 6t − 2`: a proof for every `t`

Status: paper proof, checked step by step in exact arithmetic for `t ≤ 4`
(`qhb/rains_w_proof_check.py`). The certificate itself is checked for `t ≤ 80` in
`qhb/rains_closed_form.py`. Definitions are those of `qhb/rains_closed_form.py` and
`qhb_crude_route.md` §12 (6).

## Setting

`t ≥ 1`, `n = 6t − 2`, `r = n − 1`, `K_j(i)` the quaternary Krawtchouk polynomials,
`Σ_j K_j(i) z^j = (1+3z)^{n−i} (1−z)^i`, with the inversion `Σ_j K_i(j) K_j(l) = 4^n δ_{il}`.

* `Dm(i) = (2i − 5t) ∏_{k=t+1}^{3t−1} (i − 2k)`, `Dp(i) = (2i − 15t + 8) ∏_{k=t}^{3t−2} (i − 2k − 1)`.
* `g_B = (Dp + Dm)/2`, `h = (Dp − Dm)/2`, `wB_j = 4^{−n} Σ_i g_B(i) K_i(j)`.
* `w_i = g_B(i) − (−1)^i h(i) − 2^r wB_i`, that is `w_i = E_i − 2^r wB_i` with `E_i = Dm(i)` for
  even `i` and `E_i = Dp(i)` for odd `i`.

## Theorem

For every `t ≥ 1`:

* `wB_j = v_j / 2^r` with `v_{2m} = 2^{2t−1} (2t − m) (3t−1−m)!/(t−m)!` (`0 ≤ m ≤ t`),
  `v_{2m+1} = 2^{2t−1} (6t−4−m) (3t−2−m)!/(t−1−m)!` (`0 ≤ m ≤ t−1`), and `wB_j = 0` for `j > 2t`.
* `w_{2m} = 3 · 2^{2t−1} (3t−1−m)!/(t−1−m)!` for `m ≤ t − 1`, and
  `w_{2m+1} = 3 · 2^{2t−1} (3t−2−m) (3t−2−m)!/(t−1−m)!` for `m ≤ t − 1`. Also `w_i = 0` for
  `i ≥ 2t`.

Equivalently: `w_0 = 3 · 2^{2t−1} (3t−1)!/(t−1)! > 0`, `w_{2k} = w_0 C(t−1,k)/C(3t−1,k)`,
`w_1 = w_0 (n−2)/n`, `w_{i+2}/w_i = (2t−1−i)(n−3−i)/(n−1−i)²` for odd `i`. **Hence `w ≥ 0` and
`w_0 > 0`.**

## Proof

**Step 1: `E` is supported on `j ≤ 2t`.** For even `j = 2m`,
`Dm(2m) = 2^{2t−1} (5t − 4m) (3t−1−m)!/(t−m)!` if `m ≤ t`, and `Dm(2m) = 0` for `t+1 ≤ m ≤ 3t−1`.
For odd `j = 2m+1`, `Dp(2m+1) = 2^{2t−1} (15t − 10 − 4m) (3t−2−m)!/(t−1−m)!` if `m ≤ t−1`, and
`0` for `t ≤ m ≤ 3t−2`. So `E_j = 0` for `2t < j ≤ n`.

**Step 2: reduction to one identity.** Let `W` be the claimed `w` (zero for `j ≥ 2t`). Then
`v = E − W` on `j ≤ 2t`: `(5t−4m) − 3(t−m) = 2t − m` and `(15t−10−4m) − 3(3t−2−m) = 6t−4−m`.
Also `v = 0` for `j > 2t`. By the inversion formula, `2^r wB = v` holds if and only if

  (I)  `Σ_j v_j K_j(i) = 2^r g_B(i) = 2^{n−2} (Dp(i) + Dm(i))` for `0 ≤ i ≤ n`.

Then `w = E − 2^r wB = E − v = W`. Write `v_j = 2^{2t−1} (2t−1)! b_{2t−j}`, with
`b_{2l} = (t+l) C(2t−1+l, l)` and `b_{2l+1} = (5t−3+l) C(2t−1+l, l)`. After dividing by
`2^{2t−1}`, (I) reads `Σ_j a_j K_j(i) = 2^{4t−3} (Dp + Dm)(i)`, with `a_j = (2t−1)! b_{2t−j}`.

**Step 3: the left side as a coefficient.** From `Σ_l C(2t−1+l, l) x^l = (1−x)^{−2t}`:
* `Σ_l (t+l) C(2t−1+l,l) x^l = t (1+x)(1−x)^{−2t−1}`;
* `Σ_l (5t−3+l) C(2t−1+l,l) x^l = (5t−3 − (3t−3)x)(1−x)^{−2t−1}`.

So `Σ_r b_r z^r = P(z) (1−z²)^{−2t−1}` with `P(z) = t(1+z²) + (5t−3) z − (3t−3) z³`. Terms of
degree `> 2t` do not matter, so

  `LHS(i) = (2t−1)! [z^{2t}] P(z) (1+3z)^{n−i} (1−z)^{i−2t−1} (1+z)^{−2t−1}`.

**Step 4: substitution.** Put `z = −s/(4+3s)`, so that `1+3z = 4/(4+3s)`,
`1−z = 4(1+s)/(4+3s)`, `1+z = 2(2+s)/(4+3s)` and `dz = −4 (4+3s)^{−2} ds`. Under it,
`(1−z)/(1+3z) = 1+s`. Then:
* the powers of `4+3s` add up to `3`, so `R(s) = P(z) (4+3s)³` is a cubic;
* the powers of 2 give `2^{6t−5}`.

As a residue at `0`,

  `LHS(i) = (2t−1)! 2^{6t−5} Res_{s=0} R(s) (1+s)^{i−2t−1} (s(2+s))^{−2t−1} ds`.

**Step 5: the right side as a residue.**
`∏_{k=t+1}^{3t−1} (i−2k) = 2^{2t−1} (2t−1)! C(i/2 − t − 1, 2t − 1)`. With `1 + y = (1+s)²`
(`y = s(2+s)`, `dy = 2(1+s) ds`), `[y^m](1+y)^α = 2 Res_s (1+s)^{2α+1} (s(2+s))^{−m−1} ds`. So:
* `Dm(i) = 2^{2t} (2t−1)! (2i − 5t) Res_s F(s) h(s) ds`;
* `Dp(i) = 2^{2t} (2t−1)! (2i − 15t + 8) Res_s (1+s) F(s) h(s) ds`.

Here `F = (1+s)^{i−2t−1}` and `h = (s(2+s))^{−2t}`. Remove the factor `i` by
`2i F = 2(1+s) F' + 2(2t+1) F` (and `2i (1+s)F = 2(1+s) ((1+s)F)' + 4t (1+s) F`), then integrate by
parts, `Res F' g = −Res F g'`. This gives

  `2^{4t−3} (Dp + Dm)(i) = (2t−1)! 2^{6t−3} Res_s F(s) u^{−2t−1} Q(s) ds`,

with `u = s(2+s)` and `Q(s) = −2(2+s)(u − 4t(1+s)²) + ((10−12t) + (8−11t) s) u`. Here
`((1+s)h)' = u^{−2t−1}(u − 4t(1+s)²)` was used.

**Step 6: the two integrands agree.** (I) now reads
`Res_s F(s) u^{−2t−1} (R(s) − 4 Q(s)) ds = 0`, and a direct expansion gives
`R(s) = 4 Q(s) = 64t + (64t + 48) s + (72 − 8t) s² + (24 − 12t) s³` identically. So (I) holds for
every integer `i`. ∎

## Remarks

* The same method should give the `wS` family: `h` is again a combination of
  `(2i − c) · (binomial in i/2)`, and the same substitution applies. I did not do it.
* What the proof uses: the generating function of Krawtchouk polynomials, Krawtchouk inversion,
  residues of meromorphic functions, and two binomial series. It is a candidate for Lean through
  formal power series (`PowerSeries`). The substitution `z = −s/(4+3s)` would be a composition of
  power series, and the residue a coefficient extraction.
