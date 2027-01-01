# Rains' "Moreover" for every `t`: no `((6t − 1, K ≥ 3, 2t + 1))` qubit code

Status: **proved on paper for every `t ≥ 1`. Not refereed. Not in Lean for `t ≥ 8`.**

- Every identity with a symbolic `t` is checked symbolically: `qhb/rains_k3_closed_form.py symbolic`.
- The closed forms are checked against the exact Krawtchouk transforms for `t ≤ 60`: `qhb/rains_k3_closed_form.py exact 60`.
- In Lean the count is proved for `t ≤ 7` (`QCode.not_distGE_of_card_eq_six_mul_sub_one`,
  `Quantum/Code/Rains/Moreover.lean`).

This note continues `rains_thm15_proof.md` §10, and its notation is that of §1–§5 there.

**Source.** Rains, *Quantum shadow enumerators*, quant-ph/9611001 (v2), Theorem 15: "Moreover,
any ((6m − 1, K, 2m + 1)) is the even subcode of a ((6m − 1, 1, 2m + 1)) (in particular, K = 2)."

**Proved here:** the dimension statement only, i.e. no qubit code `((6t − 1, K, 2t + 1))` with
`K ≥ 3` exists, impure and nonadditive codes included. So every such code with `K > 1`
has `K = 2`, which is the count in "in particular, K = 2" (that `K = 2` codes exist is neither
proved nor needed here).

**Not proved:** the structural statement, that the code is the even subcode of a
`((6t − 1, 1, 2t + 1))` code.

## 1. The certificate

Fix `t ≥ 1` and set `n = 6t − 1`, `d = 2t + 1`, `K = 3`, `c = 2^{2t−1}`. Write
`x^{\underline k} = x(x−1)⋯(x−k+1)` for the falling factorial, and set
`D_e(m) = (3t−1−m)^{\underline{2t−1}}` and `D_o(m) = (3t−2−m)^{\underline{2t−1}}`.

§10 of `rains_thm15_proof.md` gives the family `a = 16t/3`, `b = (76t + 30)/15` with

    Dm(i) = (2i − a) ∏_{k=t+1}^{3t−1} (i − 2k),     Dp(i) = (2i − b) ∏_{k=t+1}^{3t−1} (i − 2k − 1),

`g = (Dp + Dm)/2` and `h = (Dp − Dm)/2`. Its weights are not two-step hypergeometric. They are,
however, **a quadratic in `m` times `D_e` or `D_o`**:

| | `j = 2m` (`m ≤ t`) | `j = 2m + 1` (`m ≤ t − 1`) |
|---|---|---|
| `v_j = 2ⁿ wB_j` | `c D_e(m) · 4(32m² − (114t−7)m + 8t(14t+1)) / (45(2t+1))` | `c D_o(m) · 4(3t−1−m)(50t−23−32m) / (45(2t+1))` |
| `u_j = 2ⁿ wS_j` | `c D_e(m) · 128(t−m)(t−1−m) / (15(2t+1))` | `c D_o(m) · 8(3t−1−m)(30t−9−16m) / (15(2t+1))` |

Here `v_j = 0` for `j > 2t` and `u_j = 0` for `j ≥ 2t`. The normalisation is that of
`qhb/rains_K3_scan.py`: `wB` is the Krawtchouk transform of `g` divided by `4ⁿ K`, and `wS` is that
of `h` divided by `4ⁿ` (so it is `K` times the `wS` of the `K`-general lemma; signs are unchanged).

The shadow-program weights `w_i = ∑_j wB_j (K K_j(i) − 2ⁿ[i=j]) − ∑_j wS_j (−1)^i K_j(i)` are then:

- `w_{2m} = c D_e(m) · 16(t−m)(8m+2t+13) / (45(2t+1))` for `m ≤ t`, and `0` for `t < m ≤ 3t − 1`;
- `w_{2m+1} = c D_e(m) · 16(16t² + 20t − 2tm − 17m − 8m²) / (45(2t+1))` for `m ≤ t − 1`;
- `w_{2t+1} = 16t c (2t−1)!/15`;
- `w_{2m+1} = 0` for `t + 1 ≤ m ≤ 3t − 1`.

## 2. The certificate conditions

- (L1) `wB_j = 0` for `j ≥ 2t + 1 = d`.
- (L2) `u ≥ 0`.
  - Even indices: `(t−m)(t−1−m) ≥ 0` for integers `m ≤ t`.
  - Odd indices: for `m ≤ t − 1`, `3t − 1 − m > 0` and `30t − 9 − 16m ≥ 14t + 7 > 0`.
- (L3) `w_0 = c D_e(0) · 16t(2t+13)/(45(2t+1)) > 0`.
- (L4) `w ≥ 0`.
  - Even indices: `(t − m)(8m + 2t + 13) ≥ 0` for `m ≤ t`.
  - Odd indices: `q(m) = 16t² + 20t − 2tm − 17m − 8m²` is concave in `m`, so on `0 ≤ m ≤ t − 1` it is
    at least `min(q(0), q(t−1)) = min(16t² + 20t, 6t² + 21t + 9) > 0`.
  - `w_{2t+1} > 0`.

So the `K`-general shadow bound (`rains_thm15_proof.md` §10, `QCode.not_distGE_of_shadowLPK`)
excludes every `((6t − 1, K ≥ 3, 2t + 1))` code. ∎ (given §3 and §4)

## 3. The weights `w` from the Krawtchouk identities

The two identities, for `0 ≤ i ≤ n`, are

    (I)   ∑_j v_j K_j(i) = 2ⁿ (Dp + Dm)(i) / 6 = (2ⁿ/K) g(i),
    (II)  ∑_j u_j K_j(i) = 2ⁿ (Dp − Dm)(i) / 2 = 2ⁿ h(i).

Given these, `w_i = 2^{−n}(K ∑ v K − 2ⁿ v_i − (−1)^i ∑ u K) = E_i − v_i`. Here `E_i = Dm(i)` for even
`i` and `E_i = Dp(i)` for odd `i`.

The values of `E` follow from the product evaluation `∏_{k=t+1}^{3t−1} (2m − 2k) = −2^{2t−1} D_e(m)`
for `m ≤ t`. The product is `0` for `t < m ≤ 3t − 1` (as `rains_thm15_proof.md` Lemma A, and
`RainsFinal.prod_two_sub` in Lean). This gives `E_{2m} = (a − 4m) c D_e(m)` and
`E_{2m+1} = (b − 4m − 2) c D_e(m)`, both for `m ≤ t`.

Subtracting `v` gives the table in §1:

- Even: `45(2t+1)(a − 4m) − 4(32m² − (114t−7)m + 8t(14t+1)) = 16(t−m)(8m+2t+13)`.
- Odd, using `D_o(m)(3t−1−m) = (t−m) D_e(m)` and `b − 4m − 2 = 4(19t − 15m)/15`:
  `12(2t+1)(19t−15m) − 4(t−m)(50t−23−32m) = 16(16t² + 20t − 2tm − 17m − 8m²)`.

## 4. Proof of (I) and (II), by the residue method of `rains_thm15_proof.md` §4

1. **Generating functions.** Write `v_{2t−r} = c (2t−1)! · 4/(45(2t+1)) · b_r` and
   `u_{2t−r} = c (2t−1)! · 8/(15(2t+1)) · e_r`. With `r = 2l` or `2l + 1`, these are:
   - `b_{2l} = C(2t−1+l, l)(30t² + 15t + 50tl − 7l + 32l²)`;
   - `b_{2l+1} = C(2t−1+l, l)(2t+l)(18t+9+32l)`;
   - `e_{2l} = C(2t−1+l, l) · 16 l(l−1)`;
   - `e_{2l+1} = C(2t−1+l, l)(2t+l)(14t+7+16l)`.

   From `∑ C(2t−1+l, l) l^k x^l`, for `k = 0, 1, 2`, all over `(1 − x)^{2t+2}`:

       ∑_r b_r z^r = t(2t+1)(1+z)²(29z² − 12z + 15) (1 − z²)^{−2t−2},
       ∑_r e_r z^r = 2t(2t+1) z(1+z)(16z² − 7z + 7) (1 − z²)^{−2t−2}.

   Only `r ≤ 2t` enters `[z^{2t}]`, so `∑_j v_j K_j(i) = c(2t−1)! · 4/(45(2t+1)) · [z^{2t}] P_v(z)
   (1−z²)^{−2t−2}(1+3z)^{n−i}(1−z)^i`, and likewise for `u`.

2. **Substitution `z = −s/(4+3s)`.** The exponent of `4 + 3s` is
   `−n + 2(2t+2) + (2t+1) − 2 = 4`. The power of `2` is `2^{6t−6}`, and the sign is `+`. So

       [z^{2t}] P(z)(1−z²)^{−2t−2}(1+3z)^{n−i}(1−z)^i = 2^{6t−6} [s^{2t}] R(s) (1+s)^α (2+s)^{−2t−2},

   with `α = i − 2t − 2`, and `R(s) = P(z)(4+3s)⁴` a polynomial:

       R_v = 32t(2t+1)(s+2)²(25s² + 51s + 30),     R_u = −16t(2t+1) s(s+2)(25s² + 49s + 28).

3. **Right side.** Write `W = (2+s)^{−2t}`. By `prod_dm` (at `i` and at `i − 1`):
   - `∏_{k=t+1}^{3t−1}(i − 2k) = 2^{2t}(2t−1)! [s^{2t}] (1+s)^α · s(1+s) W`;
   - `∏_{k=t+1}^{3t−1}(i − 2k − 1) = 2^{2t}(2t−1)! [s^{2t}] (1+s)^α · sW`.

4. **Removing `i`.** Write `2i = 2α + 4t + 4`, and apply `coeff_mul_a`:
   `α [s^{2t}](1+s)^α s V = [s^{2t}](1+s)^α ((2t+1)(1+s)V − (s(1+s)V)')`. Then
   `Dm = 2^{2t}(2t−1)! [s^{2t}](1+s)^α Y_m` and `Dp = 2^{2t}(2t−1)! [s^{2t}](1+s)^α Y_p`, with

       Y_m = 2((2t+1)(1+s)²W − (s(1+s)²W)') + (4t+4−a) s(1+s) W,
       Y_p = 2((2t+1)(1+s)W − (s(1+s)W)') + (4t+4−b) s W.

5. **Conclusion.** With these, (I) and (II) follow from two power-series identities:
   - (I) follows from `R_v (2+s)^{−2t−2} = 120(2t+1)(Y_m + Y_p)`.
   - (II) follows from `R_u (2+s)^{−2t−2} = 60(2t+1)(Y_p − Y_m)`.

   Using `W' = −2t W/(2+s)`, both become polynomial identities in `s` and `t`. Indeed
   `(Y_m + Y_p)(2+s)^{2t+2} = (4t/15)(2+s)²(25s² + 51s + 30)` and
   `(Y_p − Y_m)(2+s)^{2t+2} = −(4t/15) s(2+s)(25s² + 49s + 28)`. ∎

## 5. Checks

| Claim | Check | Range |
|---|---|---|
| Closed forms of `v`, `u`, `w` (= exact transforms of the §10 family) | `rains_k3_closed_form.py exact` | `t ≤ 60` |
| (L1)–(L4) | same | `t ≤ 60` |
| Step 1 (series), step 2 (`R_v`, `R_u`), step 5 (both identities) | `rains_k3_closed_form.py symbolic` | symbolic `t` |
| Steps 2–4 with all constants (`2^{6t−6}`, sign, residue forms) | `rains_k3_closed_form.py exact` (and a separate series check of each `i`, `t ≤ 5`) | exact |

## 6. Lean (not done)

The proof has the same shape as `Quantum/Code/Rains/Final.lean`, which is 500 lines for `K = 2`. What changes:
- a new left-hand lemma for `n = 6t − 1` and `(1 − X²)^{−2t−2}`, by the same substitution as
  `PowerSeries.coeff_lhs_eq`, with `(4+3s)⁴` in place of `(4+3s)³`;
- the quadratic-in-`l` coefficient lemmas, which use one more Pascal identity;
- the two polynomial identities, by `ring` after `derivative_w2_pow`;
- the final step through `QCode.not_distGE_of_shadowLPK` with `K = 3`. No lift is needed, since
  the statement is at length `6t − 1` only.
