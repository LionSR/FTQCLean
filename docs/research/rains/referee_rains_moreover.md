# Referee report: `rains_moreover_every_t.md`

**Paper refereed.** `docs/research/rains/rains_moreover_every_t.md`, with `qhb/rains_k3_closed_form.py`, as on
`claude/eager-pasteur-1slsni` on 2026-12-25. **Paper check only. Nothing here is new in Lean.**

**Claim.** For every `t ≥ 1` there is no qubit code `((6t − 1, K, 2t + 1))` with `K ≥ 3`. This is the count part of
the "Moreover" of Rains, quant-ph/9611001, Theorem 15.

**Verdict.** **Correct.** I checked every step independently, with my own scripts and not by running the author's:
- the certificate fits the library's LP;
- the closed forms are right;
- the positivity claims hold;
- the generating series, the substitution, the residue identities and the constants are all right;
- exact cross-checks pass for several `t` beyond 60.

One sentence of the note should be changed (§6).

## 1. The LP is the library's (`QCode.not_distGE_of_shadowLPK`)

**Weights.** The library defines

`w_i = Σ_j wB_j (K K_j(i) − 2ⁿ[i=j]) − K Σ_j wS_j (−1)^i K_j(i)`, in `Quantum/Code/Rains/Moreover.lean`.

The note writes `w_i = Σ_j wB_j (K K_j(i) − 2ⁿ[i=j]) − Σ_j wS_j (−1)^i K_j(i)`, where its `wS` is `K` times the
lemma's. With `v = 2ⁿ wB` and `u = 2ⁿ (K · wS_lemma)`, both read `w_i = 2^{−n}(K Σ v K − 2ⁿ v_i − (−1)^i Σ u K)`. ✓

**Conditions.** The lemma needs four conditions; each holds or is trivially implied:

| Lemma's condition | Note's condition |
|---|---|
| `wB_j ≤ 0` for `j ≥ d` | `v_j = 0` for `j ≥ 2t + 1 = d` |
| `wS ≥ 0` | `u ≥ 0` |
| `w_0 > 0` | `w_0 > 0` |
| `w_i ≥ 0` for `i > 0` | `w_i ≥ 0` for `i > 0` |

The conditions are homogeneous, so the rational certificate may be multiplied by a positive integer to get the
integer weights the lemma takes. ✓

**Scaling, against the Lean certificates.** I parsed k3BList (since removed) and k3SList (since removed) for `t ≤ 7`. In each case
`k3B = λ_t v` and `k3S = λ_t u/K` for a single `λ_t > 0`, and the zero patterns agree. So the family, the weights
and the `K`-scaling are the same as in the Lean proofs for `t ≤ 7`. ✓

## 2. Closed forms and positivity

**Closed forms.** I computed `v`, `u` and `w` for the §10 family by exact Krawtchouk inversion, using
`x_l = 4^{−n} Σ_i K_i(l) f(i)`, in rationals. I compared them with the table of §1, entry by entry. All agree for
`t = 1, …, 8, 61, 64, 75, 90`.

**The weights `w`.** These were computed by the library's formula directly, not via the shortcut `w = E − v`. They
also agree with §1, including:
- the zero ranges;
- `w_{2t+1} = 16t c (2t−1)!/15`.

**Positivity.** All of it checked by hand:
- **`D_e` and `D_o`.** `D_e(m) > 0` for `m ≤ t`, since its smallest factor is `t + 1 − m ≥ 1`. `D_o(m) > 0` for
  `m ≤ t − 1`, since its smallest factor is `t − m ≥ 1`.
- **(L2), odd indices.** `30t − 9 − 16m ≥ 14t + 7` at `m = t − 1`.
- **(L4), odd indices.** `q(m) = 16t² + 20t − 2tm − 17m − 8m²` is concave, with `q(0) = 16t² + 20t` and
  `q(t − 1) = 6t² + 21t + 9`. Both are positive.
- **Even indices.** `(t − m)(8m + 2t + 13) ≥ 0` and `(t − m)(t − 1 − m) ≥ 0` for integers `m ≤ t`.

**Derivation of `w` (§3).** `w_i = g(i) − v_i − (−1)^i h(i)` is `Dm(i) − v_i` for even `i` and `Dp(i) − v_i` for odd `i`.
- `∏_{k=t+1}^{3t−1}(2m − 2k) = −c D_e(m)`: it has `2t − 1` negative factors.
- `D_o(m)(3t − 1 − m) = (t − m) D_e(m)`.
- `b − 4m − 2 = 4(19t − 15m)/15`.

Both polynomial identities of §3 check. ✓

## 3. Generating series and residue identities

I redid these myself, with sympy and `t` symbolic.

- **Step 1.** I wrote `Σ_l C(2t−1+l, l) l^k x^l` for `k = 0, 1, 2` as `(1−x)², 2tx(1−x), 2tx(1+2tx)` times
  `(1−x)^{−2t−2}`, each obtained from the previous by `x d/dx`. Both claimed series, for `b` and for `e`, follow
  exactly. By hand, substituting `l = t − m` (even) and `l = t − 1 − m` (odd) turns the table of §1 into the stated
  `b_r` and `e_r`. One needs `D_e(t − l) = D_o(t − 1 − l) = (2t−1)! C(2t−1+l, l)`. I also checked this numerically
  for `t ≤ 8` and `t = 61`.
- **Step 2.** For `z = −s/(4+3s)`:
  - `1 + 3z = 4/(4+3s)`;
  - `1 − z = 4(1+s)/(4+3s)`;
  - `1 − z² = 8(1+s)(2+s)/(4+3s)²`;
  - `dz = −4 ds/(4+3s)²`.

  So the exponent of `4 + 3s` is `4t + 4 − n + 2t + 1 − 2 = 4`. The power of `2` is
  `8^{−2t−2} 4^n 4 = 2^{6t−6}`, and the sign is `(−)(−) = +`. Small `z` corresponds to small `s`, so the residue at `0`
  maps to the residue at `0`. `R_v` and `R_u` come out exactly as stated (sympy `factor`). ✓
- **Steps 3–4.** These use `PowerSeries.prod_dm` and `PowerSeries.coeff_mul_a`, which are proved in Lean for every
  rational exponent.
  - `prod_dm` at `i` gives `[s^{2t−1}](1+s)^{i−2t−1}W = [s^{2t}](1+s)^α s(1+s)W`.
  - `prod_dm` at `i − 1` gives the product for `Dp`, with `k = t+1, …, 3t−1`.
  - `coeff_mul_a`, with `V = (1+s)W` for `Dm` and `V = W` for `Dp`, gives `Y_m` and `Y_p` as stated. ✓
- **Step 5, constants.** For (I), the left side is `2^{2t−1}(2t−1)! · 4/(45(2t+1)) · 2^{6t−6}` and the right side is
  `2^{6t−1}/6 · 2^{2t}(2t−1)!`. The ratio is `120(2t+1)`. For (II) the ratio is `4 · 15(2t+1) = 60(2t+1)`. ✓
- **Step 5, identities.** With `W′ = −2tW/(2+s)`, `(Y_m + Y_p)(2+s)² = R_v/(120(2t+1))` and
  `(Y_p − Y_m)(2+s)² = R_u/(60(2t+1))` hold as rational identities in `s` and `t` (sympy `simplify()` gives 0). ✓

So (I) and (II) hold for every `t ≥ 1` and every `0 ≤ i ≤ n`. The Krawtchouk transform is invertible, so the table
of §1 *is* the transform of the §10 family. No separate check of the closed forms is needed.

## 4. Exact cross-checks beyond 60

For `t = 61, 64, 75, 90` (`n` up to 539) I checked, in exact rational arithmetic:
- the transforms against the closed forms;
- the library weights `w` against §1;
- (L1)–(L4).

All pass, in about 16 s in total.

## 5. Per claim

| Claim | Verdict |
|---|---|
| (1) Same LP, weights, conditions, `K`-scaling as `not_distGE_of_shadowLPK` | ✓ (and matches k3BList (since removed)/k3SList (since removed) for `t ≤ 7`) |
| (2) Closed forms of `v, u, w`; positivity (concave quadratic, endpoints) | ✓ |
| (3) Series, substitution constants, `R_v`, `R_u`, step-5 identities | ✓, by independent symbolic computation |
| (4) Exact numeric checks, `t = 61, 64, 75, 90` | ✓ |
| Conclusion: no `((6t − 1, K ≥ 3, 2t + 1))` for every `t ≥ 1` | ✓, given the Lean shadow-LP lemma |

## 6. Requested change

The note says: "Since the case `K ≤ 1` is trivial and `K = 2` codes exist, this is exactly 'in particular, K = 2'."
- Existence of `((6t − 1, 2, 2t + 1))` codes for every `t` is neither proved nor needed.
- For large `t` it is not expected: such codes would come from extremal self-dual codes, and those are not
  expected to exist at large length. I did not check the literature on this.

Write instead: "so every such code with `K > 1` has `K = 2`", which is Rains' parenthetical, read as an upper bound.
The structural part (the even subcode) remains unproved, as the note says.

## 7. Not checked

- The author's script was not run. I used my own scripts.
- The soundness of the shadow LP is taken from the Lean lemma.
- I did not check the structural statement of the "Moreover".
- I did not check the §6 Lean plan.
