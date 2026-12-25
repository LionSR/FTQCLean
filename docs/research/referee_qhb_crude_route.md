# Referee report: the crude route to the quantum Hamming bound, §§1–5

Date: 2026-12-25. Reviewed: `docs/research/qhb_crude_route.md` §§1–5, together with `qhb/crude_bounds.py`, `qhb/uniform_t.py` and `FTQCLean/Quantum/Code/HammingSmall.lean`. All are on `claude/eager-pasteur-1slsni`.

As requested, the closing inequality (†) of §7 is **not** refereed here. Neither is the exact computation of §6.

My checks were done by hand and by an independent exact script (Python `fractions`, written separately from the author's scripts, kept in the scratchpad and not committed). The script covers `1 ≤ t ≤ 15`, `6t − 1 ≤ n < 6t + 30` and `1 ≤ s ≤ 2t`. It tests every identity and inequality below, and found no violation.

**Verdict.** §§1–5 are correct. There are two gaps in coverage, which are wording problems rather than errors:
- the base case `s = 3, t = 2` is not given in closed form;
- the phrase "as `ρ → 15`" is ambiguous.

`B_t` does bound the count used in Lean, and the Lean is machine-checked.

## 1. Closed forms (§1)

* **(1.1)** `L_t(s) = [z^t](1+3z)^{n−s}(1−z)^{s−1}`. Summing the coefficients up to `t` is multiplication by `1/(1−z)`. Checked exactly against `Σ_{k≤t} K_k(s)`, with `K_k` computed from the explicit Krawtchouk sum.
  - `L(1) = w_t(n−1)` is correct.
  - `L(2) = w_t(n−2) − w_{t−1}(n−2)` is correct.
  - `L(3) = w_t(n−3) − 2w_{t−1}(n−3) + w_{t−2}(n−3)` is correct.
* **(1.2)** `B(s) = 2^s Σ_j w_j(N) S_s(2t − s − 2j)` agrees with the Lean definition `QHBGen.B t n s = Σ_{j ≤ n−s} Σ_{r ≤ s} C(n−s,j) C(s,r) [s + r + 2j ≤ 2t] 2^s 3^j`, since the condition is `r ≤ 2t − s − 2j`. Checked exactly.
  The special cases follow from `S_s(m)` for small `m`:
  - `B(1) = 4V_{t−1}(n−1)`, because `S_1(m) = 2` for `m ≥ 1` and `0` for `m < 0`.
  - `B(2) = 4[4V_{t−2}(n−2) + w_{t−1}(n−2)]`, because `S_2(0) = 1` and `S_2(m ≥ 2) = 4`.
  - `B(3) = 8[8V_{t−3}(n−3) + 4w_{t−2}(n−3)]`, because `S_3(1) = 4` and `S_3(m ≥ 3) = 8`.
* **The ratio facts.** `w_i/w_{i−1} = 3(N−i+1)/i` decreases in `i`. Hence `w_{k−h} ≤ ρ_k^{−h} w_k` and `V_{k−h} ≤ w_k ρ^{−h} ρ/(ρ−1)`.

## 2. Lemma 2 and the split `L = P_t + 3P_{t−1}`, `M = P_{t−1}`

Correct: `(1+3z) − (1−z) = 4z`. Checked exactly: `L(s) − L(s+1) = 4M(s)`, and `L(s) = P_t + 3P_{t−1}` with `a = n−1−s` and `b = s−1`.

## 3. Lemma 3 (`u_s ≤ t/(3n − 5s + 2)`)

Each step was checked by hand.
1. **Recurrence.** `f'/f = 3a/(1+3z) − b/(1−z)`, so `(1+2z−3z²) f' = ((3a−b) − 3(a+b)z) f`. Taking coefficients gives `(k+1)P_{k+1} = (3a−b−2k)P_k − 3(a+b−k+1)P_{k−1}`. Correct.
2. **Claim `P_k ≥ (G_k/k) P_{k−1}`**, with `G_k = 3a − 2b − 3k + 3`.
   - Base: `P_1 = 3a − b ≥ G_1 = 3a − 2b`, since `b ≥ 0`.
   - Step: the map `ρ ↦ (3a−b−2k) − 3(a+b−k+1)/ρ` is increasing for `ρ > 0`, because `a + b − k + 1 = n − 1 − k > 0`.
   - `3a − b − 2k − G_{k+1} = b + k` is correct, and `(b+k)G_k − 3k(a+b−k+1) = b(3a − 2b − 8k + 3)`. I expanded this independently.
   - `3a − 2b − 8k + 3 = 3n − 5s + 2 − 8k ≥ 7` for `k ≤ t−1`, `s ≤ 2t` and `n ≥ 6t − 1`.
   - `G_t = 3n − 5s + 2 − 3t ≥ 5t − 1 > 0`, so all `G_k > 0`.
3. **Conclusion.** `u_s = 1/(ρ_t + 3) ≤ t/(G_t + 3t) = t/(3n − 5s + 2)`. Correct.

The exact check agrees: for every `t, n, s` in my range, `P_k > 0`, `k P_k ≥ G_k P_{k−1}`, `L(s) > 0` and `u_s ≤ ū_s`.

**Corollary 3** is correct. `L(σ+1) = L(σ)(1 − 4u_σ) ≥ L(σ)(1 − 4ū_σ)`, using `L(σ) > 0`. Also `3n − 5σ + 2 ≥ 8t + 4` for `σ ≤ 2t − 1`, so each factor exceeds `1/2`.

## 4. The bases `s = 1, 2, 3` (§4)

* **`s = 1`, every `t ≥ 1`:**
  - `V_t(n) = V_t(n−1) + 3V_{t−1}(n−1)` gives `V = W(1+4q)`;
  - `ρ = 3(n−t)/t ≥ 15 − 3/t ≥ 12`, so `q ≤ 1/11`;
  - `R(1) = 4q(1+4q) ≤ 60/121 < 0.50`.

  Correct. Exact check: `R(1) ≤ 60/121` throughout the range.
* **`s = 2`, `t ≥ 2`:** the three bounds on `V`, `B(2)` and `L(2)` are correct, and the product is `R(2) ≤ 4(ρ+3)³/(ρ−1)⁴`. Its value at `ρ = 12` is `13500/14641 ≈ 0.922`, and it decreases in `ρ`.
  The `t = 1` case is exact: `R(2) = 4(3n+1)/(3n−7)²`, which is `1` at `n = 5` and decreasing after (`76/121`, `22/49`, …). Exact check: the closed-form bound holds.
* **`s = 3`, `t ≥ 3`:**
  - `V ≤ W (ρ/(ρ−1))(1+3/ρ)³` holds termwise from `(1+3z)³`;
  - `B(3) ≤ 32W(ρ+1)/(ρ²(ρ−1))`;
  - `L(3) ≥ W(1 − 2/ρ)`;
  - so `R(3) ≤ 32(ρ+3)³(ρ+1)/(ρ²(ρ−1)²(ρ−2)²)`, which is `≈ 0.806` at `ρ = 12`. Checked exactly.

  *Monotonicity.* The log-derivative is `3/(ρ+3) + 1/(ρ+1) − 2/ρ − 2/(ρ−1) − 2/(ρ−2)`. The note's sufficient condition, `3/(ρ+3) + 1/(ρ+1) < 2/ρ + 2/(ρ−1)`, drops the last term, which only helps. It holds because the left side is below `4/ρ`. Correct.

**Two remarks.**
1. **Coverage of `s = 3, t = 2`.** `s = 3 ≤ 2t` needs `t ≥ 2`, and the closed form needs `t ≥ 3` (for `ρ ≥ 12`). The case `t = 2, s = 3` is not given in closed form. It is covered by the exact check of §6 and by `QCode.hamming_bound_five`. The note should say so. For `t = 2`, `ρ = 3(n−4)/2 ≥ 21/2` at `n = 11`, and the closed-form bound there is `≈ 1.26 > 1`. So the closed form genuinely does not cover this case.
2. **"Tends to … as `ρ → 15`".** `ρ` grows without bound in `n`. The limit `ρ → 15` is the limit `t → ∞` at `n = 6t − 1`. The bounds decrease in `ρ`, so the statements are true, but the wording should say this.

## 5. The two bounds on `B(s)` for `s ≥ 4` (§5)

* `ρ = 3(n−s−t+1)/t ≥ 9`: correct.
* **Lemma 5A.**
  - In (1.2), only `h ≥ s/2` contributes, so `h ≥ 0` and `w_{t−h} ≤ ρ^{−h} w_t` applies.
  - Summing the geometric tail gives `Σ_r C(s,r) ρ^{−⌈(s+r)/2⌉} ρ/(ρ−1)`.
  - `⌈(s+r)/2⌉ ≥ (s+r)/2` gives `ρ^{−s/2}(1 + ρ^{−1/2})^s`.

  Correct.
* **Lemma 5B.**
  - `S_s(m) ≤ y^{−m}(1+y)^s` holds for `0 < y ≤ 1`, including `m < 0`.
  - `Σ_j w_j(N) y^{2j} = (1+3y²)^N` (equality, in fact).

  Correct.
* `V ≤ w_t(n) ρ₀/(ρ₀−1)`, and the reduction to `R(s) ≤ min(E_A, E_B)` via Corollary 3: correct.

Exact check (in floating point for the irrational `γ` and `y`, with a relative margin of `10⁻¹²`): 5A holds for every `s ≥ 4` in the range, and 5B holds for `y ∈ {0.1, 0.3, 0.5, 0.8, 1}`.

## 6. Does `B_t` bound the count used in Lean?

Yes. `QHBGen.card_inter_le` classifies each `y` with `wt y ≤ t` and `wt(y+z) ≤ t` by:
- `Q`, its nonzero coordinates off `T = supp z`;
- `R`, the coordinates of `T` where `y ∉ {0, z_p}`.

A coordinate contributes to `wt y + wt(y+z)` as follows:
- `1` on `T \ R`;
- `2` on `R`;
- `2` on `Q`;
- `0` elsewhere.

So `#T + #R + 2#Q ≤ 2t` (`QHBFive.card_add_card_add_two_mul_le`). A fibre has at most `2^{#T} 3^{#Q}` words: 2 choices on each point of `T`, 3 on `Q`, 1 elsewhere. Summing over `#Q = j` and `#R = r` gives `QHBGen.B` (`card_inter_le_B`).

In `QCode.hamming_bound_of_lloyd`, the count is `#{y | weight y ≤ t ∧ weight (y+z) ≤ t}` for `z` of weight `j`. It is bounded by `card_inter_le_B` after `card_inter_symp` and `weight_eq_card`.

I built `FTQCLean.Quantum.Code.HammingSmall` (success). `#print axioms` for `QHBGen.card_inter_le_B` and `QCode.hamming_bound_of_lloyd` gives only `propext`, `Classical.choice` and `Quot.sound`.

Note that the Lean hypothesis `hpoly` also requires `s ≤ n`. This is weaker than (★), so (★) suffices.

## 7. Requested changes

1. In §4, state that `t = 2, s = 3` is not covered by the closed form, and is covered by §6 and `hamming_bound_five`.
2. In §4, replace "tends to … as `ρ → 15`" with "at `n = 6t − 1`, as `t → ∞`". Add that the bounds decrease in `ρ`, hence in `n`.
3. Optionally, in Lemma 3 step 2, add that the monotonicity of the map uses `a + b − k + 1 > 0`.

**Not refereed:** (†) and §7, the exact computation of §6 for `t ≤ 40`, and Rains' bound for general `t`.

---

# Part 2 (25 December 2026): §§5–7, the closing argument (commit 2b88d6cf)

**Reviewed.** §§5–7 of `qhb_crude_route.md`, `qhb/crude_closing.py`, `qhb/uniform_t_int.py` and `uniform_t_int_out.txt`. Every step was checked by hand. The numerical constants were redone in certified interval arithmetic (mpmath `iv`, 30 digits), in `qhb/referee_iv_check.py`, which is committed with this report.

**Verdict: the argument is correct.** Together with §§1–4 (Part 1), the exact check for `t ≤ 59`, `QCode.hamming_bound_of_lloyd` and Rains' Theorem 15, it proves Zhang–Chen's Theorem 1 for every `t` without their S2–S8.
- I found no gap.
- The certified constants agree with the author's: `max Φ_∞ ≤ −0.144560`, `ε(60) = 0.122776`, `G₄(60) = 0.66080` and `G₅(60) = 0.60241`.
- The remarks below are minor.

## 8. Lemma 5

1. *Rewriting (1.2).* `r` counts in `S_s(2h − s)` iff `h ≥ (s+r)/2`, that is, `h ≥ k_r = ⌈(s+r)/2⌉`. Correct.
2. *Tail.* `w_{t−h}(N)/w_t(N) = ∏_{i<h} (t−i)/(3(N−t+1+i)) ≤ ∏_{i<h} (t−i)/R = F(h)`. Correct.
   Since `F(h+1)/F(h) = (t−h)/R ≤ t/R = 1/ρ`, `Σ_{h≥k} F(h) ≤ F(k) ρ/(ρ−1)`. For integer `h > t`, `F(h) = 0` (one factor is `t − t`), so letting `h` run on is harmless.
3. *Interpolation.* `d/du log F = ψ(t−u+1) − log R`.
   - `ψ(y) < log y` for `y > 0`, and `ψ` is increasing.
   - On `[0, t]`, the derivative is `< log(t+1) − log R < 0`, because `R ≥ 9t > t + 1`.
   - On `[s/2, (s+r)/2]`, it is `≤ ψ(t − s/2 + 1) − log R < log q̃`.
   - Integrating gives `F((s+r)/2) ≤ F(s/2) q̃^{r/2}`. The points used satisfy `(s+r)/2 ≤ k_r ≤ t` whenever the term is nonzero, so they lie in `[0, t]`.

   Correct. Only the monotonicity of `ψ` and `ψ < log` are used. No log-concavity beyond this is needed.
4. *Sum over `r`.* `Σ_r C(s,r) q̃^{r/2} = (1+√q̃)^s`. Correct.

**`E(s)`.** The pieces check out:
- `w_t(n)/w_t(n−1) = n/(n−t)`;
- `w_t(n−s)/w_t(n−1) = ∏_{i=0}^{s−2}(1 − t/(n−1−i))`, which has `s − 1` factors;
- `V ≤ w_t(n) ρ₀/(ρ₀−1)`;
- Corollary 3.

So `R(s) ≤ E(s)`. Correct.

## 9. Step 1 (`E(s)` decreases in real `n ≥ 6t − 1`)

- **Factors that decrease visibly.** `n/(n−t)`, `ρ₀/(ρ₀−1)`, `ρ/(ρ−1)`, `q̃` (hence `(1+√q̃)^s`), and `1/Λ(s)²`. The last holds because `ū_σ = t/(3n−5σ+2)` decreases in `n` and all factors `1 − 4ū_σ` are positive (Corollary 3).
- **The pairing.**
  - `F(s/2) ∝ M^{−s/2}` with `M = n − s − t + 1`, and `s/2 = (s−1)/2 + 1/2`.
  - For the factor `1 − t/m` with `m = n−1−i`, the log-derivative is `t/(m(m−t))`.
  - `m − t ≥ M` and `m ≥ M + t`, using `i ≤ s − 2`.
  - So the pair's log-derivative is `≤ t/(M(M+t)) − 1/(2M) = (t − M)/(2M(M+t)) ≤ 0` for `M ≥ t`.
  - `M ≥ 6t − 1 − 2t − t + 1 = 3t`.

  Correct.

## 10. Step 2 (`E(4)`, `E(5)` at `n₀ = 6t − 1`)

- **`s = 4`.**
  - `ρ₀ = 15` and `R = 3(5t−4)`.
  - The three factors `1 − t/(6t−2−i)` are each `< 5/6`.
  - `ρ/(ρ−1) = (15t−12)/(14t−12)` and `2⁴F(2) = 16t(t−1)/(9(5t−4)²)`.
  - `q̃ = (t−1)/(3(5t−4)) < 1/15`.
  - `Λ(4) = ∏_{σ≤3} (14t−1−5σ)/(18t−1−5σ)`.

  Monotonicity in `t`:
  - `t(t−1)/(5t−4)²` decreases, since `(2t−1)(5t−4) − 10t(t−1) = 4 − 3t < 0`;
  - each `Λ` factor increases, since the cross-difference is `4 + 20σ > 0`;
  - `(6t−1)/(5t−1)` and `(15t−12)/(14t−12)` decrease.

  So `E(4) ≤ G₄(T₀)` for `t ≥ T₀`. Correct.
- **`s = 5`.**
  - `R = 15(t−1)`.
  - Wendel's inequality, `Γ(x+a)/Γ(x) ≤ x^a` for `0 < a < 1` and `x > 0`, with `x = t − 3/2` and `a = 1/2`, gives `F(5/2) ≤ t(t−1)(t−3/2)^{1/2}/(15(t−1))^{5/2} ≤ t/(15^{5/2}(t−1))`.
  - `ρ/(ρ−1) = 15(t−1)/(14t−15)` decreases.
  - `q̃ = (t−3/2)/(15(t−1)) < 1/15`.

  Correct.
- **Certified values.** `G₄(60) ∈ [0.6608022626, 0.6608022627]` and `G₅(60) ∈ [0.6024127278, 0.6024127279]`. The note's values are `0.6609` and `0.6025`: rounded up, so harmless.

## 11. Step 3 (`E(s+2) ≤ E(s)` at `n₀`, `4 ≤ s ≤ 2t − 2`)

**The seven terms.**
- (1): the two new factors of the product, `≤ 2 log(1 − t/(n₀−s))`.
- (2): `log[ρ'(ρ−1)/(ρ(ρ'−1))] ≤ (6/t)/(ρ(ρ'−1)) ≤ 1/(12t)`, using `ρ, ρ' ≥ 9`. Note `R' = 3(5t−s−2) ≥ 9t` for `s ≤ 2t − 2`.
- (3): `2 log 2`.
- (4): `F_{s+2}((s+2)/2)/F_s(s/2) = (t − s/2) R^{s/2}/R'^{s/2+1}`, and `(s/2)log(R/R') ≤ 3s/R'`.
- (5): `q̃' ≤ q̃` iff `R ≥ 6(t − s/2 + 1)`, which holds since `6(t − s/2 + 1) ≤ 6t − 6 < 9t ≤ R` for `s ≥ 4`.
- (6): `ū` increases in `σ`, giving `−4 log(1 − 4t/(18t−6−5s))`.

All correct.

**The error terms in `Φ ≤ Φ_∞(s/t) + 7.367/t`.** I recomputed each one.

| Term | Bound |
|---|---|
| 1 | `(5t−1−s)/(6t−1−s) ≤ (5t−s)/(6t−s)`; no error |
| 2 | `1/(12t)` |
| 4 | `log(1 + 2/(5t−s−2)) ≤ 2/(3t)`, since `5t − s − 2 ≥ 3t` |
| 5 | `s/(5t−s−2) − s/(5t−s) = [x/(5−x)]·2/(5t−s−2) ≤ (2/3)(2/(3t)) = 4/(9t)` |
| 6 | `q' = q_∞(1+δ)` with `δ = 2/(5t−s−2)`, so `2log(1+√q') − 2log(1+√q_∞) ≤ 2(√q'−√q_∞) ≤ √q_∞ δ ≤ 15^{−1/2}·2/(3t)` |
| 7 | the actual term minus `−4 log((14t−5s)/(18t−5s))` is `≤ −4 log(1 − 6/(14t−5s))`, since the `18t` part is negative; with `14t − 5s ≥ 4t + 10` this is `≤ 4·6/(4t+4) ≤ 6/t` |

The sum of the constants is `7.36657703…` (certified), which is `≤ 7.367`.

**`max Φ_∞` on `[0,2]`, certified.**
- The monotone split holds: `(5−x)/(6−x)` and `q_∞ = (2−x)/(6(5−x))` (derivative `−1/(2(5−x)²)`) decrease, while `x/(5−x)` and `−4log(1 − 4/(18−5x))` increase.
- With 4000 intervals and interval arithmetic: `max Φ_∞ ≤ −0.1445604842…`, attained in interval 2115 (`x ≈ 1.06`).
- `ε(60) = 0.1227762839…`.
- So `Φ < 0` for every `t ≥ 60`.

As a further, independent check, the *actual* `Φ(t, s)`, not `Φ_∞`, is negative for every `60 ≤ t ≤ 400` and `4 ≤ s ≤ 2t − 2`, with maximum `−0.11819` at `t = 60, s = 66`. This is in interval arithmetic and consistent with the bound.

**Conclusion of §7.** For `s ≥ 4`, parity gives `E(s) ≤ E(4)` or `E(s) ≤ E(5)`, and both are `< 0.661`. The bases `s ≤ 3` are §4, which needs `t ≥ 3` for `s = 3`, so this is fine for `t ≥ 60`. Correct.

## 12. The exact check for `t ≤ 59`

- **What it computes.** `uniform_t_int.py` builds `t!·C(x+c, j)` as integer polynomials in `x = n − n₀`, with `c = n₀` or `n₀ − s`, and from them:
  - `t!·V`;
  - `t!·L = Σ_k Σ_m (−1)^m 3^{k−m} C(s,m) t!C(n−s, k−m)` (the Krawtchouk sum);
  - `t!·B`, with the weight `Σ_r C(s,r)[s+r+2j ≤ 2t]`.

  It tests `s = 1, …, 2t` and requires every coefficient of `(t!)²(L² − VB)` to be `≥ 0`. That suffices for all integers `x ≥ 0`.
- **Is the polynomial right?** I evaluated it at `x = 0, …, 11` for all `t ≤ 8` and all `s`. It equals `(t!)²(L² − VB)` computed directly from the definitions (my independent `L`, `V` and the Lean-form `B`), with no mismatch.
- **Rerun.** `t = 1, …, 20` and `t = 57, 58, 59`: all report "all coefficients >= 0". This is consistent with `uniform_t_int_out.txt`. I did not rerun `21 ≤ t ≤ 56`.

## 13. The combination covers all `n`

`QCode.hamming_bound_of_lloyd` needs (★) for `1 ≤ s ≤ min(2t, n)`, and (★) holds for `n ≥ 6t − 1`.

For `n < 6t − 1`, Rains (arXiv:quant-ph/9611001v2), Theorem 15, verbatim: "If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and d ≤ 2m + 2 for l = 5". With `d = 2t + 1`:
- `l < 5` forces `m ≥ t`, so `n ≥ 6t − 1`;
- `l = 5` forces `m ≥ t`, so `n ≥ 6t + 4`.

So no `((n, K ≥ 2, 2t+1))` code exists with `n < 6t − 1`, and Zhang–Chen's hypothesis `K > 1` makes those `n` vacuous. `d = 2t + 2` follows by monotonicity.

**One caveat on provenance.** Rains states Theorem 15 with the words "Also from [6]". The proof is in [6], his shadow paper on additive codes, together with his remark, made for Theorem 14, that "the proof makes no assumptions of integrality, so carries over directly". This is the standard citation and Zhang–Chen use it too. But a fully self-contained proof would have to re-derive it for general codes, as the library does by exact shadow certificates for `t = 1, 3` only.

## 14. Remarks and requested changes

1. Replace "`G₄(60) = 0.6609`, `G₅(60) = 0.6025`" by the certified enclosures, or keep them as stated upper bounds. Cite the interval check (`qhb/referee_iv_check.py`) in addition to the 60-digit decimal script. The decimal script is fine in practice, but it is not certified: it adds a fixed slack of `10⁻⁴⁰` after correctly rounded operations.
2. In Lemma 5, step 3, state that `ψ` is increasing. It is used for the bound on `[s/2, (s+r)/2]`.
3. In §7, Step 3, state `ρ' ≥ 9` explicitly, from `R' = 3(5t−s−2) ≥ 9t`.
4. Add the provenance note on Rains' Theorem 15 (§13 above).
5. **For Lean**, the weak point is unchanged: `t ≤ 59` by degree-`2t` polynomial sign checks. The analytic part (§§5, 7) is standard real analysis plus finitely many rational bounds on `log` and `√`.

**Not checked:**
- the exact check for `21 ≤ t ≤ 56`, which I did not rerun (I did check that the script is correct and reran 23 values of `t`);
- `crude_closing.py`'s sanity test;
- Zhang–Chen's own supplement.
