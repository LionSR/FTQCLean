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
