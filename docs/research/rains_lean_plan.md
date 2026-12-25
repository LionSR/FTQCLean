# Plan: Lean proof of Rains' length bound for every `t` (closed-form certificate)

Target:
`QCode.six_mul_sub_one_le_card_all : 1 ≤ t → 2 ≤ finrank ℂ Q → DistGE Q (2t+1) → 6t − 1 ≤ card ι`.
Paper proofs: `rains_w_family.md` (the `w` and `wS` families) and `qhb_crude_route.md` §12 (7)–(8).

## 0. Shape of the proof (independent of the route)

1. **Integer weights.** Take `wB := v` and `wS := u` (`2^{n−1}` times the paper weights), where
   * `v_{2m} = 2^{2t−1}(2t−m)(3t−1−m)!/(t−m)!` and `v_{2m+1} = 2^{2t−1}(6t−4−m)(3t−2−m)!/(t−1−m)!`;
   * `u_j = 2^{2t−1}(2t−1)! c_{2t−j}`, as in §12 (8).

   Both are defined through `Nat.factorial` or `descFactorial`, and are zero beyond `2t`.
2. **Two transform identities**, for `i ≤ n = 6t − 2` (in fact for every `i`), in `ℤ`:
   * (IB) `Σ_{j ≤ n} v_j K_j(i) = 2^{n−2} (Dp(i) + Dm(i))`;
   * (IS) `Σ_{j ≤ n} u_j K_j(i) = 2^{n−2} (Dp(i) − Dm(i))`.

   Here `K_j(i) = krawtchouk 3 n j i = coeff j ((1+3X)^{n−i}(1−X)^i)`.
3. **Evaluation of the weights.** By (IB) and (IS), `shadowLPWeight n (n−1) v u i = 2^{n−1} (E_i − v_i)`,
   where `E_i` is `Dm(i)` for even `i` and `Dp(i)` for odd `i`. The facts used:
   * `E_i − v_i = W_i`, which is algebra on factorials (Step 1 of the paper);
   * `W_i ≥ 0`, `W_0 > 0`;
   * `v_j = 0` for `j ≥ 2t + 1`, `u_j ≥ 0`.

   About 200 lines.
4. **Lift to `n < 6t − 2`.** Prove once a general lemma for `liftB m` and `liftS m`:
   `shadowLPWeight n (n−1) (liftB m wB) (liftS m wS) l = Σ_k C(m,k) shadowLPWeight (n+m) (n+m−1) wB wS (l+k)`.
   It follows from two polynomial identities:
   * `Σ_k C(m,k) K^{(N)}_j(i+k) = 2^m Σ_k C(m,k) K^{(n)}_{j−k}(i)`, from
     `(1+3z)^{N−i−k}(1−z)^{i+k}` summed against `C(m,k)`, which gives `(2+2z)^m`;
   * `Σ_k C(m,k)(−1)^{i+k} K^{(N)}_j(i+k) = (−1)^i 4^m K^{(n)}_{j−m}(i)`, which gives `(4z)^m`.

   Polynomial-level only. About 150 lines. Then `not_distGE_of_lift` with any `m` (no `decide`),
   for every `n ≥ 1`, and `n = 0` is trivial.
5. **Final theorem.** About 50 lines.

Steps 0, 3, 4 and 5 come to **about 450 lines, low risk**. The routes differ only in (IB) and (IS).

## Routes for (IB) and (IS)

### (a) Power series and the substitution `z = −s/(4+3s)` — **recommended**

Mathlib has what the paper proof needs:
* `PowerSeries.subst` with `substAlgHom` (a ring homomorphism, so products and inverses of units
  are transported);
* `PowerSeries.derivative_subst` (chain rule);
* `PowerSeries.invOneSubPow` (`(1−X)^{−d}` with binomial coefficients);
* `PowerSeries.expand` (`X ↦ X²`).

Pieces:
1. **Change of variables for coefficients (CoV).** For `φ = X · c` with `c` a unit and every power
   series `G`: `coeff m G = coeff m (G.subst φ · φ' · c^{−(m+1)})`.
   * *Proof.* `coeff m (G.subst φ)` depends only on `trunc (m+1) G` (`coeff_subst'`). So reduce to
     `G = X^k`, `k ≤ m`. Then the coefficient is `coeff (m−k) (c^{j+1} + X·(c^{j+1})'/(j+1))` with
     `j = k − m − 1`. This is `a_N (1 + N/(j+1)) = 0` for `N = m − k > 0`, and `1` for `k = m`.
     Negative powers of `c` are powers of the unit `c⁻¹`.
   * About 200 lines. This is the only genuinely new analytic lemma.
2. **Left side as a coefficient.** `Σ_j v_j K_j(i) = (2t−1)! coeff (2t) (B · (1+3X)^{n−i}(1−X)^i)`,
   where `B = P(X) · expand 2 (invOneSubPow (2t+1))` and `P` is the cubic. The coefficient
   formula for `B` uses `invOneSubPow` and the two binomial sums. About 120 lines.
3. **Substitution.** Apply CoV with `φ = −X/(4+3X)`. The factors map as:
   * `(1+3z) ↦ 4/(4+3s)`;
   * `(1−z) ↦ 4(1+s)/(4+3s)`;
   * `(1+z) ↦ 2(2+s)/(4+3s)`.

   Each is a `ring`/`field_simp` identity of power series with unit denominators. About 120 lines.
4. **Right side as a coefficient.**
   * Split `i` by parity. Then `(1+s)^{i−2t−1}` is `(1+y)^q · (1+s)^ε` with an integer `q` and
     `y = s(2+s)`.
   * Apply CoV with `ψ = X(2+X)` to `[y^{2t−1}](1+y)^q = Ring.choose q (2t−1)`.
   * The products `∏ (i − 2k)` are `2^{2t−1}(2t−1)!` times such binomials.
   * Remove the factor `i` by "integration by parts" in coefficient form:
     `coeff m (X · A') = m · coeff m A`.

   About 200 lines, half for each of `Dm` and `Dp`.
5. **The cubic identities** `R = 4(Q_p + Q_m)` and `−s R_S = 4(Q_p − Q_m)`: `ring`. About 40 lines.

Estimate for (IB) and (IS): **about 700 lines**. Total **about 1150 lines**.

*Main risk.* The `HasSubst` and `subst` API. Concretely:
* coefficient bookkeeping with units in `ℚ⟦X⟧`, then transfer to `ℤ`;
* negative powers, which have to be units;
* the step from `trunc` to `subst`.

`derivative_subst` and `coeff_subst'` remove the worst part. Mitigation: work over `ℚ` and cast
at the end.

### (b) Recurrence in `i`

`kp_recurrence` is a recurrence in the degree `j`, not in `i`. The dual three-term recurrence
(in `i`) turns multiplication by `j` into a second-order difference operator in `i`. But `v_j` is
hypergeometric with two different parity ratios, not polynomial in `j`. So the transform of `v`
satisfies no short recurrence that follows from Krawtchouk's.
* The right side `Dp + Dm` is a sum of two step-2 hypergeometric terms in `i`. A common recurrence
  has order at least 4, and the coefficients would have to come from somewhere, in effect from
  route (a) or (c).

**Not viable as a standalone route.** Main risk: no recurrence to start from.

### (c) WZ / Zeilberger certificates

* The sum is double (`v_j` times the inner sum of `K_j(i)`), and `v_j` has two parity regimes.
* Creative telescoping must handle the sum over `j` in each parity class, with symbolic `t`, `i`
  and the summation variables. The rational certificates would be large; Maxima's `zeilberger`
  is in the matching-growth container.
* Lean then needs `field_simp`/`ring` on big rational functions in 3–4 variables, plus
  boundary terms and the `Nat`-subtraction edges of factorials.
* The right side is not hypergeometric in `i` (a sum of two parity-split terms). So one first
  needs (IB) with `Dp` and `Dm` separated, which the paper proof does not give term by term.

Estimate **800–1500 lines**, uncertain. Main risk: certificates may not exist in usable size, and
the `Nat`/parity boundary bookkeeping.

### (d) Induction on `t`, or a direct closed form

`n = 6t − 2` moves by 6, all products change length, and `v` changes at every index. I see no
inductive structure. A basis expansion `K_j(i) = Σ_l (−4)^l 3^{j−l} C(n−l, j−l) C(i, l)` turns
(IB) into `2t + 1` single-sum identities in `j`, each needing its own closed form (Zeilberger
again). **Not viable.**

## Recommendation

Route (a), in this order:
1. The CoV lemma, as a standalone `ForMathlib/PowerSeries/ChangeOfVariables.lean`. It is the risk,
   so do it first, about 200 lines.
2. The lift lemma (step 4 of §0), which removes the `decide` dependence and is low risk.
3. (IB), then (IS).
4. The assembly.

**About 1150 lines in total**, in 4–5 modules. I recommend a report after the CoV lemma: if the
`subst` API costs more than 300 lines there, I would switch to a polynomial-only CoV, specialised
to rational kernels of the form `X^a (1+X)^b (1−X)^c (1+3X)^d · poly` (clearing denominators).

## Status (Lean, branch `claude/tcount-lower-bounds-lean`)

Done. Every module below builds with warnings as errors, without `sorry`, and its main theorem
uses only the standard axioms. 781 lines in total.

| Module | Lines | Content |
|---|---|---|
| `ForMathlib/PowerSeries/ChangeOfVariables.lean` | 144 | `coeff_eq_coeff_subst` (change of variables in coefficients) |
| `Quantum/Code/RainsLift.lean` | 211 | `shadowLPWeight_lift`, `not_distGE_of_lift_le` (transport to every `n ≤ N`) |
| `ForMathlib/PowerSeries/BinomialSubst.lean` | 94 | `binomialSeries_ode`, `eq_of_ode`, `binomialSeries_subst` (`B_r ∘ X(2+X) = B_{2r}`) |
| `Quantum/Code/RainsKernel.lean` | 191 | `prod_dm`, `prod_dp`, `coeff_mul_a`, `rhs_identity`, `hR_plus`, `hR_minus` |
| `Quantum/Code/RainsLHS.lean` | 139 | `coeff_lhs_eq` (left side after `X ↦ −X/(4+3X)`) |

Left, about 280 lines:

* **D1.** The coefficients of `E = ((1−X²)^{2t+1})⁻¹`:
  * `E = expand 2 ((mk 1)^{2t+1})` (`eq_inv_iff_mul_eq_one`, `mk_one_mul_one_sub_eq_one`), so
    `e_{2l} = C(2t+l, 2t)` and `e_{2l+1} = 0` (`coeff_expand`, `mk_one_pow_eq_mk_choose_add`).
  * Then, for `j ≤ 2t`, `v_j = 2^{2t−1}(2t−1)! coeff_{2t−j}(Pb · E)` with `Pb = t + (5t−3)X + tX² − (3t−3)X³`.
    The same holds for `u_j` with `P_u = 3(t−1)X + 2tX² − 3(3t−1)X³`.
  * Integer weights: `v_{2m} = 2^{2t−1}(2t−m)·desc(3t−1−m, 2t−1)`,
    `v_{2m+1} = 2^{2t−1}(6t−4−m)·desc(3t−2−m, 2t−1)`, `u_{2m} = 2^{2t−1}(t−m)·desc(3t−1−m, 2t−1)`,
    `u_{2m+1} = 2^{2t−1}·3m·desc(3t−2−m, 2t−1)`.
  * The binomial identities needed: with `A = C(2t−1+l, l)` and `B = C(2t−1+l, l−1)`, Pascal
    and `2t B = l A`.
* **D2.** Chaining:
  * `Σ_j v_j K_j(i) = 2^{2t−1}(2t−1)! coeff_{2t}(Pb E kgen)` (`coeff_mul`, `krawtchouk_eq_coeff`);
  * then `coeff_lhs_eq` (the cubic `Rr` equals `R₊`, resp. `R₋`, by `ring` after pushing `C`);
  * then `rhs_identity` with `hR_plus` (`ε = 1`), resp. `hR_minus` (`ε = −1`), `κ₁ = 10 − 11t`
    and `κ₂ = 2 − t`;
  * then `prod_dm` and `prod_dp`.

  This gives `Σ v K = 2^{n−2}(Dp + Dm)` and `Σ u K = 2^{n−2}(Dp − Dm)`.
* **D3.**
  * `Dm(2m) = 2^{2t−1}(5t−4m)·desc(3t−1−m, 2t−1)` and
    `Dp(2m+1) = 2^{2t−1}(15t−10−4m)·desc(3t−2−m, 2t−1)`, from `descFactorial_eq_prod_range`.
  * Hence `shadowLPWeight n (n−1) v u i = 2^{n−1}(E_i − v_i) ≥ 0` (closed form
    `3(t−m)·2^{2t−1}·desc`, resp. `(9t−6−3m)·2^{2t−1}·desc`), and it is `> 0` at `i = 0`.
  * Finally `not_distGE_of_lift_le` gives `six_mul_sub_one_le_card` for every `t`.
