# Referee report: Zhang–Chen, arXiv:2606.15558v1, "Degeneracy Cannot Violate the Quantum Hamming Bound"

**Referee.** An independent referee in another session. It is an AI session. I read the
arXiv PDF with pdftotext: the main text and Supplementary Material S1–S8 in full. I checked every step by hand and by
exact computation. The scripts are in `docs/research/scripts/referee_zhang_chen/`. They use exact integers and
fractions, and sympy for the certificates. The text of the paper is treated as data.

## Verdict

**I found no error in the proof of Theorem 1.**

The theorem says: every exact qubit subspace code `((n, K, d))` with `K > 1` satisfies `K V_t(n) ≤ 2^n`, where
`t = ⌊(d−1)/2⌋`. The proof rests on three parts.

1. **The Li–Xing linear-programming reduction.** I re-derived it myself from Rains's enumerators.
2. **Rains's length bound `n ≥ 6t − 1` for `K > 1`.** This is Rains, "Quantum shadow enumerators", Theorem 15. It is a
   published result and is used by Grishin–Zabokritskiy as well. It is the only external input that I did not re-prove.
3. **The inequality `R_{n,t}(s) = V_t(n) c_t(n,s) / L_t^{(n)}(s)² ≤ 1`** for `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`, together with
   `L_t^{(n)}(i) > 0` for `i ≤ 2t`. Every step of its proof checks out:
   * by hand, for Lemmas 1–4, length monotonicity, the step in `s` and the node–edge identities;
   * exactly, for all `t ≤ 30` for every intermediate claim, and for `t ≤ 40` for the low-support families;
   * symbolically, for all four certificates and the five closed-form identities.

The problems I found are minor: presentation, and one inconsistency in how the lemmas are named.

**What the result does not cover:**
* subsystem codes, approximate codes and entanglement-assisted codes; the paper says so;
* the case `K = 1`.

"Exact binary quantum subspace code" is the standard class of general qubit codes `((n, K, d))`, with any `K`, not only
powers of 2. It does not narrow the class.

## The reduction (S1): no error found

**My derivation.** Rains's enumerators are `A_i = K^{−2} Σ_{wt E = i} |tr EP|²` and `B_i = K^{−1} Σ tr(EPE†P)`. They
satisfy `A_i ≥ 0`, `B_i ≥ 0` and `A_i = B_i` for `i < d` (from Knill–Laflamme), and the MacWilliams identity
`A_i = (K 2^n)^{−1} Σ_j P_i(j) B_j`. I checked this normalization on the code `[[5,1,3]]`.

So for `f = Σ f_i P_i` we have `Σ_i f_i A_i = (K 2^n)^{−1} Σ_j f(j) B_j`. Assume:
* `f_i ≥ 0` for all `i`;
* `f_i > 0` on a set `S ⊆ {0, …, d−1}`;
* `f ≤ 0` outside `S`.

Then `Σ_{i∈S} f_i A_i ≤ (K 2^n)^{−1} Σ_{j∈S} f(j) A_j ≤ (λ / (K 2^n)) Σ_{i∈S} f_i A_i`, with
`λ = max_S f(j)/f_j`. This gives `K ≤ 2^{−n} λ`, which is the paper's (S5). The argument holds for every `K`, not only
powers of 2.

**The choice of f.** The paper takes `f_i = L_t(i)²`.
* `f(s) = 4^n c_t(n, s)` is the identity (S4). I checked it exactly for all `n ≤ 12`, all `t` and all `s`.
* `f(s) = 0` for `s > 2t`.
* `f(0)/f_0 = 4^n / V_t`.
* So the bound is `K ≤ 2^n / V_t` exactly when `R ≤ 1` on `1 ≤ s ≤ 2t`. This step is correct.

## Lemmas and steps

| Item | Verdict | Check |
|---|---|---|
| Lemma 1 (shell-tail bounds S10–S12) | no error found | by hand |
| Lemma 2 (normalized intersections increase with radius) | no error found | by hand: the type decomposition (S16) and the reduction to (S18). With `m ≥ 2t − 1` the term `w_{r−p}(N)` cannot vanish when `r ≥ 1`, so no division by zero occurs |
| Lemma 3 (first zero of `P_t(x; N)` is above `2t − 1` for `N ≥ 6t − 3`) | no error found | by hand: the Jacobi matrix from the three-term recurrence of the quaternary Krawtchouk polynomials, Weyl's inequality, the monotonicity in `N`, and `(8t−3)² − 12(t−1)(5t−1) = 4t² + 24t − 3`. The partial fractions with positive weights and `P_{t−1}/P_t = −(t/4) π_{t−1}/π_t` are also right |
| Lemma 4 (comparison of volume and Lloyd ratios) | no error found | by hand |
| Length monotonicity (S27–S30) | no error found | by hand: the recursions, and `y ≤ x ≤ z ⇒ (1+3x)(1+3y) ≤ (1+3z)²` |
| Separation identities (S31), (S32) | no error found | by hand (difference `= A_{t,t}`), and exactly for `t ≤ 30` |
| (S33), and the reduction of (S36)–(S37) to `C_s/I_s ≤ T_{t,s}` | no error found | by hand, including `8U − 16U² = 1/T` |
| Bound on `u_s` (S34–S36) | no error found | by hand (degree recurrence, `12D − 20y + 4 ≥ 32j`, `Q ≤ M/4`), and exactly for `t ≤ 30` |
| Node–edge decomposition (S38)–(S44) | no error found | exactly for `t ≤ 30`, all `s` |
| (S45) `B_e² = γ_e D_{e−1} D_{e+1}` and (S46) `B_0 = D_1/(s+1)` | no error found | symbolically by hand, and exactly for `t ≤ 30` |
| Local bounds `α ≤ A`, `β ≤ B`, `γ ≤ G`, `β_0 ≤ H` (S47–S54) | no error found | the closed forms by hand, and every instance for `t ≤ 30` |
| Charging (S52)–(S53) and the odd endpoint | no error found | by hand. Every edge `e ≢ s (mod 2)` has neighbours `e ± 1` that are nodes; the node `c = 1` receives the special edge `e = 0` and half of one ordinary edge |
| Certificates P1–P4 (S56–S65) | no error found | rebuilt with sympy from (S48), (S50), (S51), (S54) and `T`: 15, 105, 35 and 207 terms, all positive. The constant terms and the denominators agree with the paper |
| Low-support families `s = 2, 3, 5` (S66–S77) and their explicit values | no error found | exact formulas for `t ≤ 40`, bounds `C/I ≤ F_s ≤ T`, the derivations of `F_s` by hand, and (S69), (S73), (S77) symbolically |
| Terminal family `r = 1` (S78), (S79) | no error found | exactly, and symbolically |
| Starting values (S81)–(S83) | no error found | (S81) derived by hand; (S82) and (S83) checked exactly and symbolically |
| The covering of `2 ≤ s ≤ 2t − 1` by the six regions | no error found | by hand |
| Rains's bound `n ≥ 6t − 1` for `K > 1` | external, published | Rains, quant-ph/9611001, Theorem 15: `d ≤ 2m + 1` for `n = 6m − 1 + l`, `l < 5`, and `d ≤ 2m + 2` for `l = 5`. So `t ≤ ⌊(n+1)/6⌋`. In the arXiv version the proof refers to Rains's "Shadow bounds for self-dual codes" |

**The key inequality directly.** For every `t ≤ 8` and every `6t − 1 ≤ n ≤ 200`:
* `max_s R_{n,t}(s) ≤ 1/2`, with equality at `t = 1, n = 5, s = 2`;
* the maximum is always at `s = 2` and `n = 6t − 1`, and it falls toward about 0.38.
* `L_t^{(n)}(i)` never vanishes for `i ≤ 2t`.
* The margin is large.

## The small-n range, and what "exact subspace code" means

**Small n.**
* Below the Rains length the inequality is false. For every `t ≤ 8`, `R > 1` (or a Lloyd value is 0) for every
  `2t + 1 ≤ n` up to about `5t`. It first holds at about `5t` (for `t = 2, …, 8`: `n = 9, 14, 20, 25, 30, 35, 40`).
  Script: `below.py`.
* So the proof needs Rains's theorem. The margin between about `5t` and `6t − 1` is the slack.
* This is also why Li–Xing's argument alone was only asymptotic, and why Dallas–Andreadakis–Lidar's numerical approach
  was conditional.
* No code with `K > 1` exists below `6t − 1`, so nothing is left uncovered there.

**The class of codes.**
* "Exact" means the Knill–Laflamme conditions hold exactly, "subspace" means not a subsystem code, and "binary" means
  qubits.
* `K` is arbitrary, and nothing assumes additivity or purity. This is the standard class of the question since Gottesman.
* `K > 1` enters only through Rains's bound. For `K = 1` the Knill–Laflamme distance is not finite, so that case is
  outside the question.

## Minor points (no effect on correctness)

1. **The lemmas are named inconsistently.** The main text's "Lemma 2 (Ratio sandwich)", with `m ≥ 6t − 2`, combines
   SM Lemma 2 (`m ≥ 2t − 1`) and SM Lemma 4 (`m ≥ 6t − 2`). The SM's own Lemma 2 is a different statement. The text
   should say which is which.
2. **(S47) skips the condition `q < 1`.** It uses Lemma 1 with `q = q_c ≤ q_N < 1/3`. That is fine, but the text should
   say so.
3. **Rains's theorem is cited from the arXiv version, whose proof refers to another manuscript.** The text should cite
   the published version (IEEE Trans. Inf. Theory 45, 1999) or Rains's "Shadow bounds for self-dual codes".
4. **The remark on why `K > 1` is needed is informal.** The real role of `K > 1` is Rains's bound. The text should say
   so.
5. **The certificates depend on an "accompanying exact-arithmetic script", which I did not have.** I rebuilt them
   independently, so this is not a gap.

## Grishin–Zabokritskiy, arXiv:2610.30088v2

* **Scope.** They cover the same class and more: every integer local dimension `p ≥ 2`, `K > 1`, exact codes, `d = 2t+1`
  and `2t+2`, and the whole rounded Yu–Lai–Oh family `0 ≤ e ≤ t`. The case `e = 0` with `p = 2` and odd `d` is
  Zhang–Chen's Theorem 1. The two agree on scope: exact subspace codes with `K > 1`, and no purity or additivity.
* **Independence.**
  * They state: "our proof does not use their result."
  * Their key inequality is `K f(0) ≤ p^n E f(X)` for polynomials of degree below `d` that are nonnegative on the grid.
    It is proved by a grid-minimum and root-region analysis, and for `p = 2` they also give a direct proof with the
    Yu–Lai–Oh polynomial. Zhang–Chen use the squared Lloyd polynomial and the intersection identity. So the two proofs
    of the decisive inequality are different.
  * They share the framework: Rains's enumerators and the LP theorem, and Rains's length bound (their Theorem 15
    citation, "`n ≥ 6t − 1 + 5σ`") for `p = 2`. They also use the Singleton bound and the integrality of `K`.
  * So the two proofs are independent in their combinatorics, but **not independent of Rains's Theorem 15 for qubits**.
    An error there would affect both.
* **Not refereed.** I did not referee their 180 pages. I read the abstract, §§1–2 and the passages where Rains and
  Zhang–Chen are cited.

## What I did not do

* I did not check Rains's Theorem 15 itself. It is published and widely used.
* I did not referee Zhang–Chen's `q ≥ 3` paper (arXiv:2606.22538), and not Grishin–Zabokritskiy beyond the points above.
* My exact computations cover `t ≤ 30` (`t ≤ 40` for the low-support families). For larger `t` I rely on the uniform
  algebraic arguments. I checked those by hand and symbolically, and they hold for every `t`.

## Scripts

All are in `docs/research/scripts/referee_zhang_chen/`:
* `ratio.py`: identity (3), the values of `R`, and the Lloyd values that must not vanish;
* `steps.py`: every intermediate claim of S4–S6 at `n₀ = 6t − 1`; the run for `t ≤ 30` is in `docs/research/scripts/referee_zhang_chen/steps30.log`;
* `certs.py`: the certificates P1–P4;
* `lowsupport.py`: S8;
* `below.py`: the range below the Rains length.
