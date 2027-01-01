# Qutrit shadow-LP certificates: exact data and the closed-form ansatz

Status: **computation done for `t ≤ 10` (not 15: time box); verdict negative.**
No qubit-style closed-form
certificate appears, and the simplest family that fits the small cases provably dies at `t = 12`.
The question was whether the
residue method of the qubit proof gives a closed-form qutrit certificate.

## 1. Setting

- Codes: `((n, K ≥ 2, d = 2t + 1))_3`, with `c = q² − 1 = 8`. In Rains' normalisation:
  - "B rows": `K ∑_i A_i K_j(i) − 3ⁿ A_j`, which is `= 0` for `j < d` and `≥ 0` for `j ≥ d`;
  - "S rows": `∑_i (−1)^i 2^{n−i} K_j(i) A_i ≥ 0` for all `j`, the qudit shadow
    (`QCode.quditShadow_lp`);
  - `A_0 = 1`, `A_i ≥ 0`.
- A certificate is a Farkas vector `y`:
  - `y` is free on the equality rows and `≥ 0` on the others;
  - its weights `w_i = −∑_k y_k M_{k,i}` satisfy `w_i ≥ 0` for `i ≥ 1` and `w_0 > 0`.
- Solver: `qhb/qutrit_exact.py`.
  - Exact phase-1 simplex with fraction-free (Bareiss) integer pivoting on numpy object arrays,
    100–1000× faster than the old Fraction simplex: `n = 35` takes about 80 s.
  - It reproduces the `t = 4, 5` results of `qhb_qudit.md` §6.
- Ansatz test: impose `w_i = 0` for `i > I`. To do this, make `A_i` sign-free for `i > I` in
  the primal; the Farkas vector of that program then has `w_i = 0` there.

## 2. Exact thresholds (`K = 2`)

`n_max` is the largest infeasible length; the program is feasible at `n_max + 1`.

| `t` | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| `n_max` | 8 | 12 | 17 | 21 | 26 | 31 | 35 | 40 | 44 |
| `⌊9t/2⌋ − 1` | 8 | 12 | 17 | 21 | 26 | 30 | 35 | 39 | 44 |

So `n_max ≥ ⌊9t/2⌋ − 1` for every `t ≤ 10`, with `+1` at `t = 7, 9`. This is a numerical
table only; nothing here proves it for all `t`.

## 3. Certificates with `w_i = 0` beyond `I`

Each row records the smallest `I ∈ {2t, 2t+1, 2t+2}` for which a certificate exists at
`n = ⌊9t/2⌋ − 1` (this is `n_max − 1` at `t = 7, 9` and `n_max` otherwise), and its support.

| `t` | `n` | smallest `I` | rows `B_j ≥ A_j`, `j ≥ d` | shadow rows |
|---|---|---|---|---|
| 2 | 8 | 4 | – | `S_0` |
| 3 | 12 | 6 | – | `S_0` |
| 4 | 17 | 8 | `j = 10` | – |
| 5 | 21 | 10 | `j = 12` | `S_3` |
| 6 | 26 | 13 | `j = 14` | – |
| 7 | 30 | 15 | `j = 16` | – |
| 8 | 35 | 17 | `j = 18` | `S_0` |
| 9 | 39 | 18 | `j = 20, 23` | `S_10` |
| 10 | 44 | 21 | `j = 22, 23` | `S_1` |

`t = 11..15` were not run: one exact solve takes about 10 minutes at `t = 10` (`n = 44`), and the
container ran out of memory with the build running alongside. The supports already vary too
much for a pattern.

The support changes from `t` to `t`:
- the extra rows are `j = 2t + 2` and, from `t = 9`, a second one (`23` at `t = 9, 10`);
- the shadow rows are absent, `S_0`, `S_3`, `S_10`, `S_1`;
- the cutoff is sometimes `2t` and sometimes `2t + 1`.

The certificates printed are vertices of the dual. Others may exist; a support-minimising dual
was not computed.

## 4. The shadow-free family, and why it ends

At `t = 4, 6, 7` the certificate uses no shadow row and one row `B_{2t+2} ≥ A_{2t+2}`. Then
`w_i = −K G(i) + 3ⁿ y_{B,i}`, with `G(i) = ∑_j y_{B,j} K_j(i)` a polynomial in `i` of degree
`2t + 2`. Since `w_i = 0` for `i > I`, `G` vanishes on `(I, n] \ {2t + 2}`, so it is a product:

- `t = 4, n = 17`: `G ∝ (i+2)(9i−100)(i−9) ∏_{k=11}^{17}(i−k)`;
- `t = 6, n = 26`: `G ∝ (9i² − 61i − 819) ∏_{k=15}^{26}(i−k)`;
- `t = 7, n = 30`: `G ∝ (3i² − 13i − 520) ∏_{k=17}^{30}(i−k)`.

The cofactor has degree `4t + 4 − n` and, for `t = 6, 7`, is an irreducible quadratic: it is
fixed by the LP vertex, not by a visible rule. More importantly, `G` needs `n − 2t − 2` roots
with degree only `2t + 2`. So this family exists only for `n ≤ 4t + 4`. At
`n = ⌊9t/2⌋ − 1` it is dead from `t = 12` on (`n − 2t − 2 = 27 > 26` at `t = 12`).

A certificate at `n ≈ 4.5t` for every `t` must therefore use more and more rows `B_j ≥ A_j` or
shadow rows as `t` grows. With shadow rows the tail condition is
`K G(i) + (−1)^i 2^{n−i} H(i) = 0`, where `H = ∑_j y_{S,j} K_j`. This is an exponential
polynomial, not a polynomial, so the residue/product method of the qubit proof does not apply:
for `q = 2` the factor `(q − 1)^{n−i}` is `1`, and that is what made `g ± h` polynomials.

## 5. Verdict

- **No closed-form qutrit certificate in the qubit style.**
  - The qubit ansatz (`w = 0` beyond `2t`, `g ± h` products of linear factors) does not fit:
    - the shadow kernel carries `2^{n−i}`;
    - the certificates need rows `B_j ≥ A_j` above `d`, so `g` has degree above `d − 1`;
    - the supports vary with `t`.
  - The one clean family (shadow-free, one extra row) has non-rational cofactors and provably
    stops at `t = 12`.
- **The length bound itself looks true**: `n_max ≥ ⌊9t/2⌋ − 1` for `t ≤ 10`. But a proof
  for every `t` would need an asymptotic argument (a Delsarte-type LP bound for the
  quantum/shadow program), not a finite pattern. That is research-level, with no route in sight.
- **Recommendation.** Do not pursue a closed-form qutrit certificate. For `q = 3`, the crude
  route needs either:
  - a different LP polynomial than `L²` near the threshold (as in Zhang–Chen,
    arXiv:2606.22538, not read here), which would make the crude inequality hold from
    `n ≥ 4t + 1` (quantum Singleton); or
  - a separate argument for `4t + 1 ≤ n < 4.5t`.

  For a finite-`t` qutrit result, the exact vertices printed by `qhb/qutrit_exact.py` are
  integer certificates (after clearing denominators). They could be checked in Lean the way the
  qubit `RainsGeneral*` certificates are, once a qudit exclusion lemma with shadow rows is
  stated.

Scripts: `qhb/qutrit_exact.py` (solver, thresholds, ansatz option `I`). Factorisations were
done with sympy from the printed vertex.
