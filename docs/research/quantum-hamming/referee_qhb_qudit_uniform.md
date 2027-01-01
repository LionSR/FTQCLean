# Referee report: the crude inequality for qudits, uniformly in `q ≥ 5` (`qhb_qudit_uniform.md`)

Date: 2026-12-25. Reviewed: `docs/research/quantum-hamming/qhb_qudit_uniform.md` (§§1–8), with `qhb_qudit.md` §1
and the scripts `qhb/qudit_uniform*.py`, all on `claude/eager-pasteur-1slsni`. My independent
scripts are in `qhb/referee_qudit/`:
- `truth.py`: exact checks of Lemma 3_c, the `B` identities, (S) itself, and the crude ratio;
- `star.py`: my own recomputation of the closed-form margins of (*), both regions, and a sweep
  in `c`;
- `thetacheck.py`, `closedtheta.py`: the pairing bounds against the true `θ = N(M−1)/N(M)`.

**Verdict: correct.** The crude inequality `V B_q(n,s) ≤ L(s)²` holds for every `q ≥ 5`, `t ≥ 1`,
`n ≥ 4t + 1` and `1 ≤ s ≤ 2t`. With the reduction of `qhb_qudit.md` §1, this gives the qudit QHB
for `q ≥ 5`, impure codes included. The computer-assisted margins reproduce exactly from
independent code. Minor gaps are listed below; none affects the conclusion.

**Novelty.** The *result* (qudit QHB for degenerate codes) is claimed earlier by Zhang–Chen
(arXiv:2606.22538, every `q ≥ 3`) and Grishin–Zabokritskiy (arXiv:2610.30088). Both are
unrefereed, as `qhb_qudit.md` notes. This note is an independent, shorter route for `q ≥ 5`.

## (1) Lemma 3_c and the case `s = 1`: correct

**Lemma 3_c.**
- The recurrence comes from `(1+cz)(1−z)f' = ((ca−b) − c(a+b)z) f`, as in the qubit case.
- I recomputed the step bracket at `s = 2t`, `k = t−1`, `n = 4t+1`:
  `(3/2)(2ct − 5t + 5/2 − ct + 2c) − (t−1)(c + 5/2) = t(c/2 − 10) + 4c + 25/4`. It is
  nonnegative for `c ≥ 20`.
- The bracket decreases in `s` and `k` and increases in `n`.
- `G_t > 0`. The Corollary's factors satisfy `(c+1)ū ≤ (c+1)/(2c−5) < 1`.
- **Exact check** (`truth.py`): `u_s ≤ ū_s` and `L(s) > 0`, for `c ∈ {24,35,48,63,80}`,
  `t ≤ 20` (`t ≤ 15` for `c ≥ 63`), `n ∈ {4t+1, 4t+2, 5t, 8t}`, every `s ≤ 2t`. No violation.

**`s = 1`.**
- `B(1) = (c+1)V_{t−1}(n−1)`: rederived.
- The ratios of consecutive terms are `≤ t/(c(n−t+1)) < 1/(3c)`.
- So `E(1) ≤ (1−1/(3c))^{−2}(1+1/c)·nt/(n−t)²`. The last factor is `≤ 4/9`: it decreases in
  `n`, and at `n = 4t+1` it equals `(4t²+t)/(3t+1)²`, which tends to `4/9` from below.
- So `E(1) < 0.477` for `c ≥ 24`. Correct.

## (2) The reduction to (S), and its exact form: correct

- `Ẽ(s+1) ≤ Ẽ(s)` iff `B(s+1) ≤ (1 − (c+1)ū_s)² B(s)`, since
  `Λ(s+1) = Λ(s)(1 − (c+1)ū_s)`. Correct.
- **The identities, checked exactly:**
  - Fixing the moving coordinate gives `B(s) = F(M) + cF(M−2)` and
    `B(s+1) = 2F(M−1) + (c−1)F(M−2)`. Both are asserted in `truth.py` against the direct sum.
  - The rearrangement to `ρN(M) ≥ (c+1)(1−ρ)F(M−2) + (2−ρ)N(M−1)` is rederived by hand.
- **(S) itself holds with room to spare:** exact check, same grid as above. The minimum of
  `ρ − rhs/N(M)` is **0.20** (at `c = 24`, `t = 20`, `n = 81`, `s = 39`).
- The crude ratio itself is at most **0.466** on that grid.

## (3) The comparisons and the monotonicity: correct, with one omission

- **(κ).**
  - The injection count is right. My own bound for `j ≤ (M−2)/2` gives
    `κ ≥ c(2n−2t−s)/(2t−s)`; the note uses `c(2n−2t−s−1)/(2t−s)`, which is smaller and so
    safe.
  - `F(M−2) ≤ (N(M)+N(M−1))/(κ−1)` follows from `N(x) ≤ N(x+2)/κ`.
- **(θ).**
  - The ratios: `R₁ = (s−r)(c−1)/(2(r+1))` and
    `R₂ = 2rc(m−j)/((c−1)(s−r+1)(j+1))`. Each target receives at most two sources.
  - `R₁R₂ = c (m−j)/(j+1) · r(s−r)/((r+1)(s−r+1))`, with `g_s = (s−1)/(2s)` its minimum over
    `1 ≤ r ≤ s−1`.
  - Since `max ≥ √(R₁R₂)`, this gives `θ ≤ 2/√(cμ g_s)`, with `μ` a lower bound for
    `(m−j)/(j+1)`.
  - **Omission:** for odd `s` there is a source `r = 0`, which has only `R₁ = s(c−1)/2`. The
    closed form needs `s(c−1)/2 ≥ √(cμg_s)`. This holds at `n = 4t+1`, the only point used:
    there `μ ≤ (4t+2)/2`, and the inequality is linear against square root. The note should
    say so.
  - **Exact check** (`closedtheta.py`, `c = 63`): the closed form is never below the true
    `θ = N(M−1)/N(M)`, for `t ≤ 13`, `s < 2t`, and `n ∈ {4t+1, 30t, 200t}`. The two reported
    "violations" are float rounding at `s = 1`, where the bound `2/(c−1)` is exact.
- **Monotone in `c`.** I checked the three derivatives:
  - `(c+1)/(cA−1)` has derivative of the sign of `−(1+A) < 0`;
  - `(c+1)ū_s` decreases in `c`, because `(c(n−s) − β(s−1)) − (c+1)(n−s) < 0`;
  - `θ` decreases in `c`.

  The numerical sweep agrees: the margins of (*) grow with `c`. The Region I minimum over
  `t ≤ 40` and the Region II minimum (with 500 intervals) are:

  | `c` | Region I | Region II |
  |---|---|---|
  | 63 | 0.0045 | 0.0004 |
  | 80 | 0.052 | 0.048 |
  | 120 | 0.121 | 0.117 |
  | 255 | 0.185 | 0.178 |
  | 1000 | 0.233 | 0.226 |

  It is legitimate to use monotonicity of the *sufficient* condition (*): each quantity in (*) is
  a valid bound at its own `c`.
- **Monotone in `n`.** `ρ` and `κ` increase in `n`, and the correct `θ` bound
  (`2/min(R₁(0), √(cμg))`) decreases in `n`. So `n = 4t+1` is the worst case. Correct.

## (4) The region split for `q ≥ 8`: correct, and the margins are real

My own implementation (`star.py`, 50-digit mpmath, independent of the author's exact-rational
script) gives:
- **Region I** (`c = 63`, `n = 4t+1`, `t ≤ 60`, every `s ≤ 2t−1`): minimum margin
  **0.0043023** at `(t, s) = (60, 3)`. This equals the note's 0.0043.
- **Region II** (2000 intervals in `x = s/t`, `T = 60`, exact `g_s` for `3 ≤ s ≤ 40` with
  `s > x₀T`, and `g ≥ (1 − 1/40)/2` beyond): minimum margin **0.00085425** on
  `x ∈ [0.049, 0.050]`. This equals the note's 0.00085. The margin exceeds the numerical
  precision by more than 40 orders of magnitude, so it is real. The author's script is exact,
  with rational square-root bounds.

**The interval bounds are valid lower bounds**, each checked against `n = 4t+1`:
- `ū = 1/(4c + c/t − (c+β)x + β/t) ≤ 1/(4c − (c+β)x)`, so `ρ ≥` the stated value, decreasing
  in `x`;
- `κ = c(6t+1−s)/(2t−s) ≥ c(6−x)/(2−x)`, increasing;
- `μ = 1 + 4/(2 − x + 1/t) ≥ 1 + 4/(2 − x + 1/T)`, increasing;
- `θ` is decreasing in `μ`.

The right side uses `x₀` and the left side uses `x₁`.

**Coverage.** Every `t > 60` and `1 ≤ s ≤ 2t−1` has `x ∈ (0, 2)`, which the intervals cover.
In the first interval, `s = 1, 2` and every `s ≥ 3` are allowed, because `x₀T = 0`.

**The binding case.** As `t → ∞` with fixed small `s` (`x → 0`), the limit margin at `s = 3` is
about 0.004. So the thin margin is structural, not an artefact.

## (5) The sharper pairing for `q = 5, 6, 7`: correct

- **Reruns** of `qudit_uniform_sharp.py c 40 60 400` give Region I / Region II margins of:
  - `c = 24`: 0.168 / 0.100;
  - `c = 35`: 0.204 / 0.143;
  - `c = 48`: 0.221 / 0.170.

  These equal the note's table.
- **Validity of the two exact pairing bounds** (`thetacheck.py`): theta_semi, which uses the
  better ratio, and theta_split, the fractional split, both with the exact per-source
  `(m−j)/(j+1)`. Both are always `≥` the true `θ`, for `c ∈ {24,35,48}`, `t ≤ 25`,
  `n ∈ {4t+1, 4t+3, 5t}`. The minimum ratio of bound to truth is 1.0, so the bounds are tight
  at some points.
- **The fractional split, by hand.** Source `r` splits its mass into
  `tgt₁/(R₁+R₂) + tgt₂/(R₁+R₂)`, so `θ ≤ max_target (load sum) ≤ 2/min_r(R₁+R₂)`. Correct.
- **The grid bound for `s > S2`.**
  - `R₁` decreases and `R₂` increases in `r`, so on `[y_a, y_b]`,
    `R₁+R₂ ≥ R₁(y_b) + R₂(y_a)`.
  - The `1/S2` relaxations are in the safe direction.
  - The per-source bound `(m−j)/(j+1) ≥ (6 − x₁(1−y))/(2 − x₀(1+y) + 1/T)` is rederived.

  Correct.
- **A documentation mismatch.** The script's docstring describes the "larger ratio" assignment,
  and, for `s > S2`, a threshold bound `2/min(R₁(r_a), R₂(r_a))`. §8 describes the fractional
  split. The script contains both (theta_semi, theta_split, theta_big, theta_big_split)
  and uses the smaller. Both are valid, but the docstring should list both.

## (6) The reduction to the QHB for `q`-ary codes: holds as stated, but not re-proved here

These steps are standard and correctly transcribed in `qhb_qudit.md` §1:
- the Li–Xing LP with the `q`-ary quantum MacWilliams identity (Krawtchouk parameter `q² − 1`,
  normalization `qⁿ`);
- the two-centre identity `Σ_i L(i)² K_i(j) = q^{2n} · #{y : wt y ≤ t, wt(y−z) ≤ t}`. It is the
  Fourier transform of a convolution of two balls on `(Z_q²)^n`, with `L(i)` the character sum
  of the ball.

The crude count `c(s) ≤ B_q(n,s)` is right:
- on the support of `z`, the values `0` and `−z_p` cost 1, and the other `q² − 2` values cost 2;
- off the support, a nonzero value costs 2.

`n ≥ 4t+1` for `K ≥ 2` is the quantum Singleton bound, in Lean as
`two_mul_add_one_le_card_of_distGE`.

What is not in Lean or in this note: the `q`-ary versions of `hamming_bound_of_lloyd` and the
two-centre identity. The library's `QuditLinearProgramming.lean` is the base. So the QHB for
`q ≥ 5` is proved **on paper, given these standard steps**, as the note says.

## Requested changes

1. §3 (θ): mention the source `r = 0` (odd `s`), and why the closed form still holds at
   `n = 4t+1`.
2. §7: note that the thin margin, 0.00085 against a limit of about 0.004, is structural at
   `x → 0`.
3. `qudit_uniform_sharp.py`: update the docstring to describe the fractional split actually
   used.
4. Optionally, state the safe direction of `κ` (the note's `κ` is one unit below the bound
   available).

---

# §10 addendum (2026-12-25): one certificate at `c₀ = 24`

Reviewed: §10 of `qhb_qudit_uniform.md` and the final theorems of
`FTQCLean/Quantum/Code/Qudit/Cert.lean`, on `claude/eager-pasteur-1slsni`. Script:
`qhb/referee_qudit/sec10_margins.py`, written from the note's formulas and not from `Cert.lean`.

**Verdict: correct.**
- The sharper bound (θ) and its proof are right.
- Region II covers every `(t, s)` with `t > 40`.
- Both margins reproduce.
- The final theorem has no extra hypotheses.

## (1) The bound (θ): correct

- **Sources and targets.**
  - A source `(r, j)` of `N(M−1)` has `r ≢ s`, so `r ≤ s − 1`.
  - Its targets are `(r+1, j)`, with ratio `R₁ = (s−r)(c−1)/(2(r+1))`, and `(r−1, j+1)`, with
    ratio `R₂ = 2rc(m−j)/((c−1)(s−r+1)(j+1))`. I rederived both from
    `b_r = C(s,r)(c−1)^r 2^(s−r)` and `w_j = c^j C(m,j)`.
  - A target `(r', j')` can only come from `(r'−1, j')` through `R₁` or from `(r'+1, j'−1)`
    through `R₂`. So there are **at most two sources per target**.
- **The split.** Sending the fraction `R_k/(R₁+R₂)` of the source mass loads each target with
  `1/(R₁+R₂)` times its own mass. If every load is `≤ λ`, summing over targets gives
  `N(y) ≤ 2λ N(y+1)`.
  - `r = 0` has the single target `(1, j)` and load `1/R₁ = 2/(s(c−1))`.
  - For `s = 1` only `r = 0` occurs. So the bound is `4/(c−1)`, which is not sharp, since then
    each target has one source.
- **`R₁R₂ ≥ cμg_s`.**
  - `R₁R₂ = c · (m−j)/(j+1) · r(s−r)/((r+1)(s−r+1))`.
  - With `a = r`, `b = s − r`: `ab/((a+1)(b+1)) = ab/(ab + s + 1)`. This increases in `ab`, and
    on `1 ≤ r ≤ s−1` the product `ab` is smallest at `r = 1` or `r = s − 1`, where `ab = s − 1`.
    The minimum is therefore `(s−1)/(2s) = g_s`. Correct.
  - `(m−j)/(j+1)` decreases in `j`. At the largest `j = (M−1)/2` it equals
    `(2n−2t−s−1)/(2t−s+1) = μ`. For smaller `j` it is larger, and a non-integer bound on `j` does
    no harm.
- **AM–GM.** `(R₁+R₂)² ≥ 4R₁R₂ ≥ 4cμg_s ≥ 1/λ²`. So `θ = 2λ = max(1/√(cμg_s), 4/(s(c−1)))`.
  Correct, and no square root is needed in the check.
- **Monotonicity.**
  - `θ` decreases in `c`.
  - It decreases in `μ`, and `μ` increases in `n` and in `s`.
  - Both `s(c−1)` and `g_s` increase in `s`.
  - So `Good` with a fixed `θ` passes to larger `c`, `ρ`, `A`, `μ` and `s`, and the condition
    on `θ` involves only these monotone quantities. Correct.

## (2) Coverage of region II: correct

Let `t ≥ 41` and `1 ≤ s ≤ 2t − 1`, and put `i = ⌊200s/t⌋ ≤ 399`, so that `x₀ = i/200 ≤ s/t`.
- If `x₀ = 0`, then `lo = 1 ≤ s`.
- Otherwise `s ≥ x₀t > 40x₀ ≥ ⌊40x₀⌋`. Since `s` is an integer, `s ≥ ⌊40x₀⌋ + 1 = lo`.

The checked range is `lo ≤ s ≤ hi = max(lo, 41)`, and larger `s` follow from `s = hi ≥ 2` by
monotonicity. So every `(t, s)` is covered.

The interval bounds are on the safe side:
- `ū ≤ 1/(4c − (c+5/2)x₁)`, which gives `fI = 1 − 50/(192 − 53x₁)` at `c = 24`;
- `A = (6t+1−s)/(2t−s) ≥ (6−x₀)/(2−x₀)`;
- `μ = 1 + 4/(2 − s/t + 1/t) ≥ 1 + 4/(2 − x₀ + 1/40)`.

I also checked the coverage by enumeration for `t = 41, …, 2999`: no `(t, s)` fails.

## (3) The margins: reproduced

With the exact square root (60 digits):
- region I (`t ≤ 40`, `n = 4t+1`, all `s ≤ 2t−1`): minimum **0.0087260** at `(t, s) = (40, 2)`;
- region II (400 intervals): minimum **0.0027420** on interval `i = 9`.

With `θ` rounded up as in the note (a root rounded down to 6 decimals), the minima are 0.0087259
and 0.0027420. The note gives 0.008725 and 0.002742. In every case I also checked that
`θ s(c−1) ≥ 4` and `θ²cμg_s ≥ 1` hold.

## (4) `Cert.lean`: the statement is as claimed

- **`QCode.quditHammingBound`** assumes only `5 ≤ d`, `2 ≤ finrank ℂ Q` and
  `DistGE Q (2t+1)`, besides `[NeZero d]` and the finite index type. It concludes
  `K · quditVolume d t n ≤ dⁿ`.
- **Inside the proof:**
  - `t = 0` is handled by `finrank_le`;
  - `n ≥ 4t + 1` comes from the quantum Singleton bound (`two_mul_add_one_le_card_of_distGE`);
  - `c = d² − 1 ≥ 24`.
- **`quditHammingBound'`** has the same hypotheses with any `δ`, and `t = ⌊(δ−1)/2⌋`.
- **`Good`** is exactly the note's (*) together with the two θ conditions.
- **The certificate** is twelve `decide +kernel` chunks over `ℚ`, and `sqrtLo` is used only to
  choose `θ`.

I read the statements but did not rebuild the module or print its axioms here.

**Remarks.**
- In the note's claim, "`μ(j+1) ≤ m − j` for every `j` that occurs" is what the proof needs. The
  value of `μ` given is that bound at the largest `j`, so the two agree.
- The `s = 1` value `4/(c−1)` could be `2/(c−1)`, because each target then has only one source.
  This is irrelevant to the margins, whose minima are at `s = 2` and in interval 9.

---

# `d = 4` addendum (2026-12-25): the certificate at `c = 15`

Reviewed:
- `qhb_qudit_q34.md` §4 (and §1, the plan);
- `FTQCLean/Quantum/Code/Qudit/Cert4.lean`;
- `QuditStep.N_le_nb` in `Step.lean`.

All on `claude/eager-pasteur-1slsni`. Script: `qhb/referee_qudit/q4_margins.py`, written from the
formulas, not from `Cert4.lean`.

**Verdict: correct.**
- The neighbour-sum pairing lemma is sound.
- The cell bounds `Rcell_le` and `μC_le` are valid lower bounds.
- Region II covers every `(t, s, r)`.
- Both margins reproduce.
- The final statement assumes only `4 ≤ d`, `2 ≤ K` and `DistGE`.

## The neighbour-sum pairing (`N_le_nb`): correct

**Sources and targets.**
- Since `y + s` is odd, every source `(j, r)` of `N(y)` has `r ≢ s (mod 2)`, so `r ≤ s − 1`.
- With exact ratios `R₁`, `R₂`, the source mass is `S = (T₁ + T₂)/(R₁ + R₂)`, where
  `T₁ = R₁S` is at target `(j, r+1)` and `T₂ = R₂S` at target `(j+1, r−1)`.
- `μ(j+1) ≤ a − j` gives `R₂ ≥ 2rcμ/((c−1)(s−r+1))`, so `R₁ + R₂ ≥ Rlb`. Hence
  `S ≤ ℓ(r)T₁ + ℓ(r)T₂` with `ℓ = 1/Rlb`. This is `hterm`.
- For `r = 0`, `Rlb = R₁` and there is only one target. If `w_{j+1} = 0`, the second term
  vanishes.

**Summing over targets.**
- Target `(j′, k)` receives from source `k − 1` (through `R₁`) and from source `k + 1`
  (through `R₂`, with `j = j′ − 1`), and from nothing else.
- So it receives at most `(ℓ(k−1) + ℓ(k+1)) T ≤ θT`. Target `k = 0` receives only `ℓ(1)`, and
  `ℓ(r) = 0` for `r ≥ s`.

So `N(y) ≤ θ N(y+1)`. The bound is per target, so the factor 2 of `N_le_theta` and the AM–GM
loss both disappear, as §1 of the q34 note intended.

**`step4`.** With `y = 2t − s − 1`, the per-source `μ` is
`(a − j)/(j + 1) = (2n − 2t − s − 1 + r)/(2t − s + 1 − r)`. At `n = 4t + 1` this is
`(6t − s + 1 + r)/(2t − s + 1 − r)`, which is `step4`'s `hμ`. It grows with `n` (handled inside
`step4`) and with `r`.

## The cell bounds: correct

- **`Rcell_le`** (cell `k/25 ≤ y = r/s < (k+1)/25`, `s ≥ 21`).
  - `Rlb(15, μ, s, r) = 7(s−r)/(r+1) + (15/7) μ r/(s−r+1)`.
  - `(s−r)/(r+1) = (1−y)/(y + 1/s) ≥ (1−y_b)/(y_b + 1/21)`.
  - `r/(s−r+1) = y/(1 − y + 1/s) ≥ y_a/(1 − y_a + 1/21)`.
  - `μ ≥ μcell`.
- **`μC_le`.**
  - Numerator: `6t − s + 1 + r ≥ 6t − s(1 − y_a) ≥ t(6 − x₁(1 − y_a))`, using `r ≥ y_a s` and
    `s ≤ x₁t`.
  - Denominator: `2t − s + 1 − r ≤ 2t − s(1 + y_a) + 1 ≤ t(2 − x₀(1 + y_a) + 1/30)`, using
    `s ≥ x₀t` and `t ≥ 30`.
  - The case of a negative numerator bound is handled. The case of a nonpositive denominator
    bound cannot occur, since the true denominator is `≥ 2`. So the 1000 is never used.
  - `μcell = max(μI, μC) ≥ μI ≥ 0`.
- **The uniform `μ`.** `μI = (905−3i)/(305−3i) = 1 + 4/(2 − x₀ + 1/30)`, and the `r = 0` value
  `1 + 4/(2 − s/t + 1/t)` is at least that. The `μ_r` increase in `r`.
- **`fI`.** `fac6 = 1 − 32/(120 + 36/t − 36s/t) ≥ 1 − 32/(120 − 36x₁)` at `n = 4t + 1`
  (`β = 3`: `ū = t/(cn − (c+3)s + 3)`). `AI` is as for `c₀ = 24`.

## Coverage of region II: correct

Let `t ≥ 31`, `1 ≤ s ≤ 2t − 1` and `i = ⌊50s/t⌋ < 100`.
- **`s ≤ 20`.** `s ≥ x₀t > 30i/50 = 3i/5`, so `s ≥ ⌊3i/5⌋ + 1 = lo`. The exact neighbour sums
  over `lo ≤ s ≤ 20` are checked.
- **`s ≥ 21`.** Every source `r < s` lies in cell `⌊25r/s⌋ ∈ [0, 24]`. Each load is `≤ λ_i`, and
  each neighbour sum `≤ 2λ_i ≤ PI/10⁴`.
- **Every `n ≥ 4t + 1`** follows by `fac6_mono`, `Aq_mono` and the per-source `μ`, which grows
  with `n`.
- **Region I** covers `t ≤ 30` exactly, with `μ = μ₀`, which is uniform and valid for every `r`.

## The margins: reproduced

These are exact rational computations, with `θ` not rounded:
- **region I:** minimum `0.02041` at `(t, s) = (30, 47)`;
- **region II:** minimum `0.04276`, on interval `i = 78`.

The note gives `0.020` and `0.043`. Lean rounds `θ` up to `10⁻⁴`, which lowers these values
negligibly.

## The statement

- **`QCode.quditHammingBound_four`** assumes `4 ≤ d`, `2 ≤ finrank Q` and `DistGE Q (2t+1)`,
  plus `[NeZero d]`. For `d ≥ 5` it calls `quditHammingBound`, and for `d = 4` it calls
  `QuditCert4.crude`.
- **`quditHammingBound_four'`** assumes the same with any `δ`.
- **No extra hypotheses.**

I did not rebuild `Cert4.lean` or print its axioms here.
