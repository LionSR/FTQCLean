# Referee report: `QCode.quditHammingBound_three_long` (the qutrit QHB for long codes)

Date: 2026-12-25. Reviewed, on `claude/eager-pasteur-1slsni`:
- `FTQCLean/Quantum/Code/Qudit/QutritLong.lean` (699 lines);
- `QuditChain.vol_mul_Bq_one_le` in `Chain.lean`.

The source is Zhang–Chen, arXiv:2606.22538v2 (HTML), eq. (8) and §S5. My script is
`qhb/referee_qudit/qutrit_long_check.py`.

**Verdict: correct.**
- The statement is exactly the qutrit quantum Hamming bound on Zhang–Chen's long range.
- The certificate regions cover every `(t, n, s)`.
- The `γ = 3/5` base and `step_one` are right.

## (1) The statement

Zhang–Chen, p. "… the long range `84(n−1) ≥ 373t`, and the bridge between them,
`72t/17 < n < 1 + 373t/84`. (8)". Their §S5 (S159, S222) proves on this range the Lloyd-square
inequality `L(s)² − V_t(n) c(n,s) ≥ 0`, which is the crude inequality. They define
`V_t(n) = Σ_{j ≤ t} 8^j C(n, j)` (S157).

`quditHammingBound_three_long` assumes:
- `2 ≤ finrank Q` (`K ≥ 2`);
- `DistGE Q (2t+1)`;
- `373 t ≤ 84 (n − 1)`, in natural subtraction. For `n = 0` this forces `t = 0`, which is
  handled separately: `K ≤ 3ⁿ` by `finrank_le`.

It concludes `K · quditVolume 3 t n ≤ 3ⁿ`, with `quditVolume 3 t n = Σ_{j ≤ t} (3² − 1)^j C(n, j)`
(`hv`: equal to `vol 8`). Degenerate codes are included, because `quditHammingBound_of_crude`
uses no purity. `t ≥ 0` holds. This is the qutrit QHB on exactly Zhang–Chen's long range. As the
docstring says, the proof is the crude route of `Cert4.lean`, not their Jacobi argument.

## (2) Coverage of every `(t, n, s)`

Let `t ≥ 1` and `373t + 84 ≤ 84n`. That gives `n ≥ n₀(t) = ⌈(373t+84)/84⌉` (`n0_spec`,
`n0_le`), and in particular `n ≥ 4t + 1`. The steps are covered as follows.

- **`s = 1`, every `t`:** `step_one`.
- **`2 ≤ s ≤ 2t − 1`, `t ≤ 30`:** `chkI8` is exact at `n₀(t)`, with the uniform
  `μ = (2n₀ − 2t − s − 1)/(2t − s + 1)`.
  - This is the per-source `(a − j)/(j + 1)` at `n₀` and `r = 0`. The per-source value grows with
    `r` and with `n`, which `step8` checks for the actual `n`.
  - The loads decrease in `μ`.
  - `fac6` and `A` increase in `n` (`fac8_mono`, `Aq_mono'`).
  - `Good8` passes to larger `ρ`, `A` (`good8_mono`).
  - So the check at `n₀` covers every `n ≥ n₀`.
- **`2 ≤ s ≤ 2t − 1`, `t > 30`:** 200 intervals `[i/100, (i+1)/100]` of `x = s/t`, with
  `i = ⌊100s/t⌋ < 200`. Every bound holds for all `n ≥ n₀`:
  - `fac ≥ 1 − 378/(1492 − 462x₁)`, because
    `18t/(16n − 22s + 6) ≤ 18/(16·373/84 − 22x) = 378/(1492 − 462x)`;
  - `A ≥ (289/42 − x₀)/(2 − x₀)`, with `2·373/84 − 2 = 289/42`;
  - `μ ≥ (289/42 − x₀ + 1/30)/(2 − x₀ + 1/30) = (14520 − 21i)/(4270 − 21i)`. The function
    `(K − x + ε)/(2 − x + ε)` increases in `x` and decreases in `ε = 1/t ≤ 1/30`, since `K > 2`.
  - **Small `s`:** `s ≥ x₀t > 30i/100`, so `s ≥ ⌊3i/10⌋ + 1`, hence `s ≥ lo`. The `s ≤ 20` are
    exact.
  - **Large `s` (`s ≥ 21`):** 25 cells of `y = r/s`, with `Rlb = (7/2)(s−r)/(r+1) + (16/7)μr/(s−r+1)`
    at `c = 8`. The cell bounds are as in the `d = 4` certificate, which I refereed before.

**No gap.** Region I needs no bound valid between lattice points: it is exact at `n₀` and monotone
above. Region II's bounds are uniform in `n ≥ n₀`. `t = 1` has only the step `s = 1`.

## (3) The `γ = 3/5` chain and `step_one`

**`crude_of_factors_gamma`.**
- From `V B(1) ≤ γ L(1)²` and `γ B(2) ≤ f(1)² B(1)`, it gets `V B(2) ≤ (f(1) L(1))² ≤ L(2)²`.
- It then proceeds by the usual steps.
- `s = 1` itself follows from `γ ≤ 1`.

Correct.

**The base.**
- `vol_mul_Bq_one_le` holds under `9c²(c+1)nt ≤ γ c (3c−1)² (n−t)²`. This is the `s = 1` bound I
  checked in my first qudit report: `E(1) ≤ (3c/(3c−1))² (1 + 1/c) nt/(n−t)²`.
- At `c = 8` the condition reads `5184 nt ≤ γ · 4232 (n−t)²`.
- With `9nt ≤ 4(n−t)²`, true for `n ≥ 4t`, the left side is at most `2304 (n−t)²`, and
  `2304 ≤ (3/5) · 4232 = 2539.2`.

Correct.

**`step_one`.**
- At `s = 1` the only sources have `r = 0`, with load `1/R₁ = 2/(s(c−1)) = 2/7`. So `θ = 2/7`,
  and `μ = 0` is allowed.
- `fac(1) = 1 − 18t/(16n − 16) ≥ 1 − 378/1492`.
- `A(1) = (2n − 2t − 2)/(2t − 1) > 289/84`.
- `Good8 (min 1 ((1 − 378/1492)² · 5/3)) (289/84) (2/7)` is checked by kernel.

This gives `B(2) ≤ min(1, (5/3) fac(1)²) B(1)`, hence `γ B(2) ≤ fac(1)² B(1)`. Correct.

**Exact check, independent of the certificate.** For every `t ≤ 30`, at
`n ∈ {n₀, n₀ + 1, n₀ + 7, 2n₀}` and every `1 ≤ s ≤ 2t`:
- the crude ratio is at most **0.464** (at `t = 27`, `n = 121`, `s = 2`);
- `V B(1)/L(1)² ≤ 0.4465 < 3/5`;
- `B(2)/(fac(1)² B(1)) ≤ 1.039 < 5/3`.

The last value exceeds 1, so the plain step (S) indeed fails at `s = 1`, and the `γ`-absorption
is needed. With it, `(3/5) · 1.039 ≈ 0.62`.

I did not rebuild the module.

## Remarks
- Zhang–Chen's "(8)" labels the bridge display. The long range is stated in the same sentence, so
  the citation is fine. §S5 (S159) is a more precise reference for the range.
- The theorem and `quditHammingBound_three_short` together leave Zhang–Chen's bridge
  `72t/17 < n < 1 + 373t/84` open in Lean, as the docstring says.
