# The crude route at `q = 4` and `q = 3`: what it would take

Status: **numerical study, paper only, not refereed.** It extends `qhb_qudit_uniform.md` (§§3, 8, 10)
to `c = 15` (`q = 4`) and `c = 8` (`q = 3`). Scripts: `qhb/qudit_q34.py` (modes `lemma3`, `step`, `star`, `limit`, `diag`) and
`qhb/qudit_q34_theta.py` (rows 2–4 of the table in §1), `qhb/qudit_q34_uniform.py` (row 5,
float) and `qhb/qudit_q34_q3.py` (§2), exact rationals except
where marked "float". Notation as in `qhb_qudit_uniform.md`. `ρ_s = (1 − (c+1)ū_s)²` with
`ū_s = t/(cn − (c+β)s + β)`.

**Summary.**
- **`q = 4`: feasible, with a stronger pairing lemma.** Lemma 3 (with `β = 3`), the `s = 1` bound
  and the exact step inequality (S) all hold at `n = 4t + 1`. Condition (*) holds with margin
  `≥ 0.022` for every `t` tested, but only with the fractional neighbour-sum `θ` of §8. The
  closed-form `θ` of §10 fails, and so do two intermediate forms.
- **`q = 3`: blocked on a length bound, not on the analysis.** At `n = 4t + 1` the crude
  inequality is false (`qhb_qudit.md` §2, `t = 25`), and Lemma 3 fails for large `t` for every
  `β`. Above `n ≈ 4.5t` everything holds numerically, except one step (S) at `s = 1`, which
  the chain can absorb. The missing piece is an all-`t` proof that impure qutrit codes with
  `K ≥ 2` have `n ≳ 4.44 t`. No such certificate exists yet: `qhb_qutrit_certificates.md` is
  not on any branch, and `qhb_qudit.md` §6 found no pattern for `t ≤ 7`.

## 1. `q = 4` (`c = 15`), `n = 4t + 1`

**Lemma 3_c with `β = 3`.** The step bracket of Lemma 3 at its worst corner (`s = 2t`,
`k = t − 1`, `n = 4t + 1`) has `t`-coefficient

    (β−1)(c − 2β) − (β + c) = βc − 2β² − 2c + β,

which is `−2(β − 3)(β − 5)` at `c = 15`. So it is `≥ 0` for `3 ≤ β ≤ 5`; at `β = 5/2` it is
negative (`c ≥ 20` is needed there). The bracket keeps the monotonicities of §1: it decreases
in `s` and `k` and increases in `n`. `G_t ≥ (c − 6)t + c + 3 > 0` and
`(c+1)ū ≤ 16t/(24t + 18) < 2/3`. So Lemma 3_15 with `β = 3` holds for every `t`, by the same
proof. Checked exactly for `t ≤ 30` (also at `β = 5/2`, numerically): no failure.

**The exact step (S).** `B(s+1) ≤ ρ_s B(s)` holds for all `t ≤ 30` and `1 ≤ s < 2t` with `β = 3`.
The worst ratio `B(s+1)/(ρ_s B(s))` is `0.834`, at `s = 2`. So the chain of §3 has about 17% room.

**Condition (*) with different `θ` (`β = 3`).** The table gives the worst `ρ − rhs` over `s` at
`n = 4t + 1`.

| `θ` | `t = 5` | `20`/`30` | `60` | `150` | `1000` |
|---|---|---|---|---|---|
| closed form `max(1/√(cμg_s), 4/(s(c−1)))` (§10) | fails | fails at 3361 of 3600 points, `t ≤ 60` | `−0.115` | | limit: `−0.046` at `x = s/t ≈ 1.4` |
| `2 · max_source 1/(R₁+R₂)` (exact `R`; no doubling for `s ≤ 2`) | `+0.067` | `+0.011` | `+0.004` | `+0.0002` | (decreasing to about 0; worst at `s = 3`) |
| the same, with AM–GM per source and exact `μ_r`, `g(r)` | `+0.005` | `−0.042` | `−0.047` | `−0.049` | |
| fractional neighbour sum, exact `R₂` (§8) | `+0.128` | `+0.089` | `+0.0885` | | (`t = 90`: `+0.0883`) |
| fractional neighbour sum, `R₂` from the uniform `μ` (float) | `+0.058` | `+0.026` | `+0.023` | `+0.022` | `+0.022` |

Readings:
- The factor 2 of "each target has two sources" is the loss at small `s`. At `s = 1, 2` each
  target has only one source. At `s = 3, 5, …` the two sources at `r' ± 1` have very different
  loads.
- AM–GM is the loss at large `s`. Near `x = s/t ≥ 1` the range of `r` is cut at `r ≤ M − 1`.
  The extreme target then has one source, and the crossing `R₁ = R₂` may lie outside the range.
- The fractional neighbour sum, `θ = max_{r'} (ℓ(r'−1) + ℓ(r'+1))` with
  `ℓ(r) = 1/(R₁(r) + R₂(r))`, catches both. With the single uniform `μ` (the value at the
  largest `j`, as in Lean) it keeps a margin of about `0.022` uniformly in `t`.
  - The uniform-`μ` loads are explicit rational functions of `(c, μ, s, r)`, with no square
    root and no binomials.
  - `R₁ = (s−r)(c−1)/(2(r+1))` and `R₂ ≥ 2rcμ/((c−1)(s−r+1))`.

**What a Lean proof for `d = 4` needs, beyond what is in Lean now.**
1. A neighbour-sum pairing lemma. It generalizes `QuditStep.N_le_theta`, which proves the
   factor-2 form with one `λ`: target `r'` receives `ℓ(r'−1) + ℓ(r'+1)`, and sources of the wrong
   parity or out of range contribute nothing. The fractional split is already the proof
   technique. What changes is that the bound is per target. Estimate 150–250 lines.
2. Lemma 3 at `c = 15`, `β = 3`. `QuditLloyd.M_mul_le` is written for `c ≥ 20`, `β = 5/2`; the
   change is mechanical. `Chain.lean` hard-codes `β = 5/2` and `c ≥ 24` in `fac` and `den_pos`;
   both should take `β` as a parameter. Estimate 100–200 lines.
3. A certificate at the single value `c = 15`, so no monotonicity in `c` is needed. The
   monotonicity in `n` holds for the uniform-`μ` loads (`μ` increases in `n`).
   - Region I (`t ≤ T`) is exact, as now.
   - In region II, small `s ≤ S₁` are exact per interval: a finite list over `r`.
   - Large `s` need `t`-uniform bounds on the neighbour sum: a grid in `y = r/s` on each
     `x`-interval, with `R₁` bounded below at `y_b` and `R₂` at `y_a` (§8). This is a 2-D grid,
     so the kernel time is likely several times the present 67 s. Plus 100–200 lines of
     soundness.
   - The margin is `0.022` with uniform `μ`; per-`r` `μ_r` raises it to `0.088`, at the price of
     the `j`-dependence in `R₂`.

Total: about 500–800 lines plus the certificate. Risk: moderate. Every number above is positive
with room, but the large-`s` part of the uniform-`μ` neighbour sum (`+0.022`) has not been
bounded on intervals yet, only evaluated (float) at `t ≤ 1000`.

## 2. `q = 3` (`c = 8`)

**At `n = 4t + 1` the route cannot work.**
- The `t`-coefficient of Lemma 3's bracket is `−2β² + 9β − 16 < 0` for every `β`: the
  discriminant is `81 − 128 < 0`.
- The root of `L` lies inside `s < 2t` for `t ≥ 25` (`qhb_qudit.md` §2).
- The crude inequality itself fails at `t = 25`, `n = 101`.
- The exact (S) fails at `s = 1` for every `t ≥ 2`.

So a length bound above Singleton is necessary. It is not a weakness of the comparisons.

**Above the qutrit shadow-LP threshold, `n = ⌈4.5t⌉`** (exact, `t ≤ 30`, `β = 3` and `β = 4`):
- Lemma 3 holds (no failure).
- The crude ratio `max_s VB/L²` is `0.43`–`0.46`.
- (S) and (*) with the fractional `θ` hold for every `s ≥ 2`. Both fail only at `s = 1`.
- At `s = 1`, `B(2)/(ρ₁B(1))` is `1.009`–`1.036` (`t ≤ 80`). But `E(1) = VB(1)/L(1)² ≈ 0.44`, so
  `E(1) · B(2)/(ρ₁B(1)) ≤ 0.461`. A chain that absorbs the first step works: `Ẽ(2) ≤ 0.461`,
  then (S) for `s ≥ 2`. For comparison, at `n = 4t + 1` the same product is `0.54`–`0.63` and
  rising.

This needs two analytic pieces beyond `d = 4`'s:
- a closed-form `E(1) ≤ 0.47` at `n ≥ 4.5t`. The Lean `s = 1` bound gives only `E(1) ≤ 1`.
- an explicit bound on the first step.

Both are elementary.

**The blocking piece: the length bound.** A proof needs "every impure `((n, K ≥ 2, 2t+1))₃`
code has `n ≥ νt` for some `ν > 4.44`" (`ν = 4.5` minus `O(1)` would do), for every `t`. The
state of the art:
- `qhb_qudit.md` §5: the qudit shadow LP (`QCode.quditShadow_lp`, in Lean) excludes
  `n ≤ 4.5t − 1` for `t ≤ 10`, by exact LP.
- §6: the duals change support from `t` to `t`, with no closed form in sight. The ordinary
  impure LP alone gives the same thresholds for `t ≤ 6`, but not at `t = 7`.
- `qhb_qutrit_certificates.md`, which the coordinating session mentioned, does not exist on
  any branch I can see (checked by `git ls-tree` over all remote branches).

Without an all-`t` certificate the qutrit route stops here.

Two alternatives, not studied:
- use the shadow-LP bound only for `t ≤ 24`, where Singleton is not enough, and a different
  LP polynomial than `L²` near the root for larger `t`, presumably as in Zhang–Chen,
  arXiv:2606.22538, which I have not read;
- a direct asymptotic argument for the LP threshold. This would be a research problem of the
  size of Rains' Theorem 15 for qubits.

## 3. Recommendation

- **`d = 4`:** worth doing. Order: (2) Lemma 3 at `β = 3` and the `β`-parametric chain; (1) the
  neighbour-sum lemma; then a float survey of the 2-D region-II grid to size the certificate
  before writing it.
- **`d = 3`:** not before an all-`t` qutrit length bound `n ≥ (4.44 + ε)t` exists. With it, the
  rest is the `d = 4` machinery plus the first-step absorption above.

## 4. Update: `d = 4` is proved in Lean

`FTQCLean/Quantum/Code/Qudit/Cert4.lean` proves `QCode.quditHammingBound_four`: `K V_t(n) ≤ dⁿ`
for every qudit code `((n, K ≥ 2, 2t+1))_d` with `d ≥ 4`. It follows the plan of §1:
- Lemma 3 with `β = 3` (`QuditLloyd.M_mul_le6`);
- the factor `fac6` and the chain with any factors (`QuditChain.crude_of_factors`);
- the neighbour-sum pairing `QuditStep.N_le_nb`.

The certificate (`T₀ = 30`, `S₁ = 20`, 100 intervals of `x`, 25 cells of `y`) has float margins
`0.020` (region I) and `0.043` (region II) (`qhb/qudit_q4_survey.py`). Two changes made it cheap
enough for the kernel, at about 31 s:
- region II uses a per-cell `μ(y)`, the bound of §8;
- the loads are compared in natural-number arithmetic.

`d = 3` remains open, for the reason in §2.
