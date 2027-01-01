# The crude inequality for qudits, uniformly in `q`: a paper attempt

Status: **the crude inequality `V B_q(n,s) ≤ L(s)²` is proved on paper for every `q ≥ 5`,
`t ≥ 1`, `n ≥ 4t + 1` and `1 ≤ s ≤ 2t`.** §§1–3 are by hand. The last inequality is checked by
computer in exact rational arithmetic, for every `(t, s)`, by splitting into finitely many
`t ≤ T` and `t`-uniform intervals in `x = s/t` (§7 for `q ≥ 8`, §8 for `q = 5, 6, 7`). Not
refereed.

The first version of this note (§§1–6) left §4's inequality open. §§7–8 close it.

Scripts:
- `qhb/qudit_uniform.py` (`step`, `closed c`);
- `qhb/qudit_uniform_proof.py` (§7);
- `qhb/qudit_uniform_sharp.py` (§8);
- `qhb/qudit_crude.py`.

**Setting.**
- `c = q² − 1`, `n ≥ 4t + 1` (quantum Singleton, `K ≥ 2`, `d ≥ 2t + 1`), `1 ≤ s ≤ 2t`.
- `V = ∑_{i ≤ t} c^i C(n,i)`.
- `L(s) = ∑_{k ≤ t} K_k(s)`.
- `B(s) = B_q(n,s) = ∑_{s + r + 2j ≤ 2t, r ≤ s} C(n−s, j) C(s, r) (c−1)^r 2^{s−r} c^j`
  (`qhb_qudit.md` §1).

**Target (the crude inequality):** `V B(s) ≤ L(s)²`. With the Li–Xing LP and the two-centre
identity, it gives the qudit QHB `K V ≤ qⁿ` for every `n ≥ 4t + 1`. Shorter lengths have no code.

## 1. Lemma 3 for every `c ≥ 20` (proved)

Put `a = n − 1 − s`, `b = s − 1` and `P_k = [z^k](1 + cz)^a (1 − z)^b`. Then:
- `L(s) = P_t + c P_{t−1}`;
- `L(s) − L(s+1) = (c+1) P_{t−1}`;
- the recurrence `(k+1)P_{k+1} = (ca − b − (c−1)k) P_k − c(a + b − k + 1) P_{k−1}`.

The last comes from `(1+cz)(1−z) f' = ((ca − b) − c(a+b) z) f`.

**Lemma 3_c.** Let `c ≥ 20`, `n ≥ 4t + 1`, `1 ≤ s ≤ 2t` and `β = 5/2`. Then `P_k > 0` for
`k ≤ t`, `L(s) > 0`, and

    u_s := P_{t−1}/L(s) ≤ ū_s := t / (cn − (c + β)s + β).

*Proof.* As in `qhb_crude_route.md` Lemma 3, with `G_k = ca − βb − ck + c` and the claim
`P_k ≥ (G_k/k) P_{k−1}`.
- *Base.* `P_1 = ca − b ≥ G_1`.
- *Step.* It reduces to `b[(β−1)(ca − βb − ck + c) − k(β + c)] ≥ 0`. The bracket decreases in
  `s` and `k` and increases in `n`. At `s = 2t`, `k = t − 1`, `n = 4t + 1` it equals
  `t(c/2 − 10) + 4c + 25/4 ≥ 0`.
- `G_t = ca − βb − ct + c ≥ ct − 5t + 5/2 + c > 0`.
- Then `u_s = 1/(ρ_t + c) ≤ t/(G_t + ct)`, which is `ū_s`. ∎

(Checked exactly: no violation for `q ∈ {5, 6, 7, 8, 11, 16}`, `t ≤ 10`, four `n` each.)

**Corollary.** `L(s) ≥ L(1) Λ(s)`, where:
- `L(1) = c^t C(n−1, t)`;
- `Λ(s) = ∏_{σ<s} (1 − (c+1)ū_σ)`;
- every factor is positive, since `(c+1)ū_σ ≤ (c+1)/(2c − 5) < 1`.

## 2. The case `s = 1`, uniformly in `q` (proved)

`B(1) = (c+1) V_{t−1}(n−1)` and `L(1) = c^t C(n−1, t)`. Two bounds are needed:
- `V ≤ c^t C(n,t)/(1 − t/(c(n−t+1)))`;
- `V_{t−1}(n−1) ≤ c^{t−1} C(n−1, t−1)/(1 − 1/(3c))`.

In both, the ratios of consecutive terms are at most `t/(c(n−t+1)) ≤ 1/(3c)`. So

    E(1) := V B(1)/L(1)² ≤ (1 − 1/(3c))^{−2} (1 + 1/c) · nt/(n − t)².

Here `nt/(n−t)²` decreases in `n` and is `≤ 4/9` at `n = 4t + 1`. So, for every `c ≥ 24`,
**`E(1) ≤ (72/71)² (25/24)(4/9) < 0.477`**.

## 3. Reduction of every `s` to one step inequality (proved)

Put `Ẽ(s) := V B(s)/(L(1)Λ(s))² ≥ E(s)`. Then `Ẽ(1) = E(1)`, and

    Ẽ(s+1) ≤ Ẽ(s)  ⟺  (S)  B(s+1) ≤ ρ_s B(s),   ρ_s := (1 − (c+1)ū_s)².

So (S) for `1 ≤ s ≤ 2t − 1` gives `E(s) ≤ 0.477` for every `s`, hence the crude inequality.

**Exact form of (S).** Fix the coordinate `p` that moves from off-support (at `s`) to on-support
(at `s+1`). The other `n − 1` coordinates (`m = n − s − 1` off, `s` on) have cost generating
polynomial `G(w) = (1 + c w²)^m (2 + (c−1) w)^s`. Put `N(x) = [w^x] G` and
`F(M) = ∑_{x ≤ M} N(x)`, with `M = 2t − s`. Then:
- `B(s) = F(M) + c F(M−2)`;
- `B(s+1) = 2F(M−1) + (c−1) F(M−2)`;
- hence `B(s+1) − ρB(s) = (c+1)(1−ρ)F(M−2) + (2−ρ)N(M−1) − ρN(M)`.

So

    (S)  ⟺  ρ N(M) ≥ (c+1)(1−ρ) F(M−2) + (2−ρ) N(M−1).

**Two comparisons (proved).** Both are injection or pairing arguments on the configurations
counted by `N`.
- (κ) *Adding a nonzero off-support coordinate:* `N(x+2) ≥ κ N(x)` for `x ≤ M − 2`, with
  `κ = c(2n − 2t − s − 1)/(2t − s)`. Each configuration with `j` off-support nonzeros has
  `c(m−j)` extensions; each image has `j + 1` preimages; and `j ≤ (M−2)/2`. Hence
  `F(M−2) ≤ (N(M) + N(M−1))/(κ − 1)`.
- (θ) *Pairing `N(M−1)` into `N(M)`:* `N(M−1) ≤ θ N(M)`.
  - A term `(r, j)` of `N(M−1)` (here `r ≢ s` mod 2, so `1 ≤ s − r`) is compared with
    `(r+1, j)`, ratio `R₁ = (s−r)(c−1)/(2(r+1))`, and with `(r−1, j+1)`, ratio
    `R₂ = 2r c(m−j)/((c−1)(s−r+1)(j+1))`.
  - Each source uses the better one, and each target receives at most two sources. So
    `θ ≤ 2 / min max(R₁, R₂)`.
  - Since `R₁R₂ = c (m−j)/(j+1) · r(s−r)/((r+1)(s−r+1))`, one gets
    `θ ≤ 2/√(c μ g_s)`, with `μ = (n − t − (s+1)/2)/(t − (s−1)/2)` and `g_s = (s−1)/(2s)`.
    For `s = 1` the bound is `θ ≤ 2/(c−1)` (a single source), and for `s = 2` it is
    `θ ≤ 4/(c−1)`.
  - *The source `r = 0` (odd `s ≥ 3`).* It has no `R₂`; its target `(1, j)` receives
    `1/R₁(0) = 2/(s(c−1)) ≤ 2/(3(c−1))`, besides at most one other source. So the closed form
    used everywhere below (§§4, 7, and `qudit_uniform_proof.py`) is
    `θ ≤ max(2/√(c μ g_s), 2/(c−1))` for `s ≥ 3`. The second term covers the target of `r = 0`,
    since `2/(3(c−1)) + max(...) ≤ 2·max(...)`. It does not depend on `n`, so the bound still
    decreases in `n` (referee, `referee_qhb_qudit_uniform.md` §3). The first version of this
    section stated only `2/√(c μ g_s)`.
  - *(κ), safe direction.* The injection gives `κ ≥ c(2n − 2t − s)/(2t − s)`; the value used,
    `c(2n − 2t − s − 1)/(2t − s)`, is smaller, so every use is safe. It also bounds the odd
    chain `N(M−1) ≥ κ N(M−3)`.

**Sufficient condition.**

    (*)  ρ ≥ (c+1)(1−ρ)(1+θ)/(κ − 1) + (2 − ρ) θ.

## 4. Uniformity in `q` (proved), and what remains

- **Monotone in `c`.** With the closed-form `θ`, the right side of (*) decreases in `c`:
  - `θ` and `(c+1)/(κ−1)` decrease in `c`;
  - `1 − ρ` decreases in `c`, because `(c+1)/(c(n−s) − β(s−1))` decreases in `c`.

  The left side `ρ` increases in `c`. **So (*) at `c₀` implies (*) for every `c ≥ c₀`.**
  This handles the `q`-dependence once.
- **Monotone in `n`.** In `n`, `θ` decreases (through `μ`), and `κ` and `ρ` increase. So the
  worst case is `n = 4t + 1`.
- **What remains for `q ≥ 8` (`c₀ = 63`).** The closed-form (*) at `c = 63`, `n = 4t + 1`, as a
  function of `(t, s)`, `1 ≤ s ≤ 2t − 1`. This is an elementary inequality with explicit
  rational and square-root terms.
  - Checked for `t ≤ 39` and `t ∈ {80, 160, 1000}`, every `s`, with no failure
    (`qudit_uniform.py closed 63`).
  - **Not proved for every `t`.** A proof needs the limit in `x = s/t` plus explicit `O(1/t)`
    error terms (or a check up to `T₀` plus monotonicity in `t`). This is routine, but not done.
- **`q = 5, 6, 7` (`c = 24, 35, 48`).** The closed-form `θ` is too weak: (*) fails at small
  `s ≥ 3`, e.g. `(t, s) = (2, 3)` for `c = 24`.
  - With the exact per-source pairing constant, (*) holds on the whole grid
    (`qudit_uniform.py step`): `c ∈ {24, 35, 48, 63, …, 1000}`, `t ≤ 12` and `t ∈ {20, 40}`,
    five `n` from `4t + 1`, every `s`.
  - The worst margin there is `ρ − rhs = 0.055` (`ρ ≈ 0.48`), at `c = 24`, `t = 40`, `n = 161`,
    `s = 23`.
  - So for `q ≤ 7` the gap is a **closed-form bound on the pairing constant `θ`** that is sharp
    to about 10% at `c = 24`. This is three fixed values of `c`, each a two-variable problem.
    The AM–GM step loses the factor `g_s` and the factor 2 for targets with two sources.
- **The crude inequality itself** (cross-check): `max_s V B/L² ≤ 0.456` for
  `q ∈ {5, 6, 7, 8, 11, 16}`, `t ≤ 10`, `n ∈ {4t+1, 4t+2, 5t+1, 7t}`, exact.

## 5. Where uniformity breaks, exactly

Nothing breaks in `q`: every step is monotone in `c` or uniform in `c ≥ 24`, and the margins grow
with `q`. What is missing is not about `q`:
1. **For `q ≥ 8`:** a proof of the explicit inequality (*) at `c = 63`, `n = 4t + 1`, for all
   `(t, s)` (currently a finite check).
2. **For `q = 5, 6, 7`:** a sharper analytic bound for `θ`. This is the same type of problem at
   three fixed `c`.

The chain loses a factor of about 2 against the truth (`E ≤ 0.477` against true `E ≤ 0.47`), but
the step inequality (S) is the tight link at about 10% at `q = 5`. If (1) and (2) are done, the
qudit QHB for every `q ≥ 5` follows, given the Li–Xing and two-centre steps of
`qhb_qudit.md` §1.

## 6. Lean

The bound is now proved in Lean for every `q ≥ 2` (`QCode.quditHammingBound_all`, and
`QCode.quditHammingBound` for `q ≥ 5`); see §10. What follows is the estimate made before that.
The proved parts are elementary and close to the qubit files:
- Lemma 3_c: `Quantum/Code/HammingBound/Crude.lean` with `3 → c`.
- `s = 1`: a closed-form estimate.
- The identity behind (S): coefficients of `(1+cw²)^m (2+(c−1)w)^s`.
- The two comparisons: injections and pairings on sums.
- Monotonicity in `c` and `n`: real inequalities.

## 7. Closing (*) for every `q ≥ 8` (proved, computer-assisted)

By §4, (*) with the closed-form `θ` is monotone in `c` and in `n`. So it suffices to prove it at
`c = 63` and `n = 4t + 1`, for every `t ≥ 1` and `1 ≤ s ≤ 2t − 1`. The script is
`qhb/qudit_uniform_proof.py 63 60 40 2000`, in exact rationals; square roots are bounded below
by rationals.

- **Region I, `t ≤ T = 60`.** Every `(t, s)` is checked exactly. Worst margin
  `ρ − rhs = 0.0043`.
- **Region II, `t > 60`.** Put `x = s/t ∈ [0, 2]`. Bounds uniform in `t > T` (each with its
  direction of monotonicity in `x`):
  - `ū ≤ 1/(4c − (c + β)x)` (drop `+(c+β)` from the denominator), so
    `ρ ≥ (1 − (c+1)/(4c − (c+β)x))²`, decreasing in `x`, and positive since
    `(c+1)/(2c − 5) < 1`;
  - `κ = c(6t + 1 − s)/(2t − s) ≥ c(6 − x)/(2 − x)`, increasing in `x`;
  - `μ = 1 + 4/(2 − x + 1/t) ≥ 1 + 4/(2 − x + 1/T)`, increasing in `x`;
  - `θ` as in §3. For the factor `g_s`, use the exact value for `3 ≤ s ≤ S1 = 40`, but only for
    those `s` that can occur in the interval (`s > x₀T`). Use `g ≥ (1 − 1/S1)/2` for `s > S1`,
    and the constants `2/(c−1)`, `4/(c−1)` for `s = 1, 2`.

  On each of 2000 intervals `[x₀, x₁]`, bound the right side of (*) above using `x₀` for `κ`,
  `μ` and `θ`, and the left side below using `x₁` for `ρ`. Worst margin `0.00085`.

  The thin margin is structural, not an artefact of the interval width. As `t → ∞` with fixed
  `s = 3` (`x → 0`), the margin of (*) tends to about `0.004`. That is the binding case
  (referee, `referee_qhb_qudit_uniform.md` §4); the interval bounds lose the rest, down to
  `0.00085`. Independent 50-digit recomputation by the referee: `0.0043023` (Region I) and
  `0.00085425` (Region II).

So (*) holds for every `c ≥ 63`, `t`, `n ≥ 4t + 1` and `s`. By §§1–3, **the crude inequality
holds for every `q ≥ 8`.** The margins are thin but positive in exact arithmetic.

## 8. `q = 5, 6, 7`: a sharper pairing constant (proved, computer-assisted)

Here `c` is fixed (`24, 35, 48`), so no monotonicity in `c` is needed, only in `n`. Two
improvements to `θ` make (*) hold:

1. **Exact `(m − j)/(j + 1)` for each source.** It is `(6t − s + 1 + r)/(2t − s + 1 − r)` at
   `n = 4t + 1`, and it increases in `r` and in `n`. For `t > T`, sources with `r ≥ ys` have it
   `≥ (6 − x₁(1−y))/(2 − x₀(1+y) + 1/T)`. If that denominator is `≤ 0`, no source with
   `r ≥ ys` exists.
2. **Fractional split.** Source `r` sends the fraction `R₁/(R₁+R₂)` of its mass to the target
   `r + 1` and `R₂/(R₁+R₂)` to `r − 1`, so it loads each target with exactly `1/(R₁ + R₂)`
   (`r = 0` sends everything right, with load `1/R₁`). So
   `θ ≤ max_target (sum of the two neighbouring loads) ≤ 2/min_r (R₁ + R₂)`. At the crossing
   `R₁ ≈ R₂` this halves the earlier `2/max(R₁, R₂)`.
   - For `s > S2 = 60` the minimum is bounded on a grid in `y = r/s`: on `[y_a, y_b]`,
     `R₁ ≥ R₁(y_b)` and `R₂ ≥ R₂(y_a)`.
   - For `s ≤ S2` both assignments (better ratio, and fractional) are computed exactly, and the
     smaller `θ` is used.

Script: `qhb/qudit_uniform_sharp.py c 40 60 400`, exact rationals, with the same two regions as
§7 (`T = 40`).

| `c` (`q`) | region I (`t ≤ 40`) margin | region II (`t > 40`) margin |
|---|---|---|
| 24 (5) | 0.168 | 0.100 |
| 35 (6) | 0.204 | 0.143 |
| 48 (7) | 0.221 | 0.170 |

**So the crude inequality holds for every `q ≥ 5`.** With the Li–Xing LP, the two-centre
identity and the crude count of `qhb_qudit.md` §1, this gives the **quantum Hamming bound
`K V_t(n) ≤ qⁿ` for every qudit code `((n, K ≥ 2, d))_q` with `q ≥ 5`**, impure included. The
lengths `n ≤ 4t` have no code (quantum Singleton).

Not covered:
- `q = 3, 4`;
- the three general steps (Li–Xing, two-centre identity, crude count) are taken from
  `qhb_qudit.md` §1 and not re-proved here; in Lean they are part of the proof of
  `QCode.quditHammingBound`.

## 9. Lean consequences

The analysis is now finite-dimensional, and every piece has a Lean form:
- Lemma 3_c;
- the `s = 1` bound;
- the identity of §3 for (S);
- the two comparisons;
- the monotonicity in `c` and `n`;
- the region checks.

The region checks are exact rational inequalities over finite grids. In Lean they are
`decide`/`norm_num` over about 2000 intervals for `q ≥ 8` and 400 per `q ≤ 7`, plus `t ≤ 60`
exact cases. They are probably best done by a verified interval enumeration rather than by one
giant `decide`.

The square roots in `θ` (`q ≥ 8`) can be removed by comparing squares. Estimate, on top of the
infrastructure of the plan (about 700–1100 lines): about 1500–2500 lines.

## 10. One certificate at `c₀ = 24` for every `q ≥ 5`: the closed form `θ = max(1/√(cμg_s), 4/(s(c−1)))` (proved, in Lean)

§8 needed a separate certificate for each of `c = 24, 35, 48`, because the closed-form `θ` of
§3 is too weak at `c = 24`. A sharper closed form, still monotone in `c` and `n`, makes (*) hold
at `c₀ = 24`. By §4 it then holds for every `c ≥ 24`, i.e. every `q ≥ 5`, with one certificate.
This is the argument formalized in `FTQCLean/Quantum/Code/Qudit/{Step,Chain,Cert}.lean`, which
ends in `QCode.quditHammingBound`.

**Claim (θ).** Let `s ≥ 1`, `g_s = (s−1)/(2s)`, and let `μ ≥ 0` satisfy
`μ (j+1) ≤ m − j` for every off-support count `j` that occurs in `N(M−1)`, i.e.
`2j ≤ M − 1` (with `m = n − s − 1`, `M = 2t − s`). If `θ ≥ 0` satisfies

    θ s (c−1) ≥ 4    and, for s ≥ 2,    θ² c μ g_s ≥ 1,

then `N(M−1) ≤ θ N(M)`. The smallest such `θ` is `max(1/√(cμg_s), 4/(s(c−1)))` for `s ≥ 2` and
`4/(c−1)` for `s = 1`. The first term is half the `2/√(cμg_s)` of §3.

Lean: `QuditStep.N_le_theta` with `θ = 2λ`, where `λ s (c−1) ≥ 2` and `4λ² c μ g_s ≥ 1`.

*Proof.* Write `N(y) = ∑ w_j b_r` over `y = 2j + r`, with weights `w_j = c^j C(m, j)` and
`b_r = C(s, r)(c−1)^r 2^{s−r}`. Put `y = M − 1`. Every source `(r, j)` of `N(y)` has
`r ≢ s (mod 2)`, so `r ≤ s − 1`. It has up to two targets in `N(y+1)`:
- `(r+1, j)`, with ratio `R₁ = b_{r+1}/b_r = (s−r)(c−1)/(2(r+1))`;
- `(r−1, j+1)` if `r ≥ 1`, with ratio `R₂ = w_{j+1}b_{r−1}/(w_j b_r)
  = 2rc(m−j)/((c−1)(s−r+1)(j+1))`.

Split each source's mass between its targets as in §8 (fractional split):
- the fraction `R₁/(R₁+R₂)` goes to `(r+1, j)` and `R₂/(R₁+R₂)` to `(r−1, j+1)`;
- measured in target mass, it loads each target with exactly `1/(R₁ + R₂)`;
- a source with `r = 0` sends everything to `(1, j)`, with load `1/R₁ = 2/(s(c−1))`.

Each target `(r', j')` receives from at most two sources: `(r'−1, j')` and `(r'+1, j'−1)`. So
`N(y) ≤ 2λ N(y+1)` as soon as every load is `≤ λ`.
- *`r = 0`.* `1/R₁ = 2/(s(c−1)) ≤ λ` is the first condition.
- *`r ≥ 1`.* Here `1 ≤ r ≤ s − 1`, so `s ≥ 2`. Then
  `R₁R₂ = c · (m−j)/(j+1) · r(s−r)/((r+1)(s−r+1)) ≥ c μ g_s`.
  - The last factor is `≥ g_s`: it is the product of `r/(r+1)` and `(s−r)/(s−r+1)`, and on
    `1 ≤ r ≤ s−1` it is smallest at `r = 1` or `r = s − 1`, where it equals `(s−1)/(2s)`.
  - By AM–GM in squared form, `(R₁+R₂)² ≥ 4R₁R₂ ≥ 4cμg_s ≥ 1/λ²`, so `1/(R₁+R₂) ≤ λ`.
  - No square root is taken; the second condition is used as `4λ²cμg_s ≥ 1`.

So `θ = 2λ` works. ∎

The `μ` used is `μ = (2n − 2t − s − 1)/(2t − s + 1)`. This is `(m−j)/(j+1)` at the largest
`j = (M−1)/2`, the same value as in §3. `κ = cA` with `A = (2n − 2t − s − 1)/(2t − s)`, as in §3.

**Monotonicity (as in §4).** `θ` above does not depend on `n` except through `μ`, which
increases in `n`. It decreases in `c`, and also in `s` (both `s(c−1)` and `g_s` increase). The
condition (*) with this `θ`, written as
`Good(c, ρ, A, μ, θ, s)`, passes:
- to larger `c`, `ρ ≤ 1`, `A` and `μ`, keeping `θ` (`QuditCert.good_mono`);
- from `s` to larger `s'` when `s ≥ 2`.

From `(c₀, n = 4t + 1)` to every `c ≥ c₀`, `n ≥ 4t + 1` it is `QuditCert.good_transfer`. There
`ρ = fac²` increases in `c` and `n` (`QuditCert.fac_mono`), and so do `A` and `μ`.

**The certificate at `c₀ = 24`.** It is checked in Lean by `decide +kernel` (twelve chunks,
about 67 s of kernel time), not by a script. It has the shape of §7 with `T = 40`:
- **Region I, `t ≤ 40`.** Every `1 ≤ s ≤ 2t − 1` at `n = 4t + 1`, with the closed-form `θ`.
  The square root is replaced by a rational lower bound, `⌊√(pq·10¹²)⌋/(q·10⁶)`. The check
  verifies `θ²cμg_s ≥ 1` directly, so the rounding needs no proof.
- **Region II, `t > 40`.** 400 intervals `[x₀, x₁]` of `x = s/t`, each of width `1/200`. On
  each interval:
  - `ρ ≥ (1 − 50/(192 − 53x₁))²`;
  - `A ≥ (6 − x₀)/(2 − x₀)`;
  - `μ ≥ 1 + 4/(2 − x₀ + 1/40)`.
  
  `θ` is the largest closed-form value over the exact `s` with `lo ≤ s ≤ 41`, where
  `lo = max(1, ⌊40x₀⌋ + 1)`; these are the only `s ≤ 41` that occur. Larger `s` follow from
  `s = 41` by the monotonicity in `s`. The interval of a given `(t, s)` is `i = ⌊200s/t⌋`.

| region | worst margin `ρ − rhs` | where |
|---|---|---|
| I (`t ≤ 40`) | 0.008725 | `t = 40`, `s = 2` |
| II (`t > 40`) | 0.002742 | interval `i = 9` (`x ∈ [0.045, 0.05]`) |

These are exact rational values, computed in Lean from the certificate's own definitions
(`marg = ρ − rhs` over the same lists as `chkI`/`chkII`).

**Consequence.** The crude inequality holds for every `c ≥ 24`, `t ≥ 1`, `n ≥ 4t + 1` and
`1 ≤ s ≤ 2t` (`QuditCert.crude`). So `K V_t(n) ≤ qⁿ` holds for every qudit code
`((n, K ≥ 2, 2t+1))_q` with `q ≥ 5` (`QCode.quditHammingBound`), and for every distance `δ`
with `t = ⌊(δ−1)/2⌋` (`QCode.quditHammingBound'`). This supersedes the case split of §8 and the
`c₀ = 63` certificate of §7, which remain valid on paper but are not used in Lean.

Not covered: `q = 3, 4`.
