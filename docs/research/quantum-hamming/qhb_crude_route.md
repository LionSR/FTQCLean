# A direct route to the quantum Hamming bound for every qubit code

Status: **proved in Lean.** (★) for every `t` and `n ≥ 6t − 1`:
`QCode.hamming_bound_of_six_mul_sub_one_le'` (`Quantum/Code/HammingBound/All.lean`). With Rains' bound for every `t`
(`QCode.six_mul_sub_one_le_card_of_distGE`, `Quantum/Code/Rains/Final.lean`), Zhang–Chen's Theorem 1 for every
qubit code, every `n` and `d`: `QCode.hamming_bound_qubit` (`Quantum/Code/HammingBound/Every.lean`). The paper proof:
- §§1–5 and §7 are proofs.
- §6 is an exact computer check for `t ≤ 59`.
- §7 uses explicit numerical constants, certified by ball arithmetic (`crude_closing_arb.py`).

With Rains' bound, this gives Zhang–Chen's Theorem 1 for every `t` without their supplement.
The checks are in `qhb/crude_bounds.py`, `qhb/crude_closing.py` and `qhb/uniform_t_int.py`.

The target is Zhang–Chen (arXiv:2606.15558), Theorem 1: every qubit code `((n, K, d))` with
`K > 1` satisfies `K V_t(n) ≤ 2ⁿ`, with `t = ⌊(d − 1)/2⌋`.

The route has three parts:
- the Li–Xing linear program (`QCode.liXing`);
- the two-centre identity (`Pauli.sum_lloyd_sq_mul_krawtchouk`);
- Rains' bound `n ≥ 6t − 1` for `d = 2t + 1`.

Together they reduce the theorem to the inequality below, for every `t ≥ 1`, `n ≥ 6t − 1` and
`1 ≤ s ≤ 2t` (`QCode.hamming_bound_of_lloyd`, proved in Lean for every `t`):

    (★)   V_t(n) · B_t(n, s) ≤ L_t(s)².

Here `B_t(n, s)` is the crude bound on `c(s)` defined in §1. Zhang–Chen prove `V c ≤ L²` with
the exact count `c(s)` instead, in their supplement (S2–S8).

## 1. Notation and closed forms

- `w_i(N) = 3^i C(N, i)` and `V_k(N) = ∑_{i ≤ k} w_i(N)`.
- `V = V_t(n)`.
- `N = n − s`.

**Ratios.** For `1 ≤ i ≤ k`, `w_i(N) / w_{i−1}(N) = 3(N − i + 1)/i`. This decreases in `i`.
Write `ρ_k(N) = 3(N − k + 1)/k` for its value at `i = k`, the smallest ratio up to `k`. Two
consequences, used throughout:
- `w_{k−h}(N) ≤ ρ_k(N)^{−h} w_k(N)`;
- `V_{k−h}(N) ≤ w_k(N) ρ^{−h} · ρ/(ρ − 1)` for `ρ = ρ_k(N) > 1`.

**The Lloyd value.** `L(s) := L_t(s) = ∑_{k ≤ t} K_k(s)`, where `K_k(s) = [z^k](1+3z)^{n−s}(1−z)^s`
is the quaternary Krawtchouk polynomial. Summing coefficients up to `t` divides the series by
`1 − z`, so

    L(s) = [z^t] (1 + 3z)^{n−s} (1 − z)^{s−1}.                    (1.1)

In particular:
- `L(1) = w_t(n−1)`;
- `L(2) = w_t(n−2) − w_{t−1}(n−2)`;
- `L(3) = w_t(n−3) − 2w_{t−1}(n−3) + w_{t−2}(n−3)`.

**The crude count.** `B(s) := B_t(n, s)` is the Lean `QHBGen.B`. It bounds `c(s)`
(`QHBGen.card_inter_le_B`). Index the terms by `h = t − j`:

    B(s) = 2^s ∑_j w_j(N) S_s(2t − s − 2j) = 2^s ∑_h w_{t−h}(N) S_s(2h − s),   (1.2)

where `S_s(m) = ∑_{0 ≤ r ≤ m} C(s, r)`, which is `0` for `m < 0`. Directly:
- `B(1) = 4 V_{t−1}(n−1)`;
- `B(2) = 4 [4 V_{t−2}(n−2) + w_{t−1}(n−2)]`;
- `B(3) = 8 [8 V_{t−3}(n−3) + 4 w_{t−2}(n−3)]`.

## 2. The step in `s`

**Lemma 2.** `L(s) − L(s+1) = 4 M(s)`, where `M(s) := [z^{t−1}] (1+3z)^{n−1−s} (1−z)^{s−1}`.

*Proof.* `(1+3z)^{n−s}(1−z)^{s−1} − (1+3z)^{n−s−1}(1−z)^s` equals
`(1+3z)^{n−s−1}(1−z)^{s−1} · ((1+3z) − (1−z))`, and `(1+3z) − (1−z) = 4z`. Take `[z^t]`. ∎

Fix `s` and put `a = n − 1 − s`, `b = s − 1` and `P_k = [z^k](1+3z)^a(1−z)^b`. Then:
- `L(s) = P_t + 3P_{t−1}`, from `(1+3z)^{a+1} = (1+3z)(1+3z)^a`;
- `M(s) = P_{t−1}`.

## 3. The ratio bound (self-contained)

**Lemma 3.** Let `t ≥ 1`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`. Then:
- `P_k > 0` for `0 ≤ k ≤ t`;
- `L(s) > 0`;
- `u_s := M(s)/L(s) ≤ ū_s := t / (3n − 5s + 2)`.

At `n = 6t − 1`, `ū_s = t/(18t − 5s − 1)`. That is the bound attributed to Zhang–Chen (Eq. 8–9 as
summarized); this proof does not use theirs.

*Proof.*
1. **Recurrence.** Let `f = (1+3z)^a(1−z)^b`. Then `(1+3z)(1−z) f' = ((3a − b) − 3(a + b) z) f`.
   Comparing the coefficients of `z^k` gives
   `(k+1) P_{k+1} = (3a − b − 2k) P_k − 3(a + b − k + 1) P_{k−1}`, with `P_{−1} = 0` and `P_0 = 1`.
   This is the Krawtchouk three-term recurrence; `crude_bounds.py` checks it.
2. **Claim.** Put `G_k = 3a − 2b − 3k + 3`. Then `P_k ≥ (G_k / k) P_{k−1}` for `1 ≤ k ≤ t`.
   - `G_k` decreases in `k`. Its smallest value is
     `G_t = 3n − 5s − 3t + 2 ≥ 3(6t−1) − 10t − 3t + 2 = 5t − 1 > 0`.
     So all `G_k > 0`, and the claim gives `P_k > 0` by induction.
   - *Base.* `P_1 = 3a − b ≥ 3a − 2b = G_1`.
   - *Step* (`1 ≤ k ≤ t − 1`). Put `ρ_k = P_k / P_{k−1} ≥ G_k / k`. By the recurrence,
     `(k+1) ρ_{k+1} = (3a − b − 2k) − 3(a + b − k + 1)/ρ_k`, and the right side increases in
     `ρ_k`. So `(k+1) ρ_{k+1} ≥ (3a − b − 2k) − 3k(a + b − k + 1)/G_k`. This is `≥ G_{k+1}` iff
     `(3a − b − 2k − G_{k+1}) G_k ≥ 3k(a + b − k + 1)`.
   - Since `3a − b − 2k − G_{k+1} = b + k`, the condition is
     `(b + k)(3a − 2b − 3k + 3) − 3k(a + b − k + 1) ≥ 0`. Expanding, the left side is
     `b (3a − 2b − 8k + 3)`.
   - Here `b ≥ 0`. Substituting `a` and `b` gives `3a − 2b − 8k + 3 = 3n − 5s + 2 − 8k`, and
     `3n − 5s + 2 − 8k ≥ 3(6t−1) − 10t + 2 − 8(t−1) = 7`.
3. **Conclusion.** Since `P_{t−1} > 0`, `L(s) = P_t + 3P_{t−1} > 0`. Also
   `u_s = P_{t−1}/(P_t + 3P_{t−1}) = 1/(ρ_t + 3)`, and `ρ_t ≥ G_t / t`. So
   `u_s ≤ t/(G_t + 3t) = t/(3n − 5s + 2)`. ∎

Exact check: no violation for `t ≤ 24` and `6t − 1 ≤ n < 6t + 40` (`crude_bounds.py`).

**Corollary 3.** For `1 ≤ s ≤ 2t`, `L(s) ≥ w_t(n−1) · Λ(s)`, where
`Λ(s) = ∏_{σ=1}^{s−1} (1 − 4ū_σ)`. Each factor is positive: `3n − 5σ + 2 ≥ 8t + 4` for
`σ ≤ 2t − 1`, so `4ū_σ ≤ 4t/(8t + 4) < 1/2`.

*Proof.* `L(σ+1) = L(σ)(1 − 4u_σ)` by Lemma 2, and `L(1) = w_t(n−1)`. ∎

## 4. The bases `s = 1, 2, 3` (closed form, every `n ≥ 6t − 1`)

Write `R(s) = V B(s) / L(s)²`. In each case `ρ` below is `ρ_t(n − s)`.

**`s = 1`, every `t ≥ 1`.**
- Put `W = w_t(n−1)`, `q = V_{t−1}(n−1)/W` and `ρ = 3(n − t)/t ≥ 15 − 3/t ≥ 12`. Then
  `q ≤ 1/(ρ − 1) ≤ 1/11`.
- From `V_t(n) = V_t(n−1) + 3V_{t−1}(n−1)`, `V = W(1 + 4q)`. Also `B(1) = 4qW` and `L(1) = W`.
- So `R(1) = 4q(1 + 4q) ≤ (4/11)(15/11) < 0.50`.

**`s = 2`, every `t ≥ 2`.**
- Put `W = w_t(n−2)` and `ρ = 3(n − t − 1)/t ≥ 15 − 6/t ≥ 12`.
- `V_t(n) = V_t(n−2) + 6V_{t−1}(n−2) + 9V_{t−2}(n−2)`. So
  `V ≤ W (ρ/(ρ−1) + 6/(ρ−1) + 9/(ρ(ρ−1))) = W (ρ+3)²/(ρ(ρ−1))`.
- `B(2) ≤ 4W (4/(ρ(ρ−1)) + 1/ρ) = 4W(ρ+3)/(ρ(ρ−1))`.
- `L(2) ≥ W(1 − 1/ρ)`.
- So `R(2) ≤ 4(ρ+3)³/(ρ−1)⁴`. This decreases in `ρ` and equals `0.922` at `ρ = 12`. At `n = 6t − 1`,
  `ρ → 15` as `t → ∞`, and the bound tends to `0.607`. For larger `n`, `ρ` is larger. (`t = 1` is exact: `R(2) ≤ 1`, with equality at `n = 5`.)

**`s = 3`, every `t ≥ 3`.**
- Put `W = w_t(n−3)` and `ρ = 3(n − t − 2)/t ≥ 15 − 9/t ≥ 12`.
- `V ≤ W (ρ/(ρ−1))(1 + 3/ρ)³`, from `(1+3z)³`.
- `B(3) ≤ 8W (8/(ρ²(ρ−1)) + 4/ρ²) = 32W(ρ+1)/(ρ²(ρ−1))`.
- `L(3) ≥ W(1 − 2/ρ)`, dropping the positive term `w_{t−2}`.
- So `R(3) ≤ 32(ρ+3)³(ρ+1)/(ρ²(ρ−1)²(ρ−2)²)`.
- This decreases in `ρ`, since `3/(ρ+3) + 1/(ρ+1) < 2/ρ + 2/(ρ−1)`. It equals `0.806` at
  `ρ = 12`. At `n = 6t − 1` it tends to `0.401` as `t → ∞`, since then `ρ → 15`.
- **`t = 2` is not covered.** There `ρ ≥ 10.5`, and the bound is about `1.26` at `n = 11`. The
  case `t = 2`, `s = 3` rests on §6 (exact check), and independently on
  `QCode.hamming_bound_five` in Lean.

## 5. A single upper bound on `B(s)`

Put `N = n − s`, `R = 3(N − t + 1)` and `ρ = R/t`. Since `s ≤ 2t` and `n ≥ 6t − 1`,
`R ≥ 9t`, so `ρ ≥ 9`. For real `0 ≤ u ≤ t`, let

    F(u) = Γ(t + 1) / (Γ(t − u + 1) R^u).

At an integer `h`, `F(h) = t(t−1)⋯(t−h+1) / R^h`.

**Lemma 5.** For `1 ≤ s ≤ 2t`,

    B(s) ≤ 2^s w_t(N) · ρ/(ρ − 1) · F(s/2) · (1 + √q̃)^s,    with q̃ = (t − s/2 + 1)/R.

*Proof.*
1. *Rewrite (1.2).* By (1.2), `B(s) = 2^s ∑_r C(s, r) ∑_{k_r ≤ h ≤ t} w_{t−h}(N)`, where
   `k_r = ⌈(s + r)/2⌉`: `r` counts in `S_s(2h − s)` iff `h ≥ (s + r)/2`. An empty inner sum
   (`k_r > t`) contributes `0`.
2. *Tail of the volume.* `w_{t−h}(N)/w_t(N) = ∏_{i<h} (t − i)/(3(N − t + 1 + i)) ≤ F(h)`.
   Since `F(h+1)/F(h) = (t − h)/R ≤ 1/ρ`, this gives
   `∑_{h ≥ k} w_{t−h}(N) ≤ w_t(N) F(k) ρ/(ρ − 1)`.
3. *Interpolate.* `(d/du) log F(u) = ψ(t − u + 1) − log R`, where `ψ = Γ'/Γ`. Two facts
   about `ψ` are used: `ψ(y) < log y` for `y > 0`, and `ψ` is increasing on `(0, ∞)`.
   - On `[0, t]` the derivative is `< log(t + 1) − log R < 0`, so `F` decreases and
     `F(k_r) ≤ F((s + r)/2)`. Here `(s + r)/2 ≤ k_r ≤ t` whenever the term is nonzero.
   - On `[s/2, (s + r)/2]`, `ψ` increasing gives `ψ(t − u + 1) ≤ ψ(t − s/2 + 1)`. So the
     derivative is `≤ log(t − s/2 + 1) − log R = log q̃`, and
     `F((s + r)/2) ≤ F(s/2) q̃^{r/2}`.
4. *Sum over `r`.* `∑_r C(s, r) q̃^{r/2} = (1 + √q̃)^s`. ∎

**The bound `E(s)`.** Combine Lemma 5 with:
- `V ≤ w_t(n) ρ₀/(ρ₀ − 1)`, where `ρ₀ = 3(n − t + 1)/t`;
- Corollary 3, `L(s) ≥ w_t(n−1) Λ(s)`;
- `w_t(n)/w_t(n−1) = n/(n − t)` and `w_t(n−s)/w_t(n−1) = ∏_{i=0}^{s−2} (1 − t/(n − 1 − i))`.

Then `R(s) := V B(s)/L(s)² ≤ E(s)`, where

    E(s) = n/(n−t) · ρ₀/(ρ₀−1) · ∏_{i=0}^{s−2}(1 − t/(n−1−i)) · ρ/(ρ−1) · 2^s F(s/2) (1+√q̃)^s / Λ(s)².

Sanity check: `E(s)` is at least the exact `R(s)` for `t ≤ 25` and `n ≤ 6t + 9`
(`crude_closing.py`).

## 6. Small `t`: an exact computer check

For each `t` and each `1 ≤ s ≤ 2t`, `L_t(s)² − V_t B_t(n, s)` is a polynomial in
`x = n − (6t − 1)`. The scripts compute it exactly from the closed forms (1.1) and (1.2):
- `qhb/uniform_t_int.py` in integers, after scaling by `(t!)²`;
- `qhb/uniform_t.py` in rationals, for `t ≤ 40`.

All coefficients are `≥ 0` for every `t` checked: `t ≤ 109`, `121 ≤ t ≤ 126` and
`139 ≤ t ≤ 141` (`qhb/uniform_t_int_out.txt`). So (★) holds for every `n ≥ 6t − 1` when `t ≤ 59`, which is all the
proof needs.

The integer script detects failures:
- with `B` doubled, it reports negative coefficients at `s = 2`;
- at `n₀ = 6t − 2` and `t = 1`, it reports them at `s = 2`.

## 7. Large `t`: `E(s) ≤ 1` for `t ≥ 60` and `4 ≤ s ≤ 2t`

Bases `s = 1, 2, 3` are §4. For `s ≥ 4` the argument has three steps.

**Step 1: `E(s)` decreases in `n`.** Treat `n ≥ 6t − 1` as real and fix `t` and `s`.
- These factors visibly decrease in `n`: `n/(n − t)`, `ρ₀/(ρ₀ − 1)`, `ρ/(ρ − 1)`, `q̃`, and
  `1/Λ(s)²` (since `ū_σ` decreases).
- `F(s/2) = const · (n − s − t + 1)^{−s/2}`. Pair `(n − s − t + 1)^{−1/2}` with each of the
  `s − 1` factors `1 − t/(n − 1 − i)`; the leftover `(n − s − t + 1)^{−1/2}` decreases.
- *Each pair decreases.* Put `M = n − s − t + 1 ≥ 3t`. For `i ≤ s − 2`, the log-derivative of a
  pair is
  `t/((n−1−i)(n−1−i−t)) − 1/(2M)`.
- Since `n − 1 − i − t ≥ M` and `n − 1 − i ≥ M + t`, this is
  `≤ t/(M(M + t)) − 1/(2M) ≤ 0`, because `M ≥ t`.

So it suffices to take `n = n₀ = 6t − 1`.

**Step 2: bases `s = 4, 5` at `n₀`, every `t ≥ T₀`.** At `n₀`, `ρ₀ = 15` exactly.

For `s = 4`: `R = 3(5t − 4)` and `q̃ = (t − 1)/(3(5t − 4))`. Then `E(4)` is at most
- `(6t−1)/(5t−1) · 15/14`,
- times `(5/6)³`,
- times `(15t − 12)/(14t − 12)`,
- times `16 t(t − 1)/(9(5t − 4)²)`,
- times `(1 + 15^{−1/2})⁴`,
- divided by `∏_{σ=1}^{3} ((14t − 1 − 5σ)/(18t − 1 − 5σ))²`.

Two facts justify the replacements:
- every factor `1 − t/m` with `m < 6t` is `< 5/6`;
- `q̃ < 1/15`.

Every remaining factor decreases in `t`. For `t(t−1)/(5t−4)²`, the log-derivative is negative
because `(2t − 1)(5t − 4) < 10t(t − 1)` for `t ≥ 2`. So this is at most its value `G₄(T₀)` at
`t = T₀`.

For `s = 5`: `R = 15(t − 1)`. By Wendel's inequality, `Γ(t − 1)/Γ(t − 3/2) ≤ (t − 3/2)^{1/2}`,
so `F(5/2) ≤ t(t−1)(t−3/2)^{1/2}/R^{5/2} ≤ t/(15^{5/2}(t − 1))`. The same steps give `G₅(T₀)`.

Certified enclosures (`crude_closing_arb.py`, arb at 200 bits):
`G₄(60) ∈ [0.6608022627 ± 4.4·10⁻¹¹]` and `G₅(60) ∈ [0.6024127278 ± 3.4·10⁻¹¹]`.

**Step 3: `E(s+2) ≤ E(s)` at `n₀` for `4 ≤ s ≤ 2t − 2`.**

*The exact ratio.* Put `R' = R − 6`, the `R` of `s + 2`. Then
`log(E(s+2)/E(s))` is the sum of seven terms:
1. `log(1 − t/(n−s)) + log(1 − t/(n−s−1))`, from the two new factors of the product;
2. `log[ρ'(ρ−1)/(ρ(ρ'−1))]`;
3. `2 log 2`;
4. `log((t − s/2)/R') + (s/2) log(R/R')`, since
   `F_{s+2}((s+2)/2)/F_s(s/2) = (t − s/2) R^{s/2} / R'^{s/2+1}`;
5. `(s + 2) log(1 + √q̃') − s log(1 + √q̃)`;
6. `−2 log(1 − 4ū_s) − 2 log(1 − 4ū_{s+1})`.

*Bounding each term:*
- (1) is `≤ 2 log(1 − t/(n − s))`.
- (2): `ρ ≥ ρ' ≥ 9`. Here `ρ' = R'/t` and `R' = R_{s+2} ≥ R_{2t} = 3(n₀ − 3t + 1) = 9t`. So (2) is `≤ 6/(tρ(ρ'−1)) ≤ 1/(12t)`.
- In (4), `(s/2) log(R/R') ≤ 3s/R'`.
- (5): `q̃' ≤ q̃`, because `6(t − s/2 + 1) ≤ 9t ≤ R`. So (5) is `≤ 2 log(1 + √q̃')`.
- (6) is `≤ −4 log(1 − 4ū_{s+1})`.

So `log(E(s+2)/E(s)) ≤ Φ(t, s)`, where

    Φ = 2log(1 − t/(n₀−s)) + 1/(12t) + 2log 2 + log((t − s/2)/R') + 3s/R'
        + 2 log(1 + √((t − s/2)/R')) − 4 log(1 − 4t/(3n₀ − 5s − 3)),

with `R' = 3(5t − 2 − s)` and `3n₀ − 5s − 3 = 18t − 6 − 5s`.

*Compare with a limit function.* Let `x = s/t ∈ [0, 2]` and `q_∞(x) = (1 − x/2)/(3(5 − x))`. Then
`Φ(t, s) ≤ Φ_∞(x) + 7.367/t`, where

    Φ_∞(x) = 2log((5−x)/(6−x)) + 2log 2 + log q_∞ + x/(5−x) + 2log(1 + √q_∞)
             − 4 log((14−5x)/(18−5x)).

*The error terms.* These use `s ≤ 2t − 2`, so `5t − s − 2 ≥ 3t` and `14t − 5s ≥ 4t + 10`.
- Term 1: `(a−1)/(b−1) ≤ a/b`, so there is no error.
- Term 2 contributes `1/(12t)`.
- Term 4: `log(1 + 2/(5t − s − 2)) ≤ 2/(3t)`.
- Term 5: `x/(5−x) · 2/(3t) ≤ 4/(9t)`.
- Term 6: `√(1/15) · 2/(3t)`.
- Term 7: `−4 log(1 − 6/(14t − 5s)) ≤ 24/(4t + 4) ≤ 6/t`.

The total is `≤ 7.367/t`.

*Interval check.* `Φ_∞` is a sum of three terms that decrease in `x` and two that increase. So
on `[a, b]`, `Φ_∞ ≤ dec(a) + inc(b)`. With 4000 intervals, this gives
`max_{[0,2]} Φ_∞ ≤ −0.1445604843`, and `ε(60) ∈ [0.1227762840 ± 4.0·10⁻¹¹]`, so
`max Φ_∞ + ε(60) < 0`. The certified check is `crude_closing_arb.py` (python-flint
arb balls at 200 bits; each printed `True` holds for every point of the balls). The 60-digit
decimal version is `crude_closing.py`. Since
`7.367/60 = 0.12278`, `Φ < 0` for every `t ≥ 60`.

**Conclusion.** Let `t ≥ 60`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`.
- For `s ≤ 3`: `R(s) ≤ 1` by §4.
- For `s ≥ 4`: `R(s) ≤ E(s)`. By Step 1, `E(s)` at `n` is at most `E(s)` at `n₀`. Steps 2 and 3
  give `E(s) ≤ max(E(4), E(5)) ≤ max(G₄(60), G₅(60)) < 1` at `n₀`.

Together with §6, **(★) holds for every `t ≥ 1`, `n ≥ 6t − 1` and `1 ≤ s ≤ 2t`.** ∎

**Consequence.** Combine (★) with:
- the Li–Xing LP and the two-centre identity (`QCode.hamming_bound_of_lloyd`, in Lean);
- Rains' bound `n ≥ 6t − 1` for every `((n, K ≥ 2, 2t + 1))` code (quant-ph/9611001, Thm 15).

This proves Zhang–Chen's Theorem 1, `K V_t(n) ≤ 2ⁿ`, for every qubit code with `d = 2t + 1`.
`d = 2t + 2` follows by `DistGE.mono`.

## 8. Comparison with Zhang–Chen

What it keeps:
- the reduction (their Eq. 2–4);
- Rains' bound;
- the ratio bound `u_s ≤ t/(18t − 5s − 1)` at `n₀`, which Lemma 3 proves for every `n`.

What it replaces:
- the exact intersection count;
- the length monotonicity (their Eq. 6);
- the node–edge charging and the certificates P1–P4 (S4–S8).

In their place it uses the crude count `B` (§1, already in Lean), Lemma 5, and Steps 1–3. Both
proofs use a computer. Theirs expands four polynomial identities, as stated in their text. This
one checks coefficient signs for `t ≤ 59`, and the constants of §7 in 60-digit arithmetic.

The main text of Zhang–Chen was read directly. Their supplement was seen only through a summary,
and no step here depends on it.

## 9. Lean estimate

| Part | Lines |
|---|---|
| Lemmas 2–3, Corollary 3 (generating functions, recurrence, induction) | 300–500 |
| Bases `s = 1, 2, 3` | 200–300 |
| Lemma 5, with real `F(u)` (Γ, ψ < log, Wendel); avoidable via integer `s` parity | 300–600 |
| Steps 1–3 (real-analysis monotonicity, the `Φ` bound) | 600–1200 |
| The interval check of `Φ_∞` on `[0, 2]` and `G₄`, `G₅` (via `norm_num` on rational bounds of `log`) | 300–800 |
| `t ≤ 59` by exact polynomial checks; only feasible for small `t` | doubtful beyond `t ≈ 6` |
| Rains for every `t` and every code | 1500–3000, low confidence |

The case `t ≤ 59` is a problem for Lean. A smaller `T₀` would help; it needs sharper error terms
in §7, as `T₀ = 51` already passes with no margin. A Lean proof for every `t` needs the analytic
argument down to small `t` and certificates below that, or a cleaner bound.

## 10. Rains' bound, as used

Source: Rains, *Quantum shadow enumerators*, quant-ph/9611001 v2 (journal reference IEEE Trans.
Inf. Theory 45 (1999) 2361–2366). Quoted from the arXiv PDF, extracted with pdftotext.

**Theorem 15**, verbatim: "Also from [6], we get the following: **Theorem 15.** If a
((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 if l < 5, and
d ≤ 2m + 2 if l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
((6m − 1, 1, 2m + 1)) (in particular, K = 2). In particular, any quantum code of length n can
correct at most ⌊(n+1)/6⌋ errors."

**What it gives.** Let `d = 2t + 1` and write `n = 6m − 1 + l`.
- If `l < 5`, then `t ≤ m`, so `n ≥ 6t − 1`.
- If `l = 5`, then again `t ≤ m`, so `n ≥ 6t + 4`.

So every `((n, K, 2t+1))` with `K > 1` has `n ≥ 6t − 1`, which is what the proof uses.

**Where the proof lives.**
- **Provenance.** Theorem 15 has no proof in the paper. Its only justification is
  "Also from [6]". Reference [6] is the shadow paper for additive self-dual codes. For
  Theorem 14, Rains remarks that "the version in [6] is stated in terms of additive codes;
  however, the proof makes no assumptions of integrality, so carries over directly." So the
  quantum statements rest on [6] together with this no-integrality remark.
- Theorem 14, the pure self-dual case `((6m + l, 1, d))`, has the proof note: "The proof is
  outside the scope of this paper; see [6] for more details. (It should be noted that the version
  in [6] is stated in terms of additive codes; however, the proof makes no assumptions of
  integrality, so carries over directly.)"
- Reference [6] is "E. M. Rains, Shadow bounds for self-dual codes, manuscript in preparation."
  A paper with this title appeared in IEEE Trans. Inf. Theory 44 (1998) 134–139.
- I did not find an open copy, so I cannot say whether the published version contains the
  `GF(4)`-additive, or quantum, case.
- The arXiv abstract of v1 said "any pure code". The comments of v2 say the bound was
  strengthened "to impure codes".

**How Theorem 15 follows from Theorem 14 (reconstruction, not from the source).** The numbers
match a shift by one: Theorem 14 at length `n + 1 = 6m + l` and distance `d + 1` gives exactly
Theorem 15 at `(n, d)`.
- The natural map takes a `K = 2` subcode with basis `|0_L⟩, |1_L⟩` to the state
  `(|0_L⟩|0⟩ + |1_L⟩|1⟩)/√2` on `n + 1` qubits.
- Detectability makes every `E ⊗ F` with `F ≠ I` and `wt E ≤ d − 1` have zero expectation.
- But `E ⊗ I` with `1 ≤ wt E ≤ d` has expectation `c(E)`. This is zero only if the code is
  **pure** up to weight `d`.
- So this gives Theorem 15 for pure codes from Theorem 14. For impure codes, the source has no
  written argument that I can find. Presumably it is done at the level of the enumerators
  `A`, `B`, `S`, since the source says the proof of Theorem 14 "makes no assumptions of integrality".

**Conclusion.** Both proofs depend on Rains' bound for impure general codes with `K > 1`: this
one, and Zhang–Chen's, which cites it for the same reduction. Its published proof is not
available to me, and the paper's derivation is only a reference. This is an **open dependency**.
It should be resolved by:
- locating the 1998 paper and the impure argument; or
- proving it here. One route: the library's shadow LP for general impure codes
  (`QCode.shadowCoeff_nonneg`, `QCode.shadow_macWilliams` in `WeightEnumerator.lean`, and
  `QCode.not_distGE_of_shadowLP_le` in `LinearProgramming.lean`) together with a parametric
  certificate for every `n`. No such certificate is known to me.

**In the library now:**
- shadow positivity and the shadow MacWilliams identity for every qubit code, impure included;
- the shadow-LP non-existence theorem for every `K ≥ 2^{n−r}`;
- Rains by per-`t` certificates: `t ≤ 3` for every code (`Quantum/Code/HammingBound/Five.lean`, `Quantum/Code/HammingBound/Small.lean`), and
  `t ≤ 7` for stabilizer codes (`StabCode.rains_odd`).

`ImpureCodeQuditShadow.lean` has the qudit analogue: `quditShadowCoeff_nonneg` and
`quditShadow_lp`.

## 11. Toward Lean for every `t`

**Lower threshold, certified** (`qhb/crude_small_t_arb.py`, arb balls). At `n₀`:
- (a) `E(s) < 1` for `4 ≤ t ≤ 12` and every `4 ≤ s ≤ 2t`. The largest value is `≤ 0.99303`, at
  `t = 4`.
- (b) `E(4), E(5) < 1`, and the exact `Φ(t, s) < 0`, for `13 ≤ t ≤ 59` and `4 ≤ s ≤ 2t − 2`. The
  largest `Φ` is `≤ −0.00902`, at `t = 13`.

With Step 1 and §7 (`t ≥ 60`), **(★) holds for every `t ≥ 4` with no polynomial-coefficient
checks**. The cases `t ≤ 3` are in Lean already (`hamming_bound_three`, `five`, `seven`).

The margins at `t = 4` and `t = 13` are thin but certified. A Lean version must reproduce the
same bounds exactly, or use the polynomial route for those few `t`.

**Lean stages** (each ≤ 800 lines; estimates):

| Stage | Content | Lines |
|---|---|---|
| 1 | Generic lemmas: closed form (1.1) from `krawtchouk`; Lemma 2; the three-term recurrence; Lemma 3 by induction; Corollary 3 | 500–800 |
| 2 | Lemma 5 in integer form, split by the parity of `s` (falling factorials; for odd `s` the bound `∑ C(s, r) q^{⌊r/2⌋} ≤ (1+√q)^{s+1}/(2√q)`); `R(s) ≤ E(s)` | 500–800 |
| 3 | Step 1 (monotonicity in `n`, by a discrete comparison of `n` and `n + 1`); bases `s = 1, 2, 3` | 400–700 |
| 4 | Step 3 for `t ≥ 60`: the `Φ` bound and an interval check of `Φ_∞` with rational bounds on `log` and `√`. Needs coarser intervals than 4000 | 600–800 |
| 5 | The finite checks for `4 ≤ t ≤ 59` (about 3500 inequalities) in rational form; compile time is the risk | 400–800 |
| 6 | Rains for impure codes and every `t`: blocked on paper (§10) | ? |

Total for (★): about 2400–3900 lines. Stage 6 is the real obstacle.

The odd-`s` form of Lemma 5 changes `E` slightly, so the checks in stages 4–5 would need to be
recomputed for the Lean form.

**A uniform symbolic proof that the coefficients of `L² − V B` in `n − (6t − 1)` are
nonnegative:** I see no structure that would give it. The coefficients have no evident
closed form. I would not plan on it.

## 12. Rains' bound for impure codes: exact linear programs, and a reduction

**Setup.**
- A `((n, K, d))` code with `K ≥ 2` has a subcode `((n, 2, d))`. Its distance is at least `d`
  (`DistGE.anti`).
- For `K = 2`, the library's shadow LP (`QCode.not_distGE_of_shadowLP_le`, with `r = n − 1`)
  applies to every code, impure included. Its constraints:
  - `A_i ≥ 0`, with `A_0 = 1`;
  - `2^r B_j = ∑_i A_i K_j(i)`;
  - `2^r S_j = ∑_i A_i (−1)^i K_j(i)`;
  - `B_j = A_j` for `j < d`, `B_j ≥ A_j` for `j ≥ d`, and `S_j ≥ 0`.
- Rains for `d = 2t + 1` needs no code at every `n ≤ 6t − 2`. With a lengthening lemma
  `((n, K, d)) → ((n+1, K, d))` (tensor with `|0⟩`), the single length `n = 6t − 2` suffices.
  The library has lengthening only for stabilizer codes. For `QCode` it is still to be proved,
  or else replaced by certificates at every `n`.

**(1) Exact infeasibility** (`qhb/rains_exact_lp.py`: phase-1 simplex in exact rationals with
python-flint fmpq, Bland's rule).
- *Validation.* For `t = 1, 2, 3` the program is infeasible at `n = 6t − 2` and feasible at
  `n = 6t − 1`. This matches the known thresholds.
- *Results.* The LP is infeasible at `n = 6t − 2` for every `t ≤ 9`. Runs for `t = 10, 11, 12` did not
  finish within about 10 minutes and were stopped. For example, `t = 9` (`n = 52`) has phase-1 optimum `3.6 · 10¹⁵`.
- *Certificates.* The Farkas vector converts exactly into the library's format: `wB_j ≤ 0` for
  `j ≥ d`, `wS ≥ 0`, `w_0 > 0`, `w_i ≥ 0`. `check_certificate()` verifies this in integers.
- *Size.* The certificates are small: at most 9 digits at `t = 6`, compared with 38 digits from
  the floating-point search at `t = 4`. Files: `qhb/rains_certs/t1.json` … `t9.json` (at most 11 digits at `t = 9`).
- *Lean.* Per `t`, they fit `QCode.not_distGE_of_shadowLP_le` and `decide` as in
  `Quantum/Code/HammingBound/Five.lean`. The `t = 2` certificate is exactly the library's `n = 10` one.

**(2) Which constraints matter.** The LP stays infeasible (`t ≤ 5`) when every `A_i` with
`i ≥ d` is made free. It becomes feasible when all `A_i`, `i ≥ 1`, are made free. So the
obstruction uses only:
- `A_0 = 1` and `A_i ≥ 0` for `1 ≤ i < d`;
- `B_j = A_j` for `j < d`;
- `S ≥ 0`.

The constraints `B_j ≥ A_j` (`j ≥ d`) never appear in the exact certificates: `wB_j = 0` for
`j ≥ d`.

**(3) Reduction to a `K = 1` state, at the level of enumerators.**
- Let the `K = 2` code have basis `|0_L⟩, |1_L⟩`, and let
  `ψ = (|0_L⟩|0⟩ + |1_L⟩|1⟩)/√2` on `n + 1` qubits.
- With Rains' normalisation (`A_j = K⁻² ∑_{wt E=j} |tr PE|²`, `B_j = K⁻¹ ∑ tr(PEPE†)`):
  - `∑_F |tr(M F)|² = 2 tr(MM†)` over the four Paulis `F`;
  - hence `A'(x, y) = x A(x, y) + y (B − A)(x, y)`.
- *Check of invariance.* With `B = 2 A∘M`, where `M(x, y) = ((x+3y)/2, (x−y)/2)`, one gets
  `A'∘M = ((x+3y)/2)(B/2) + ((x−y)/2)(2A − B/2) = xA + y(B − A) = A'`. So `A'` is
  self-dual-invariant, as for a `K = 1` code.
- *Low coefficients.* For `j ≤ d`, `A'_j = A_j + (B_{j−1} − A_{j−1}) = A_j ≥ 0`.

So an impure `((6t−2, 2, 2t+1))` gives a `K = 1` enumerator `A'` of length `6t − 1`. It is
invariant, with `A'_0 = 1` and `A'_j ≥ 0` (not `= 0`) for `1 ≤ j ≤ 2t + 1`. Theorem 14 (pure,
`A'_j = 0`) would exclude it if `A'_j = 0`. Replacing `A'_j = 0` by `A'_j ≥ 0` in Theorem 14's linear
program is a necessary condition for an impure code. **It is not sufficient to exclude one:**
(5) below shows that the relaxed program is feasible. The Bell reduction keeps invariance but
loses the distance condition.

**(4) Rains' `K = 1` argument, reconstructed.**
- *Invariant ring.* The invariants of `M` are generated by `u = x + y` (degree 1) and
  `w = y(x − y)` (degree 2). So `A' = ∑_k c_k u^{N−2k} w^k`, with `N = n + 1 = 6t − 1`.
  - The `c_k` with `k ≤ 2t + 1` are fixed, triangularly, by `A'_0, …, A'_{2t+1}`.
  - The `t − 2` coefficients `c_k` with `k ≥ 2t + 2` are free.
- *Shadow.* Here `u ↦ 2y` and `w ↦ −(x² − y²)/2`, so
  `S' = ∑_k c_k (2y)^{N−2k} (−(x²−y²)/2)^k`.
  - The free top coefficients govern the lowest shadow coefficients.
  - Rains' Theorem 12 gives `S'_{N−2k−1} = 0` for self-dual `K = 1`.
- *The argument.* Bürmann–Lagrange inversion writes a particular shadow coefficient as a linear
  form in `A'_0 = 1` and `A'_1, …, A'_{2t+1}`, and shows it negative when all `A_j'` (`j ≥ 1`)
  vanish.
- *The impure case.* The hoped-for sign condition (the coefficients of `A'_1, …, A'_{2t+1}`
  being `≤ 0`) cannot hold. By (5), the `K = 1` program with `A'_j ≥ 0` is feasible, so no
  linear form of this kind can be negative on all of it.
- *Integrality.* Nothing here uses integrality, consistent with Rains' remark. The obstacle for
  impure codes is the lost distance information, not integrality.

**(5) The Bell-form linear program is too weak for impure codes** (`qhb/rains_bell_lp.py`,
exact).
- *Parametrisation.* Put `A' = ∑_k c_k (x+y)^{N−2k} (y(x−y))^k` and `C(w) = ∑ c_k w^k`.
  Under the shadow map, `u ↦ 2y` and `w ↦ −(x² − y²)/2`, so
  `S'_{N−2i} = (−1)^i 2^N ∑_{k≥i} C(k, i) 8^{−k} c_k`.
  Hence **`S' ≥ 0` iff `C((1 − z)/8)` has nonnegative coefficients in `z`**.
- *Pure case, validated.* Impose `A'_0 = 1`, `A'_j = 0` for `1 ≤ j ≤ 2t + 1`, `A'_j ≥ 0` and
  `S' ≥ 0`. This is **infeasible** at `N = 6t − 1` and feasible at `N = 6t`, and also feasible
  with only `A'_j = 0` for `j ≤ 2t`, for `t = 1, …, 4`. That is Rains' Theorem 14, reproduced.
- *Impure case.* Replace the purity condition by `A'_j ≥ 0` for all `j`. The LP is then
  **feasible** at `N = 6t − 1` for every `t ≤ 5`.
- *Why.* `A' = xA + y(B − A)` is `M`-invariant for every `K = 2` code, whatever its distance.
  The distance condition `B_j = A_j` (`j < d`) is not visible in `A'` alone. It says that
  `A'_j = A_j` for `j ≤ d`, where `A` is linked to `A'` only through `B = 2A∘M`.
- *Consequence.* **Theorem 14 for Bell-form enumerators with impure profiles is false as a
  linear-programming statement.** The impure case cannot be reduced to the `K = 1` argument by
  the Bell state alone; it needs the pair `(A, B)`. The target is therefore the `K = 2` linear
  program itself (§12 (1)–(2)): a family of dual certificates for every `t`.

**(6) A closed-form dual certificate for every `t`** (`qhb/rains_closed_form.py`).
- *Structure of the exact certificates* (relaxed LP, `t ≤ 9`):
  - `w_i = 0` exactly for `2t ≤ i ≤ n`, and `w_i > 0` for `i < 2t`;
  - `wB` is supported on `j ≤ 2t`;
  - `wS` is supported on `{0} ∪ [2, 2t − 1]`.
- *The resulting product form.* Put `g_B(i) = ∑_j wB_j K_j(i)` and `h(i) = ∑_j wS_j K_j(i)`.
  The zeros force `g_B − h` to vanish at the even, and `g_B + h` at the odd, integers of
  `[2t+1, 6t−2]`. Since both have degree `≤ 2t`,

      g_B(i) − h(i) = (β/2) (2i − 5t)      ∏_{k=t+1}^{3t−1} (i − 2k),
      g_B(i) + h(i) = (β/2) (2i − 15t + 8) ∏_{k=t}^{3t−2} (i − 2k − 1),     β > 0.

  The constants `−5t/2` and `−(15t−8)/2` were read off the exact LP duals for `t ≤ 9`, and
  `β` is the same in both lines.
- *Recovering the weights.* `wB_j = 4^{−n} ∑_i g_B(i) K_i(j)` and
  `wS_j = 4^{−n} ∑_i h(i) K_i(j)`, using `∑_i K_j(i) K_i(l) = 4ⁿ δ_{jl}`. Then
  `w_i = g_B(i) − (−1)^i h(i) − 2^{n−1} wB_i`.
- *Exact check.* For **every `t ≤ 80`** this is a valid library certificate for
  `QCode.not_distGE_of_shadowLP_le` with `r = n − 1`: `wB_j = 0` for `j > 2t`, `wS ≥ 0`,
  `w_0 > 0`, `w ≥ 0`. It takes seconds and needs no LP. So **Rains holds for every code, impure
  included, at `n = 6t − 2`, for `t ≤ 80`.**
- *Hypergeometric structure.* Checked exactly for `t ≤ 20`, with `n = 6t − 2`:
  - `wS_0 = wB_0/2`, `wS_1 = 0`, `wS_2 = wB_0 (t−1)/(2(3t−1))`,
    `wS_3 = wB_0 · 3(t−1)/(2(3t−1)(3t−2))`;
  - `wS_{j+2}/wS_j = (2t−2−j)/(n−j)` for even `j ≥ 2`;
  - `wS_{j+2}/wS_j = (2t−1−j)(j+1)/((j−1)(n−1−j))` for odd `j ≥ 3`;
  - `w_1 = w_0 (n−2)/n`;
  - `w_{i+2}/w_i = (2t−2−i)/(n−i)` for even `i`;
  - `w_{i+2}/w_i = (2t−1−i)(n−3−i)/(n−1−i)²` for odd `i`.
- *Binomial form.* For example, `w_{2k} = w_0 · C(t−1, k)/C(3t−1, k)` and
  `w_{2k+1} = w_1 ∏_{l<k} (t−1−l)(3t−3−l)/(3t−2−l)²`.
  - Every ratio is positive on the support, and vanishes exactly where the support ends.
  - So positivity of the whole certificate follows from these recurrences and the base values,
    which are positive (`w_0 > 0` is a positive multiple of `wB_0 > 0`).
- *What remains for every `t`.* A proof that the Krawtchouk transforms of the two product
  polynomials satisfy these closed forms. These are hypergeometric double-sum identities, and
  the natural tool is Zeilberger/WZ: define `wB`, `wS` by closed forms and verify the
  transform identity. I have not done it. Its validity is checked exactly for `t ≤ 80`.

**(7) The shadow weights in closed form; what is proved.** Notation as in (6), with
`(a)_k↓ = a(a−1)⋯(a−k+1)`.
- **Support and vanishing — proved.**
  - `deg g_B ≤ 2t`, and `K_j(i)` has degree `j` in `i`, so `wB_j = 0` for `j > 2t`.
  - `Dp` and `Dm` have the same leading term `2 i^{2t}`, so `deg h ≤ 2t − 1` and `wS_j = 0` for
    `j ≥ 2t`.
  - For `i > 2t`: `g_B(i) − (−1)^i h(i)` is `Dm(i)` (even `i`) or `Dp(i)` (odd `i`). Both vanish
    there, and `wB_i = 0`, so `w_i = 0`.
- **`w_{2t} = 0`, which also explains the constant `−5t/2` — proved.**
  - The leading coefficient of `K_j(i)` in `i` is `(−4)^j/j!`. So `wB_{2t} = 2 (2t)!/16^t`.
  - Then `w_{2t} = Dm(2t) − 2^{n−1} wB_{2t}`.
  - `Dm(2t) = (4t − c) ∏_{k=t+1}^{3t−1} (2t − 2k) = (c − 4t) 2^{2t−1} (2t−1)!`, where `c` is the
    constant (here `c = 5t`), while `2^{n−1} wB_{2t} = 2^{2t−2} (2t)!`.
  - So `w_{2t} = 0` iff `c − 4t = t`, i.e. `c = 5t`.
- **The constant `−(15t−8)/2`.** By symmetry,
  `wS_1 = 4^{−n} ∑_i h(i) 3^i C(n,i)(3n − 4i)/(3n)`. So `wS_1 = 0` is
  `Cov(h(I), I) = 0` for `I ~ Bin(n, 3/4)`. That condition is linear in the constant of `Dp`
  and fixes it. Its value `15t − 8` is checked exactly for `t ≤ 80` but not derived in closed
  form.
- **Closed form of `wS`** (exact for every `t ≤ 25`):

      wS_{2k}   = (wB_0/2) · C(t−1, k) / C(3t−1, k),
      wS_{2k+1} = (wB_0/2) · 3k · (t−1)_k↓ / ((3t−1) (3t−2)_k↓).

  - This includes `wS_0 = wB_0/2`, `wS_1 = 0`, the values at `j = 2, 3`, the two-step ratios of
    (6), and `wS_j = 0` for `j ≥ 2t`.
  - Every term is `≥ 0`, so **`wS ≥ 0` follows once this closed form is proved.**
  - The `w` family has the same even part, `w_{2k} = w_0 C(t−1, k)/C(3t−1, k)`. I have sent
    this to the session working on it.
- **Proof route, not finished.** It remains to show `∑_j wS_j K_j(i) = h(i)` for all `i`.
  - Write `1/C(3t−1, k) = 3t ∫₀¹ x^k (1−x)^{3t−1−k} dx`, and similarly for the odd part.
  - The `wS` generating functional becomes an integral of a constant-term extraction:
    `∑_k C(t−1, k) λ^k K_{2k}(i) = [y^0] (1+3y)^{n−i} (1−y)^i (1 + λ y^{−2})^{t−1}`.
  - The identity then reduces to evaluating `∫₀¹ (1−x)^{2t} [y^{2t−2}] G_i(y) (x + (1−x) y²)^{t−1} dx`
    against the product form of `h`.
  - Alternatively, use a Zeilberger recurrence in `i` for the single sum `∑_k (closed form)·K_{2k}(i)`,
    with Maxima's zeilberger package (now installed here), and compare with the explicit
    polynomial. I have not completed either.

**(8) Proof of the shadow weights for every `t`** (`qhb/rains_wS_proof_check.py`). This uses
the residue method of the tcount session's proof of the `w` family (`docs/research/rains/rains_w_family.md`,
branch `claude/tcount-lower-bounds-lean`, 63973b46), with the same notation.
- *Claim.* Put `u_j = 2^{n−1} wS_j`. Then
  - `u_{2k} = 2^{2t−1} (3t−1−k)!/(t−1−k)!` and `u_{2k+1} = 2^{2t−1} · 3k (3t−2−k)!/(t−1−k)!`
    for `0 ≤ k ≤ t−1`;
  - `u_j = 0` for `j ≥ 2t`.
  This is the closed form of (7), using `2^{n−1} wB_0 = v_0 = 2^{2t}·t·(3t−1)!/t!`. By Krawtchouk
  inversion, it is equivalent to

      (II)  ∑_j u_j K_j(i) = 2^{n−1} h(i) = 2^{n−2} (Dp − Dm)(i)   for 0 ≤ i ≤ n.

- *Left side.* Write `u_j = 2^{2t−1} (2t−1)! c_{2t−j}`. Then
  `c_{2l} = l C(2t−1+l, l)` and `c_{2l+1} = 3(t−1−l) C(2t−1+l, l)`.
  - From the series `∑ l C(2t−1+l, l) x^l = 2t x (1−x)^{−2t−1}` and
    `∑ (t−1−l) C(2t−1+l, l) x^l = ((t−1) − (3t−1) x)(1−x)^{−2t−1}`:
    `∑_r c_r z^r = P_u(z) (1−z²)^{−2t−1}`, with `P_u(z) = 2t z² + 3(t−1) z − 3(3t−1) z³`.
  - So `LHS/2^{2t−1} = (2t−1)! [z^{2t}] P_u(z) (1+3z)^{n−i} (1−z)^{i−2t−1} (1+z)^{−2t−1}`.
  - With `z = −s/(4+3s)` this becomes
    `(2t−1)! 2^{6t−5} Res_s R_u(s) (1+s)^{i−2t−1} u^{−2t−1}`, where `u = s(2+s)` and
    `R_u(s) = P_u(z)(4+3s)³`.
- *Right side, separately for `Dm` and `Dp`.* Put `F = (1+s)^{i−2t−1}` and `η = u^{−2t}`. From
  the w-family proof's Step 5:
  - `Dm = 2^{2t}(2t−1)! Res (2i − 5t) F η`;
  - `Dp = 2^{2t}(2t−1)! Res (2i − 15t + 8)(1+s) F η`.
  - Use `iF = (1+s)F' + (2t+1)F`, `i(1+s)F = (1+s)((1+s)F)' + 2t(1+s)F`,
    `((1+s)η)' = u^{−2t−1}(u − 4t(1+s)²)`, and integrate by parts. Then
    `Dm = 2^{2t}(2t−1)! Res F u^{−2t−1} Q_m` and `Dp = 2^{2t}(2t−1)! Res F u^{−2t−1} Q_p`,
    where

        Q_m = −2(u − 4t(1+s)²) + (2 − t) u,
        Q_p = (1+s) (−2(u − 4t(1+s)²) + (8 − 11t) u).

    (`Q_m + Q_p` is the `Q` of the w-family proof.)
- *Conclusion.* (II) is equivalent to `Res F u^{−2t−1} (R_u − 4(Q_p − Q_m)) = 0`. A direct
  expansion gives

      R_u(s) = 4(Q_p − Q_m)(s) = (48 − 48t) s + (72 − 64t) s² + (24 − 12t) s³

  identically in `s` and `t` (sympy, symbolic). So (II) holds for every `t` and every `i`. ∎
- *Consequences.*
  - Every `u_j ≥ 0`, so **`wS ≥ 0`**.
  - `wS_1 = 0`, and the constant `−(15t−8)/2` is now derived: it is the value for which (II)
    holds.
- *Checks.* The closed form of `u_j` agrees with the definition, exactly, for `t ≤ 20`. The
  binomial series are checked exactly, and the cubic identity symbolically.

**Theorem (Rains for every qubit code at `d = 2t + 1`, impure included), on paper.** No
`((n, K, 2t+1))` code with `K ≥ 2` exists for `n ≤ 6t − 2`. The proof assembles four parts:
- the closed-form certificate of (6), valid by (7) (support and vanishing), (8) (`wS ≥ 0`) and
  the tcount session's `w`-family proof (`w ≥ 0`, `w_0 > 0`, `2^r wB = v`);
- `QCode.not_distGE_of_shadowLP_le` with `r = n − 1` applied to a `K = 2` subcode;
- shorter lengths by the referee session's padding lift. Tensoring with `|0⟩` maps the
  enumerators to `A(x+y)^m`, `B(x+y)^m` and `S(2y)^m`. A certificate at `N` then becomes one at
  `N − m`, with weights `ω_l = ∑_k C(m, k) w_{l+k} ≥ 0`, `wS'_l = 4^m wS_{l+m} ≥ 0`, and
  `wB'_l = 2^m ∑_k C(m, k) wB_{l+k}`, which is `0` for `l ≥ d`.

This settles the impure case of Rains' Theorem 15, the dependency shared with Zhang–Chen, once
both proofs are refereed.

**Status.**
- Rains for impure codes is proved, by exact certificates, for `t ≤ 80` (closed form, §12 (6)),
  at `n = 6t − 2`. This covers all `n` only once the lengthening lemma for `QCode` is proved.
- For every `t`: proved on paper (§12 (8) and the Theorem after it), with the `w` family from the
  tcount session, and in Lean (`QCode.six_mul_sub_one_le_card_of_distGE`, `Quantum/Code/Rains/Final.lean`; the
  lengthening lemma is `QCode.not_distGE_of_lift_le`, `Quantum/Code/Rains/Lift.lean`). The Bell-form `K = 1` route
  does not work for impure codes
  (§12 (5)).

## 13. Lean interface: the parity form of Lemma 5 (shared by Stages 2–5)

Stage 2 (Lemma 5 in integer form) proposed this form, and it is adopted here. Stages 4–5 use it
too.

**Common data.** All quantities are real numbers (`ℝ`), with `t ≥ 1`, `n ≥ 6t − 1` and
`1 ≤ s ≤ 2t`.
- `V = volume t n` and `L(s) = lloyd t n s` (`Quantum/Code/HammingBound/Small.lean`).
- `B(s) = QHBGen.B t n s` (`Quantum/Code/HammingBound/Small.lean`), as an `ℕ` cast to `ℝ`.
- `R(s) = V B(s) / L(s)²`.
- `n₀ = 6t − 1`.
- `w(N, k) = 3^k C(N, k)`.
- `N = n − s`, `R = 3(N − t + 1)` (`R ≥ 9t`), `ρ = R/t` and `ρ₀ = 3(n − t + 1)/t`.
- `F(k) = t.descFactorial k / R^k`.
- `ubar t n σ = t/(3n − 5σ + 2)` and `Λ t n s = ∏_{σ ∈ Ico 1 s} (1 − 4 ubar t n σ)`.

**Stage 1 provides** (Lemmas 2–3, Corollary 3): `0 < Λ t n s` and
`w(n−1, t) · Λ t n s ≤ L(s)`. Names are as chosen by Stage 1.

**Parity form of Lemma 5.** These bounds are exact, with no square roots and no `Γ`:
- **Even `s = 2m`.** Here `k_r = m + ⌈r/2⌉` and `F(m + j) ≤ F(m) q^j` with `q = (t − m)/R`.
  Also `∑_r C(s, r) q^{⌈r/2⌉} = ∑_j C(s+1, 2j) q^j =: Pe(s, q)`. So
  `B(s) ≤ Bb(s) := 2^s w(N, t) ρ/(ρ−1) F(m) Pe(s, (t − m)/R)`.
- **Odd `s = 2m + 1`.** Here `k_r = m + 1 + ⌊r/2⌋` and `q = (t − m − 1)/R`. Also
  `∑_r C(s, r) q^{⌊r/2⌋} = ∑_j C(s+1, 2j+1) q^j =: Po(s, q)`. So
  `B(s) ≤ Bb(s) := 2^s w(N, t) ρ/(ρ−1) F(m + 1) Po(s, (t − m − 1)/R)`.
- `V ≤ w(n, t) ρ₀/(ρ₀ − 1)`.

**Definition.**

    E t n s := w(n, t) · ρ₀/(ρ₀ − 1) · Bb(s) / (w(n − 1, t) · Λ t n s)²

Stage 2 proves `V · B(s) ≤ E t n s · L(s)²`. With `E ≤ 1` for all `1 ≤ s ≤ 2t`, this gives the
hypothesis hpoly of `QCode.hamming_bound_of_lloyd`.

**Relation to §5.** Write `E_old` for the `E(s)` of §5. Then `E ≤ E_old` termwise. On paper:
- *Even `s`.* `q ≤ q̃` and `⌈r/2⌉ ≥ r/2`.
- *Odd `s`.* By Wendel, `F(m+1) ≤ F(s/2) · ((t − m)/R)^{1/2} ≤ F(s/2) q̃^{1/2}`. Then
  `1/2 + ⌊r/2⌋ ≥ r/2` and `q ≤ q̃`.

So §7 (`t ≥ 60`) applies to `E` unchanged. Numerically `E/E_old ≤ 0.7545` (`2 ≤ t < 40`, `n₀`).

**Recomputed finite checks** (`qhb/crude_parity_arb.py`, arb, certified):
- `E < 1` at `n₀` for every `4 ≤ t ≤ 59` and `4 ≤ s ≤ 2t`. The largest value is `≤ 0.5589`, a
  wider margin than `E_old`'s `0.993`.
- So Stage 5 needs only a direct check of `E(t, s) ≤ 1` at `n₀`, with no `Φ`. Step 1
  (monotonicity in `n`) extends it to every `n`. Step 1 holds for this form: the power of `R`
  is `m` or `m + 1`, at least `(s − 1)/2`, and `Pe`, `Po` have nonnegative coefficients in
  a `q` that decreases in `n`.
- For `t ≥ 60`, Stage 4 can either:
  - prove `E ≤ E_old` (this needs `Γ` and Wendel) and reuse §7; or
  - redo Step 3 for `E` within each parity class (`s → s + 2` keeps the parity). This avoids
    `Γ`, but needs a bound on `Pe(s+2, q')/Pe(s, q)` and `Po(s+2, q')/Po(s, q)`.
  The second is recommended for Lean. It is not yet worked out here.

### 13.1 Exact Lean-facing definitions (agreed interface)

All inputs are naturals; values are in `ℝ` (casts implicit). Assume `1 ≤ t`, `6t − 1 ≤ n` and
`1 ≤ s ≤ 2t`. Then `R ≥ 9t > 0`, `ρ, ρ₀ ≥ 9`, and every denominator is positive. There is no
`√`, no `Γ` and no real power. E is a rational function of `(t, n, s)`.

```
w N k     := 3^k * N.choose k                              -- ℕ
R t n s   := 3 * (n - s - t + 1)                            -- ℕ, ≥ 9t
ρ t n s   := (R t n s : ℝ) / t
ρ₀ t n    := (3 * (n - t + 1) : ℝ) / t
ubar t n σ := (t : ℝ) / (3 * n - 5 * σ + 2)
Λ t n s   := ∏ σ ∈ Ico 1 s, (1 - 4 * ubar t n σ)
-- parity split, s = 2m or s = 2m + 1:
F t n s   := if Even s then t.descFactorial m / R^m  else t.descFactorial (m+1) / R^(m+1)
q t n s   := if Even s then (t - m : ℝ) / R           else (t - m - 1 : ℝ) / R
P t n s   := if Even s then ∑ j ∈ range (m+1), (s+1).choose (2j)   * q^j
                       else ∑ j ∈ range (m+1), (s+1).choose (2j+1) * q^j
Bb t n s  := 2^s * w (n-s) t * ρ/(ρ-1) * F * P
E t n s   := w n t * ρ₀/(ρ₀-1) * Bb t n s / (w (n-1) t * Λ t n s)^2
```

- *Natural subtraction.* `n − s − t + 1`, `t − m` and `t − m − 1` are all `≥ 0` in this range.
  So writing them in `ℕ` and casting agrees with the real-valued expression.
- *Square-root forms.* These are only needed if Stage 4 prefers them:
  - `Pe(s, q) = ((1+√q)^{s+1} + (1−√q)^{s+1})/2 ≤ (1+√q)^{s+1}`;
  - `Po(s, q) = ((1+√q)^{s+1} − (1−√q)^{s+1})/(2√q) ≤ (1+√q)^{s+1}/(2√q)` for `q > 0`.
  The polynomial forms above are exact and tighter, so use them.

**Checks for exactly this `E`, in exact rationals** (`qhb/crude_E_exact.py`, 7 s):
- (a) `E t n₀ s < 1` for every `4 ≤ t ≤ 59`, `4 ≤ s ≤ 2t`. The maximum is `0.558822`, at
  `t = 59`; it increases slowly with `t`, toward about `0.56`.
- (b) Step 1, discrete: `E t (n+1) s ≤ E t n s` for `1 ≤ t ≤ 30`, `4 ≤ s ≤ 2t` and
  `n₀ ≤ n < n₀ + 40`. There are no violations.
- (c) `V · B(s) ≤ E t n s · L(s)²`, i.e. `R(s) ≤ E`, for `t ≤ 14`, `n₀ ≤ n < n₀ + 6` and every
  `1 ≤ s ≤ 2t`. There are no violations.

**Step 1, on paper, for this `E`.** Use the factor pairing of §7 Step 1, now discrete in `n`:
- `w(n, t)/w(n−1, t) = n/(n−t)`.
- `w(n−s, t)/w(n−1, t) = ∏_{i=0}^{s−2} (1 − t/(n−1−i))`.
- The power of `R` in `F` is `m` (even `s`) or `m + 1` (odd `s`), at least `(s−1)/2`. Pair
  `R^{−1/2}` with each of the `s − 1` factors, as in §7.
- `q` decreases in `n`, and `P` has nonnegative coefficients in `q`.
- `ρ/(ρ−1)`, `ρ₀/(ρ₀−1)` and `1/Λ²` decrease in `n`.

In Lean, the half-power pairing is easiest after squaring, or by grouping two factors of the
product with one factor `R`.

## 14. Stage 4: a log-free Step 3 within each parity class, for `t ≥ 60`

The target is the Lean `E = QHBStage2.E` at `n₀ = 6t − 1` (by Stage 3's `QHBStep1.E_le_E_n0`,
`n₀` suffices). The plan: show `E(s+2) ≤ E(s)` for `4 ≤ s ≤ 2t − 2` and `t ≥ 60`, together
with `E(4), E(5) < 1`. The script is `qhb/crude_step3_parity_arb.py` (arb balls, certified).

**Exact data at `n₀`.** Put `x = s/t`, `e = 1/t`, `δ = s mod 2` and `b = (s + δ)/2` (the `F`
exponent). Then:
- `N = n₀ − s = t(6 − x − e)`;
- **`R = 3(N − t + 1) = 3t(5 − x)` exactly**, and `R' = R − 6`;
- `q = (t − b)/R`.

**Factor bounds for `E(s+2)/E(s)`.** Each has an elementary proof.
1. `w(N−2, t)/w(N, t) = (N−t)(N−t−1)/(N(N−1)) ≤ (1 − t/N)² ≤ f₁ := (1 − 1/(6−x))²`.
2. `R'/(R'−t) · (R−t)/R ≤ 1 + 6/(R'(ρ−1)) ≤ f₂ := 1 + e/12`. This uses `R' ≥ 9t`.
3. The factor `2² = 4`.
4. `F_{s+2}(b+1)/F_s(b) = (t−b)/R' · (R/R')^b`. Use `(1 + y)^b ≤ 1/(1 − by)` for
   `y = 6/R'`, `by < 1`. Then
   `f₄ := (1 − x/2)/(3(5 − x − 2e)) · 1/(1 − (x + e)/(5 − x − 2e))`.
5. *The `P` ratio.* First, `q' ≤ q` (since `R ≥ 6(t − b)`), and `P` increases in `q`. So
   `P(s+2, q') ≤ P(s+2, q)`. From `C(s+3, k) = C(s+1, k) + 2C(s+1, k−1) + C(s+1, k−2)`:
   - even: `Pe(s+2) = (1+q) Pe(s) + 2q Po*(s)` with `Po* = ∑_j C(s+1, 2j+1) q^j`. Also
     `q Po* ≤ √q Pe`, since `Pe − √q Po* = (1−√q)^{s+1} ≥ 0`;
   - odd: `Po(s+2) = (1+q) Po(s) + 2 Pe*(s)` with `Pe* = √q Po + (1−√q)^{s+1}`, and
     `Po ≥ s + 1`.
   So `f₅ := 1 + q₀ + 2 min(1, √q₀ + [odd] (1 − a_low)^{s+1}/(s+1))`, where
   `q₀ = (1 − x/2)/(3(5 − x)) ≥ q` and `a_low` is a lower bound of `√q` on the interval.
   The `min(1, ·)` is justified by `Pe* ≤ Po`.
6. `Λ(s+2)/Λ(s) = (1 − 4ū_s)(1 − 4ū_{s+1})`, with `ū_{s+1} = t/(18t − 5s − 6)`. This gives
   `f₆ := (1 − 4/(18 − 5x − 6e))^{−4}`.

**Monotonicity.**
- `f₂`, `f₄` and `f₆` increase in `e`; `f₁` and `f₅` do not depend on `e`. So `e = 1/60` covers
  every `t ≥ 60`.
- In `x`: `f₁`, the first part of `f₄`, and `f₅` decrease; the second part of `f₄` and `f₆`
  increase.
- These are elementary from the formulas, and were also checked numerically on a grid. So on
  `[x_a, x_b]` the product is at most `dec(x_a) · inc(x_b)`.
- For odd `s ≥ x_a T`, the exponent `s + 1 ≥ max(6, ⌊x_a T⌋ + 1)` is fixed per interval.

**Certified results (arb):**
- `E(s+2)/E(s) ≤ 0.96808` (4000 intervals per parity), `≤ 0.97572` (400), `≤ 0.98443` (200),
  for every `t ≥ 60` and `4 ≤ s ≤ 2t − 2`.
- *Sanity check.* The pointwise bound is `≥` the exact rational ratio for every
  `60 ≤ t ≤ 90` (step 5) and every `s`.
- *Bases.* By the same factor-wise bounds, `E(4) ≤ 0.44533` and `E(5) ≤ 0.35702` for every
  `t ≥ 60`. Exact values at `t = 60`: `0.4393` and `0.3518`. For `s = 4`:
  - `F(2) = t(t−1)/R²` decreases in `t`;
  - `Pe(4, q) = 1 + 10q + 5q²` with `q < 1/15`.
  For `s = 5`:
  - `F(3) = t(t−2)/(3375(t−1)²) ≤ 1/3375`;
  - `Po(5, q) = 6 + 20q + 6q²`.
  The other factors are monotone in `t`, as in §7 Step 2.

**Conclusion for `t ≥ 60`.** `E(s) ≤ max(E(4), E(5)) < 1` for every `4 ≤ s ≤ 2t`. With Stage 5
(`4 ≤ t ≤ 59` by `decide`), the bases `s ≤ 3` and Steps 1–2, this gives (★) for every `t ≥ 4`
in a form that Lean can check.

**Done in Lean** (Stage 4 session, a6d4c91c on `claude/refute-conjectures-lean`:
`QHBStage4.E_le_one`, `QCode.hamming_bound_of_sixty_le`). It uses a sharper odd-case bound. The
identities `A ∓ √q B = (1 ∓ √q)^{s+1}` give `A² − qB² = (1−q)^{s+1} ≤ 1`, hence
`A ≤ uB` whenever `u² ≥ q + 1/(s+1)²` (`QHBParity.P_two_le_odd`). Together with
`(1 + a)^b ≤ (2 + ab)/(2 − ab)`, 40 intervals suffice, with maximum `0.9675`.

**Lean estimate for Stage 4** (≤ 800 lines if split as follows):
- The `P` recurrences and the bounds `q Po* ≤ √q Pe`, `Pe* = √q Po + (1−√q)^{s+1}` in Lean's
  `P` form. This needs Stage 2's parity identity, `P = Pe` or `Po`. About 200 lines.
- Factor bounds 1–6 at `n₀`, including `(1 + y)^b ≤ 1/(1 − by)` and `q' ≤ q`. About 250 lines.
- The interval split: 200 intervals per parity. Each step needs rational bounds for `√q₀` and
  `(1 − a_low)^{s+1}`, then `norm_num`. As a single generated file that is 400 `norm_num`
  goals. About 200 lines of driver plus generated data; compile time is the risk.
- Bases `E(4)`, `E(5)` for `t ≥ 60`. About 100 lines.

Total about 750 lines plus generated data.
