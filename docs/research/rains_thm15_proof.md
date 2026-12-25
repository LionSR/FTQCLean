# Rains' Theorem 15 for every qubit code, impure and nonadditive included: a proof

Status: **a complete proof on paper, not yet refereed as a whole.** The parts have separate
exact checks, listed below. In Lean, the per-`t` instances `t ≤ 9` are in `RainsGeneral.lean`
(referee session); see the end.

## Statement

**Theorem.** Let `t ≥ 1`. No qubit code `((n, K, 2t + 1))` with `K ≥ 2` and `n ≤ 6t − 2` exists.
This holds for impure and nonadditive codes alike. Equivalently, every `((n, K ≥ 2, 2t + 1))`
has `n ≥ 6t − 1`, i.e. `t ≤ ⌊(n + 1)/6⌋`.

This is the case `d = 2t + 1` of E. M. Rains, *Quantum shadow enumerators*, quant-ph/9611001
v2, Theorem 15. The impure case is stated there without a written proof ("Also from [6]"); see
`qhb_crude_route.md` §10 and `docs/paper-gaps/rains99_thm15_impure.md`. Zhang–Chen
(arXiv:2606.15558), Huber–Grassl and Grishin–Zabokritskiy all use it.

## 1. Reduction to `K = 2` and the linear program

- A code with `K ≥ 2` has a subcode of dimension 2, and its distance is at least that of the code
  (`DistGE.anti`). `QCode.not_distGE_of_shadowLP_le` does this step internally: it takes a
  subcode of dimension `2^{n−r}`.
- For a `K = 2` code (`r = n − 1`), the library proves the following, for every code, impure
  and nonadditive included:
  - `A_i ≥ 0`;
  - `2^r B_j = ∑_i A_i K_j(i)`;
  - `2^r S_j = ∑_i A_i (−1)^i K_j(i)`;
  - `S_j ≥ 0` (`QCode.shadowCoeff_nonneg`, `QCode.shadow_macWilliams`, `WeightEnumerator.lean`);
  - `B_j = A_j` for `j < d`, and `B_j ≥ A_j` for all `j`.
- **`QCode.not_distGE_of_shadowLP_le`** (`LinearProgramming.lean`) excludes distance `≥ d` once
  integer weights `wB`, `wS` satisfy four conditions:
  - (L1) `wB_j ≤ 0` for `j ≥ d`;
  - (L2) `wS_j ≥ 0`;
  - (L3) `w_0 > 0`;
  - (L4) `w_i ≥ 0` for `i ≥ 1`.

  Here `w_i = ∑_j wB_j (K_j(i) − 2^r [i = j]) − ∑_j wS_j (−1)^i K_j(i)`. Rational weights are
  fine after scaling.

## 2. The certificate at `n = 6t − 2` (`d = 2t + 1`, `r = n − 1`)

From `qhb_crude_route.md` §12 (6), the dual polynomials are

    Dm(i) = (2i − 5t)      ∏_{k=t+1}^{3t−1} (i − 2k),
    Dp(i) = (2i − 15t + 8) ∏_{k=t}^{3t−2}   (i − 2k − 1),
    g_B = (Dp + Dm)/2,   h = (Dp − Dm)/2.

The weights are `wB_j = 4^{−n} ∑_i g_B(i) K_i(j)` and `wS_j = 4^{−n} ∑_i h(i) K_i(j)`.
Equivalently, `g_B = ∑ wB_j K_j` and `h = ∑ wS_j K_j`, by `∑_j K_i(j) K_j(l) = 4ⁿ δ_{il}`. In
closed form:

| Quantity | Closed form | Where proved |
|---|---|---|
| `2^r wB_j` | `v_{2m} = 2^{2t−1}(2t−m)(3t−1−m)!/(t−m)!`, `v_{2m+1} = 2^{2t−1}(6t−4−m)(3t−2−m)!/(t−1−m)!`, `0` for `j > 2t` | `rains_w_family.md` (tcount, 63973b46) |
| `2^r wS_j` | `u_{2k} = 2^{2t−1}(3t−1−k)!/(t−1−k)!`, `u_{2k+1} = 2^{2t−1}·3k(3t−2−k)!/(t−1−k)!`, `0` for `j ≥ 2t` | `qhb_crude_route.md` §12 (8) (e555e679); independently `rains_w_family.md`, "The wS family" (tcount, 52883609) |
| `w_i` | `w_{2m} = 3·2^{2t−1}(3t−1−m)!/(t−1−m)!`, `w_{2m+1} = 3·2^{2t−1}(3t−2−m)(3t−2−m)!/(t−1−m)!` (`m ≤ t−1`), `0` for `i ≥ 2t` | `rains_w_family.md` |

Both closed-form proofs use the same method:
- Krawtchouk inversion reduces each to one identity, `∑_j v_j K_j(i) = 2^{n−2}(Dp + Dm)(i)` and
  `∑_j u_j K_j(i) = 2^{n−2}(Dp − Dm)(i)`.
- Each side is written as a residue in `s`, after `z = −s/(4+3s)` (so `(1−z)/(1+3z) = 1+s`) and
  `y = s(2+s)`.
- The integrands then agree through the cubic identities `R = 4(Q_p + Q_m)` and
  `R_u = 4(Q_p − Q_m)`.

**The conditions:**
- **(L1)** holds: `wB_j = 0` for `j > 2t`, i.e. for all `j ≥ d`, because `deg g_B ≤ 2t`.
- **(L2)** holds: every `u_j ≥ 0` (§12 (8)).
- **(L3)** holds: `w_0 = 3·2^{2t−1}(3t−1)!/(t−1)! > 0`.
- **(L4)** holds: every `w_i ≥ 0`.
- `w_i = 0` for `i > 2t` is also immediate, since there `g_B − (−1)^i h` is `Dm` or `Dp`, and
  both vanish (§12 (7)).
- `w_{2t} = 0` is what fixes the constant `5t`, and (L2) fixes the constant `15t − 8`
  (§12 (7), (8)).

So **no `((6t − 2, 2, 2t + 1))` code exists, hence none with `K ≥ 2`.**

## 3. Shorter lengths `n < 6t − 2`: the padding lift

This is the referee session's argument, `RainsGeneral.lean`, `qhb/rains_lift.py` on
`claude/cubic-barrier-lean`.
- A code `C` of length `N − m` with `K ≥ 2` and distance `≥ d` gives `C ⊗ |0⟩^{⊗m}` of length
  `N`, with the same `K` and distance `≥ d`.
- Its enumerators are `A' = A (x+y)^m`, `B' = B (x+y)^m` and `S' = S (2y)^m`.
- So a certificate at length `N` yields one at `N − m`:
  - `wB'_l = 2^m ∑_k C(m, k) wB_{l+k}`;
  - `wS'_l = 4^m wS_{l+m}`;
  - weights `ω_l = ∑_k C(m, k) w_{l+k}`.
- It satisfies (L1)–(L4) whenever the original does, for every `m`:
  - `ω ≥ 0`, and `ω_0 ≥ w_0 > 0`;
  - `wS' ≥ 0`;
  - for `l ≥ d`, every `wB_{l+k}` has index `≥ d`, so it is `0` and `wB'_l = 0`.

Applied with `N = 6t − 2` and every `1 ≤ m ≤ 6t − 3`, this excludes every
`n = 6t − 2 − m ≥ 1`. (The case `n = 0` is trivial: `K ≤ 1`.) ∎

## 4. Checks

**Certificate.**
- Exact validity of the certificate (L1)–(L4) for every `t ≤ 80`: `qhb/rains_closed_form.py`.
- Exact LP infeasibility at `n = 6t − 2` for `t ≤ 9`, independently: `qhb/rains_exact_lp.py`.

**`w` family.**
- Proof checked step by step for `t ≤ 4` by its author (`qhb/rains_w_proof_check.py`).
- Independently, here (`qhb/rains_w_referee_check.py`):
  - the theorem's closed forms for `v` and `w`, exactly, for `t ≤ 25`;
  - Step 1 for `t ≤ 25`;
  - the Step 3 series, exactly;
  - the Step 4 residue form of the left side, exactly, for `t ≤ 5` and every `i`;
  - the Step 5 residue forms of `Dm` and `Dp` for `t ≤ 6` and every `i`;
  - the cubic identity `R = 4Q`, symbolically.

  All pass. I found no error in the proof.

**`wS` family** (`qhb/rains_wS_proof_check.py`):
- the closed form, exactly, for `t ≤ 20`;
- the series, exactly;
- `R_u = 4(Q_p − Q_m)`, symbolically.

**Lift.** The referee session's check is `qhb/rains_lift.py`.

## 5. Lean

- Per `t`: `RainsGeneral.lean` (referee session) checks the certificates and lifts by
  `decide +kernel` for `t ≤ 9`. The closed form gives integer certificates for any `t` in
  seconds.
- For every `t`, two routes:
  - the residue method through `PowerSeries`: composition with `z = −s/(4+3s)`, and coefficient
    extraction for the residue;
  - verifying the two inversion identities as polynomial identities in `i`.

  Neither is started.
