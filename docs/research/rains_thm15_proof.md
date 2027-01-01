# Rains' length bound (Theorem 15, odd and even distance) for every qubit code, impure and nonadditive included

Status: **a complete proof on paper of the odd-distance part (`d = 2t + 1`); refereed as correct
with no gap (`referee_rains_thm15.md`).** The parts were found and checked across three sessions:
- the certificate: `qhb_crude_route.md` §12 (6)–(7);
- the `w` and `wB` family: tcount session, `rains_w_family.md`, 63973b46;
- the `wS` family: proved independently in `qhb_crude_route.md` §12 (8) (e555e679) and in
  `rains_w_family.md` (52883609);
- the padding lift: referee session, `Quantum/Code/Rains/General.lean`.

The `w` family proof has been refereed independently (§7), and the whole note by an outside
referee (`referee_rains_thm15.md`, on `claude/eager-pasteur-1slsni`).

## Theorem

Let `t ≥ 1`. **No qubit code `((n, K, 2t+1))` with `K ≥ 2` and `n ≤ 6t − 2` exists.** This holds
for impure and nonadditive codes alike. Equivalently, every `((n, K ≥ 2, d))` code with
`d = 2t + 1` has `n ≥ 6t − 1`.

**Consequence.** Every code of length `n` with `K ≥ 2` corrects at most `⌊(n+1)/6⌋` errors.
Correcting `t` errors means `d ≥ 2t + 1`, and that already forces `n ≥ 6t − 1`.

**Scope (narrowed after an outside referee, `referee_rains_thm15.md`).** This is the
odd-distance part of Rains' Theorem 15 (`n = 6m − 1 + l`, `l < 5`, i.e. `d ≤ 2m + 1`), together
with its "at most `⌊(n+1)/6⌋` errors" corollary.
- *The even-distance part is proved separately, in §9.* For `l = 5` the claim is `d ≤ 2m + 2`,
  i.e. no `((n, K ≥ 2, 2t + 2))` for `n ≤ 6t + 3`. The odd result alone gives only
  `n ≤ 6t − 2` for distance `2t + 2`. §9 was added after the referee report and is not yet
  refereed.
- *Not proved here: the "Moreover" part.* Any `((6m − 1, K, 2m + 1))` is the even subcode of a
  `((6m − 1, 1, 2m + 1))`.

The "Moreover" part is not treated.

### Literature

The statement is the odd-distance part of Theorem 15 of E. M. Rains, *Quantum shadow enumerators* (quant-ph/9611001 v2;
IEEE Trans. Inf. Theory 45 (1999) 2361–2366).
- The paper gives no proof. Theorem 15 is introduced with "Also from [6], we get the following",
  where [6] is "E. M. Rains, Shadow bounds for self-dual codes, manuscript in preparation".
- For the pure self-dual Theorem 14, the paper says the proof in [6] "is stated in terms of
  additive codes; however, the proof makes no assumptions of integrality, so carries over
  directly".
- v1 stated the corollary for pure codes only ("it seems likely that this corollary holds for
  impure codes as well"). v2 says it was strengthened "to impure codes".
- A paper titled *Shadow bounds for self-dual codes* appeared in IEEE Trans. Inf. Theory 44
  (1998) 134–139. Nebe–Rains–Sloane, *Self-Dual Codes and Invariant Theory* (Springer 2006),
  treats shadow bounds for many families. **We could not read either.** We therefore do not know
  whether a written argument for impure codes with `K > 1` exists there.
- The natural reduction, via the Bell state on `n + 1` qubits, works only for pure codes. Its
  linear program is feasible for impure profiles (`qhb_crude_route.md` §12 (5)).
- Zhang–Chen (arXiv:2606.15558), Huber–Grassl and Grishin–Zabokritskiy cite the bound.

The proof below is new as far as we know. It is a single explicit dual certificate of the shadow
linear program, in closed form for every `t`.

## 1. The shadow linear program for general codes

Let `C ⊆ (ℂ²)^{⊗n}` be a code with projector `P`, dimension `K` and distance `≥ d`; it may be
impure and nonadditive. Use the library normalisation (`WeightEnumerator.lean`,
`LinearProgramming.lean`) with `K · 2^r = 2^n`, and the quaternary Krawtchouk polynomials

    ∑_j K_j(i) z^j = (1+3z)^{n−i} (1−z)^i,     ∑_j K_i(j) K_j(l) = 4ⁿ δ_{il}.

The weight, dual and shadow enumerators satisfy, for every code:
- `A_i ≥ 0` and `A_0 = 1`;
- `2^r B_j = ∑_i A_i K_j(i)`;
- `2^r S_j = ∑_i A_i (−1)^i K_j(i)`, with `S_j ≥ 0` (`QCode.shadowCoeff_nonneg`,
  `QCode.shadow_macWilliams`);
- `B_j = A_j` for `j < d` (Knill–Laflamme), and `B_j ≥ A_j`.

**Dual certificate** (`QCode.not_distGE_of_shadowLP_le`). Suppose `wB, wS : {0..n} → ℚ` satisfy:
- (L1) `wB_j ≤ 0` for `j ≥ d`;
- (L2) `wS_j ≥ 0`;
- (L3) `w_0 > 0`;
- (L4) `w_i ≥ 0` for `i ≥ 1`.

Here `w_i = ∑_j wB_j (K_j(i) − 2^r [i=j]) − ∑_j wS_j (−1)^i K_j(i)`. Then no code with
`K ≥ 2^{n−r}` and distance `≥ d` exists.

*Reason.* Pairing gives
`∑_i A_i w_i = 2^r ∑_j wB_j (B_j − A_j) − 2^r ∑_j wS_j S_j`.
- The left side is `≥ w_0 > 0`.
- The right side is `≤ 0`: in the first sum, `B_j − A_j = 0` for `j < d`, and `wB_j ≤ 0`,
  `B_j − A_j ≥ 0` for `j ≥ d`; the second sum is subtracted, with `wS_j ≥ 0` and `S_j ≥ 0`.

For `K > 2^{n−r}`, the library passes to a subcode of dimension exactly `2^{n−r}`, whose distance
is at least `d` (`DistGE.anti`).

We use `r = n − 1`, i.e. `K = 2`. **Every code with `K ≥ 2` has a 2-dimensional subcode, so it
suffices to exclude `K = 2`.**

## 2. The certificate at `n = 6t − 2`

Fix `t ≥ 1`, `n = 6t − 2`, `r = n − 1` and `d = 2t + 1`. Define the polynomials

    Dm(i) = (2i − 5t)      ∏_{k=t+1}^{3t−1} (i − 2k),
    Dp(i) = (2i − 15t + 8) ∏_{k=t}^{3t−2}   (i − 2k − 1),
    g(i)  = (Dp + Dm)(i)/2,     h(i) = (Dp − Dm)(i)/2,

and the weights

    wB_j = 4^{−n} ∑_i g(i) K_i(j),     wS_j = 4^{−n} ∑_i h(i) K_i(j).

So `g = ∑_j wB_j K_j` and `h = ∑_j wS_j K_j`. Then
`w_i = g(i) − (−1)^i h(i) − 2^r wB_i = E_i − 2^r wB_i`, where `E_i = Dm(i)` for even `i` and
`E_i = Dp(i)` for odd `i`.

How the certificate was found: exact rational LPs for `t ≤ 9` showed that `w_i = 0` exactly for
`i ≥ 2t`. That forces the product forms; the two constants were then read off and verified
(§7).

## 3. Lemma A (support and values of `E`)

*Statement.*
- (a) `wB_j = 0` for `j > 2t`, and `wS_j = 0` for `j ≥ 2t`.
- (b) For even `i = 2m`: `E_{2m} = 2^{2t−1} (5t − 4m) (3t−1−m)!/(t−m)!` if `m ≤ t`, and `0` if
  `t < m ≤ 3t − 1`.
- (c) For odd `i = 2m + 1`: `E_{2m+1} = 2^{2t−1} (15t − 10 − 4m) (3t−2−m)!/(t−1−m)!` if
  `m ≤ t − 1`, and `0` if `t ≤ m ≤ 3t − 2`.

*Proof.*
- (a) `K_j` has degree `j` in `i`, with leading coefficient `(−4)^j/j!`. `Dp` and `Dm` both have
  degree `2t` with leading term `2 i^{2t}`. So `deg g ≤ 2t` and `deg h ≤ 2t − 1`.
- (b), (c) Factor `2` out of each linear factor. For `m ≤ t`, all `2t − 1` factors `m − k` of
  `∏_{k=t+1}^{3t−1}` are negative. Otherwise the product contains `0`. ∎

## 4. Lemma B (`wB` and `w`; tcount session)

*Statement.* `2^r wB_j = v_j`, where
- `v_{2m} = 2^{2t−1} (2t − m) (3t−1−m)!/(t−m)!` for `m ≤ t`;
- `v_{2m+1} = 2^{2t−1} (6t−4−m) (3t−2−m)!/(t−1−m)!` for `m ≤ t − 1`;
- `v_j = 0` for `j > 2t`.

*Consequence.* By Lemma A, `w = E − v` is:
- `w_{2m} = 3·2^{2t−1} (3t−1−m)!/(t−1−m)!` for `m ≤ t − 1`;
- `w_{2m+1} = 3·2^{2t−1} (3t−2−m)·(3t−2−m)!/(t−1−m)!` for `m ≤ t − 1`;
- `w_i = 0` for `i ≥ 2t`.

The arithmetic: `(5t−4m) − (2t−m) = 3(t−m)` and `(15t−10−4m) − (6t−4−m) = 3(3t−2−m)`.

*Proof.* By inversion, the statement is equivalent to

    (I)   ∑_j v_j K_j(i) = 2^r g(i) = 2^{n−2} (Dp + Dm)(i)   (0 ≤ i ≤ n).

1. *Left side as a coefficient.* Write `v_j = 2^{2t−1} (2t−1)! b_{2t−j}`, with
   `b_{2l} = (t+l) C(2t−1+l, l)` and `b_{2l+1} = (5t−3+l) C(2t−1+l, l)`.
   - Use `∑_l C(2t−1+l, l) x^l = (1−x)^{−2t}` and `∑_l l C(2t−1+l, l) x^l = 2t x (1−x)^{−2t−1}`.
     These give `∑_r b_r z^r = P(z) (1−z²)^{−2t−1}`, with
     `P(z) = t(1+z²) + (5t−3) z − (3t−3) z³`.
   - Only `r ≤ 2t` contributes, so
     `LHS/2^{2t−1} = (2t−1)! [z^{2t}] P(z) (1+3z)^{n−i} (1−z)^{i−2t−1} (1+z)^{−2t−1}`.
2. *Substitution.* Write the coefficient as `Res_z (·) z^{−2t−1} dz`, and put `z = −s/(4+3s)`.
   This is invertible near `0`, with `dz = −4(4+3s)^{−2} ds`.
   - `1 + 3z = 4/(4+3s)`, `1 − z = 4(1+s)/(4+3s)` and `1 + z = 2(2+s)/(4+3s)`.
   - The exponent of `4+3s` totals `3`. So `R(s) := P(z)(4+3s)³` is a cubic polynomial.
   - The power of `2` is `2^{6t−5}`, and the sign is `+`.
   - So `LHS/2^{2t−1} = (2t−1)! 2^{6t−5} Res_s R(s) F(s) u^{−2t−1}`, where
     `F = (1+s)^{i−2t−1}` and `u = s(2+s)`.
3. *Right side as a residue.*
   - Write `∏_{k=t+1}^{3t−1} (i−2k) = 2^{2t−1}(2t−1)! C(i/2−t−1, 2t−1)`.
   - Put `y = s(2+s)`, so `1 + y = (1+s)²` and `dy = 2(1+s) ds`. Then
     `[y^m](1+y)^α = 2 Res_s (1+s)^{2α+1} (s(2+s))^{−m−1}`.
   - Hence, with `η = u^{−2t}`:
     - `Dm(i) = 2^{2t}(2t−1)! Res_s (2i − 5t) F η`;
     - `Dp(i) = 2^{2t}(2t−1)! Res_s (2i − 15t + 8)(1+s) F η`.
4. *Removing `i`.* Use `iF = (1+s)F' + (2t+1)F` and `i(1+s)F = (1+s)((1+s)F)' + 2t(1+s)F`.
   Integrate by parts (`Res F'G = −Res F G'`), with `((1+s)η)' = u^{−2t−1}(u − 4t(1+s)²)`. This
   gives

       Dm = 2^{2t}(2t−1)! Res F u^{−2t−1} Q_m,    Q_m = −2(u − 4t(1+s)²) + (2 − t) u,
       Dp = 2^{2t}(2t−1)! Res F u^{−2t−1} Q_p,    Q_p = (1+s)(−2(u − 4t(1+s)²) + (8 − 11t) u).

5. *Conclusion.* (I) becomes `Res F u^{−2t−1} (R − 4(Q_p + Q_m)) = 0`. Expanding,
   `R = 4(Q_p + Q_m) = 64t + (64t+48) s + (72−8t) s² + (24−12t) s³` identically. ∎

## 5. Lemma C (`wS`)

*Statement.* `u_j := 2^r wS_j` is given by:
- `u_{2k} = 2^{2t−1} (3t−1−k)!/(t−1−k)!` and `u_{2k+1} = 2^{2t−1}·3k·(3t−2−k)!/(t−1−k)!`, for
  `0 ≤ k ≤ t − 1`;
- `u_j = 0` for `j ≥ 2t`.

In particular **`wS ≥ 0`**, and `wS_1 = 0`. Equivalently,
`wS_{2k} = (wB_0/2) C(t−1, k)/C(3t−1, k)` and
`wS_{2k+1} = (wB_0/2)·3k (t−1)_k↓/((3t−1)(3t−2)_k↓)`.

*Proof.* As for Lemma B, with `h` in place of `g`. The identity is

    (II)   ∑_j u_j K_j(i) = 2^{n−2} (Dp − Dm)(i).

- Write `u_j = 2^{2t−1}(2t−1)! c_{2t−j}`, with `c_{2l} = l C(2t−1+l, l)` and
  `c_{2l+1} = 3(t−1−l) C(2t−1+l, l)`.
- Then `∑_r c_r z^r = P_u(z)(1−z²)^{−2t−1}`, where `P_u = 2t z² + 3(t−1) z − 3(3t−1) z³`.
  This uses the two series of Lemma B, and
  `∑ (t−1−l) C(2t−1+l, l) x^l = ((t−1) − (3t−1)x)(1−x)^{−2t−1}`.
- Steps 2–4 of Lemma B apply unchanged. (II) becomes
  `Res F u^{−2t−1} (R_u − 4(Q_p − Q_m)) = 0`, with `R_u = P_u(z)(4+3s)³`.
- Expanding, `R_u = 4(Q_p − Q_m) = (48 − 48t) s + (72 − 64t) s² + (24 − 12t) s³`
  identically. ∎

## 6. Proof of the theorem

**Length `n = 6t − 2`.** Check the four certificate conditions:
- (L1): `wB_j = 0` for all `j ≥ d = 2t + 1` (Lemma A).
- (L2): `wS ≥ 0` (Lemma C).
- (L3): `w_0 = 3·2^{2t−1}(3t−1)!/(t−1)! > 0`.
- (L4): every `w_i ≥ 0` (Lemma B).

So no `((6t − 2, 2, 2t + 1))` code exists, hence none with `K ≥ 2`.

**Shorter lengths: the padding lift** (referee session, `Quantum/Code/Rains/General.lean`).
- Let `C` have length `N − m` and `K ≥ 2`. Then `C ⊗ |0⟩^{⊗m}` has length `N`, the same `K`,
  and distance at least that of `C`.
- Its enumerators are `A(x+y)^m`, `B(x+y)^m` and `S(2y)^m`.
- So a certificate `(wB, wS, w)` at length `N` gives one at length `N − m`:
  - `wB'_l = 2^m ∑_k C(m, k) wB_{l+k}`;
  - `wS'_l = 4^m wS_{l+m}`;
  - `w'_l = ∑_k C(m, k) w_{l+k}`.
- The conditions carry over:
  - (L1): for `l ≥ d`, all `wB_{l+k} = 0` by Lemma A;
  - (L2): `wS' ≥ 0`;
  - (L4): `w' ≥ 0`;
  - (L3): `w'_0 ≥ w_0 > 0`.

With `N = 6t − 2` and `1 ≤ m ≤ 6t − 3`, this covers every length `1 ≤ n ≤ 6t − 3`. Length `0`
has `K ≤ 1`. ∎

## 7. Checks

| Claim | Check | Range |
|---|---|---|
| (L1)–(L4) for the certificate | `qhb/rains_closed_form.py` (exact) | `t ≤ 80` |
| LP infeasibility at `n = 6t − 2`, independently | `qhb/rains_exact_lp.py` (exact simplex) | `t ≤ 9` |
| Lemma A | `qhb/rains_w_referee_check.py` | exact, `t ≤ 25` |
| Lemma B: closed forms | `qhb/rains_w_referee_check.py`; `rains_w_proof_check.py` (author) | exact, `t ≤ 25`; `t ≤ 4` |
| Lemma B step 1: series | `qhb/rains_w_referee_check.py` | symbolic in `t` |
| Lemma B step 2: exponents of `4+3s`, of `2`, and sign | `qhb/rains_w_referee_check.py` | symbolic in `t`; residue form exact for `t ≤ 5`, all `i` |
| Lemma B step 3: residue forms of `Dm`, `Dp` | `qhb/rains_w_referee_check.py` | exact, `t ≤ 6`, all `i` |
| Lemma B step 4: IBP identities | `qhb/rains_w_referee_check.py` | symbolic in `t` |
| Lemma B step 5: cubic identity | `qhb/rains_w_referee_check.py` | symbolic |
| Lemma C: closed form | `qhb/rains_wS_proof_check.py` | exact, `t ≤ 20` |
| Lemma C: series | `qhb/rains_wS_proof_check.py` | exact |
| Lemma C: cubic identity | `qhb/rains_wS_proof_check.py` | symbolic |
| Padding lift | `qhb/rains_lift.py` (referee session) | `t = 7, 8, 9`, `m ≤ 5` |
| Padding lift | `Quantum/Code/Rains/General.lean` | Lean, `t ≤ 9` |

The independent referee of Lemma B, as an outsider, re-derived each step and checked every
identity, symbolically where the step involves no product of variable length. It found no error.
The products of variable length (Lemma A, step 3) are checked exactly for `t ≤ 25` and are
elementary by hand.

## 8. Lean

- Per `t`: `Quantum/Code/Rains/General.lean` covers `t ≤ 9` (certificates and lifts by `decide +kernel`). The
  closed forms give integer certificates for any `t` instantly.
- For every `t`, Lemmas B and C can be done with `PowerSeries`: composition with
  `z = −s/(4+3s)`, and residues as coefficient extraction. The cubic identities are then
  `ring`. Not started.

## 9. The even-distance part: no `((n, K ≥ 2, 2t + 2))` for `n ≤ 6t + 3`

This is the `l = 5` case of Rains' Theorem 15: `d ≤ 2m + 2` at `n = 6m + 4`, i.e. distance
`2t + 2` needs `n ≥ 6t + 4`. Exact LPs show infeasibility at `n = 6t + 3` and feasibility at
`6t + 4` for `t ≤ 4` (`qhb/rains_exact_lp.py`). As in the odd case, the exact duals of the relaxed
program (for `t ≤ 6`) have:
- `w_i = 0` exactly for `i ≥ d`;
- `wB_{2k} = wB_{2k+1}`;
- `wS` supported on even indices.

This forces a product form, here with no free constants.

**Theorem (even distance).** Let `t ≥ 0`. No qubit code `((n, K, 2t + 2))` with `K ≥ 2` and
`n ≤ 6t + 3` exists, impure and nonadditive codes included. (`t = 0` is "no `((3, 2, 2))`".)

**The certificate** (`n = 6t + 3`, `d = 2t + 2`, `r = n − 1`). Put

    Dm(i) = ∏_{k=t+1}^{3t+1} (i − 2k),     Dp(i) = ∏_{k=t+1}^{3t+1} (i − 2k − 1) = Dm(i − 1),
    g = −(Dp + Dm)/2,    h = (Dm − Dp)/2,

and take `wB = 4^{−n} K g` and `wS = 4^{−n} K h`, i.e. `g = ∑ wB_j K_j` and `h = ∑ wS_j K_j`.

**Lemma D.** Write `X_m = 2^{2t} (3t+1−m)!/(t−m)!` for `0 ≤ m ≤ t`. Then:
- `2^r wB_{2m} = 2^r wB_{2m+1} = X_m`;
- `2^r wS_{2m} = 2 X_m` and `wS_{2m+1} = 0`;
- all entries with index `> 2t + 1` vanish;
- `w_{2m} = w_{2m+1} = X_m > 0`, and `w_i = 0` for `i ≥ 2t + 2`.

*Proof.*
1. **Vanishing of `w`, and its values.** For `i ≥ d`, `g − (−1)^i h` equals `−Dm(i)` (even `i`) or
   `−Dp(i)` (odd `i`). Both vanish on `[2t+2, 6t+3]` with the matching parity. For `i = 2m ≤ 2t`,
   `−Dm(2m) = 2^{2t+1}(3t+1−m)!/(t−m)! = 2X_m`. Likewise `−Dp(2m+1) = −Dm(2m) = 2X_m`. So
   `w_i = 2X_m − 2^r wB_i = X_m` once the values of `wB` are established.
2. **`wB` and `wS`.** By inversion it suffices to show
   `∑_j 2^r wB_j K_j(i) = 2^r g(i)` and `∑_j 2^r wS_j K_j(i) = 2^r h(i)`.
   - Write `X_m = 2^{2t}(2t+1)!·C(2t+1+l, l)` with `l = t − m`. Indexing from the top,
     `r' = 2t + 1 − j`, the generating functions are:
     - for `wB`: `(1+z) ∑_l C(2t+1+l, l) z^{2l} = (1−z)^{−2t−2}(1+z)^{−2t−1}`;
     - for `wS`: `2z ∑_l C(2t+1+l, l) z^{2l} = 2z (1−z²)^{−2t−2}`.
   - Hence the left sides, divided by `2^{2t}(2t+1)!`, are
     - `[z^{2t+1}] (1+3z)^{n−i} (1−z)^{i−2t−2} (1+z)^{−2t−1}`, and
     - `2[z^{2t+1}] z (1+3z)^{n−i} (1−z)^{i−2t−2} (1+z)^{−2t−2}`.
   - Substitute `z = −s/(4+3s)`, as in Lemma B. Because `n = 6t + 3`, every power of `4 + 3s`
     cancels exactly. With `u = s(2+s)`, the left sides become:
     - `−2^{6t+3} Res_s (1+s)^{i−2t−2} s^{−2t−2} (2+s)^{−2t−1}`, and
     - `+2^{6t+3} Res_s (1+s)^{i−2t−2} s^{−2t−1} (2+s)^{−2t−2}`.
3. **Right sides.** `Dm(i) = 2^{2t+1}(2t+1)! C(i/2 − t − 1, 2t + 1)`. With `1 + y = (1+s)²`,
   `C(α, m) = 2 Res (1+s)^{2α+1} u^{−m−1}`, which gives:
   - `Dm = 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−1} u^{−2t−2}`;
   - `Dp = 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−2} u^{−2t−2}`.

   So:
   - `Dp + Dm = 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−2} (2+s) u^{−2t−2}`
     `= 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−2} s^{−2t−2}(2+s)^{−2t−1}`;
   - `Dm − Dp = 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−2} s u^{−2t−2}`
     `= 2^{2t+2}(2t+1)! Res (1+s)^{i−2t−2} s^{−2t−1}(2+s)^{−2t−2}`.

   These are the same integrands as on the left. The constants agree:
   `2^r·(1/2)·2^{2t+2}(2t+1)! = 2^{2t}(2t+1)!·2^{6t+3}`, since `2^r = 2^{6t+2}`.
   No cubic identity is needed. ∎

**Proof of the theorem.**
- The certificate satisfies (L1)–(L4) at `n = 6t + 3`:
  - (L1): `wB_j = 0` for `j ≥ 2t + 2 = d`;
  - (L2): `wS ≥ 0`;
  - (L3): `w_0 = X_0 > 0`;
  - (L4): `w ≥ 0`.
- So no `((6t + 3, 2, 2t + 2))` code exists.
- The padding lift of §6 excludes every shorter length.
- `K > 2` reduces to `K = 2` by a subcode. ∎

**Checks** (`qhb/rains_even_closed_form.py`): (L1)–(L4) and the support pattern hold exactly for
`t ≤ 40`, including `t = 0`. All closed forms of Lemma D hold exactly for `t = 0..30`.

**Status of Rains' Theorem 15.** The odd part (§§1–6) and the even part (§9) together give the
full length bound: `d ≤ 2m + 1` for `n = 6m − 1 + l`, `l < 5`, and `d ≤ 2m + 2` for `l = 5`.
Both hold for every qubit code with `K ≥ 2`. The "Moreover" statement (codes at `n = 6m − 1`,
`d = 2m + 1`, are even subcodes of self-dual codes, so `K = 2`) is not treated.

## 10. The "Moreover" part

**Statement**, verbatim from the arXiv PDF of quant-ph/9611001 (v2; the identifier
quant-ph/9703002 in an earlier request appears to be a slip): *"Moreover, any
((6m − 1, K, 2m + 1)) is the even subcode of a ((6m − 1, 1, 2m + 1)) (in particular, K = 2)."*

It has two parts:
- (a) the dimension statement: `K ≤ 2` at `n = 6t − 1`, `d = 2t + 1`, i.e. no
  `((6t − 1, 3, 2t + 1))` code. A 3-dimensional subcode exists whenever `K ≥ 3`.
- (b) the structural statement: the code is the even subcode of a self-dual code.

Only (a) is treated here.

**The `K`-general certificate lemma** (needed in Lean; the library version requires
`K ≥ 2^{n−r}`). Let `C` be a code of dimension `K ≥ 1` and distance `≥ d` on `n` qubits. In the
normalisation of §1, with `K` in place of `2^{n−r}`:
- `2ⁿ B_j = K ∑_i A_i K_j(i)`, `2ⁿ S_j = K ∑_i A_i (−1)^i K_j(i)`;
- `S_j ≥ 0`;
- `B_j = A_j` for `j < d`, and `B_j ≥ A_j`.

Let `wB, wS` satisfy:
- (L1) `wB_j ≤ 0` for `j ≥ d`;
- (L2) `wS ≥ 0`;
- (L3)–(L4) `w_0 > 0` and `w_i ≥ 0`, where
  `w_i = ∑_j wB_j (K K_j(i) − 2ⁿ [i = j]) − K ∑_j wS_j (−1)^i K_j(i)`.

Then no such code exists. The proof is the same pairing:
`∑_i A_i w_i = 2ⁿ ∑_j wB_j (B_j − A_j) − 2ⁿ ∑_j wS_j S_j`.
Since a `K`-dimensional code has subcodes of every dimension `≤ K`, the lemma for `K = 3`
excludes all `K ≥ 3`. The script uses `wS` scaled by `K`, which does not change signs.

**A certificate family for (a)** (`qhb/rains_K3_scan.py`). With `n = 6t − 1`, `d = 2t + 1`,
`K = 3`, take the odd-case ansatz

    g − h = (2i − a) ∏_{k=t+1}^{3t−1} (i − 2k),     g + h = (2i − b) ∏_{k=t+1}^{3t−1} (i − 2k − 1),

with `K wB = 4^{−n} K·g` (Krawtchouk transform), `wS = 4^{−n} K·h`, and
`w_i = g(i) − (−1)^i h(i) − 2ⁿ wB_i`.
- **`a` is forced.** `w_{2t} = 0` gives `a − 4t = 2^{n+2−6t}·2t/K`, i.e. `a = 4t(1 + 1/K)`. This
  is `a = 5t` for `K = 2`, `n = 6t − 2` (the odd case), and `a = 16t/3` here. Proof: the leading
  coefficient of `K_j` is `(−4)^j/j!`, as in §7 of `qhb_crude_route.md`.
- **`b` ranges over an interval.** For each `t` there is an interval `[b_lo, b_hi)` of valid
  `b`. At `b_lo = (76t + 30)/15`, `wS_{2t−2} = 0`; at `b_hi`, `w_0 = 0`.
- **With `b = (76t + 30)/15`, (L1)–(L4) hold exactly for every `t ≤ 25`.** So no
  `((6t−1, K ≥ 3, 2t+1))` code exists for `t ≤ 25`, impure included. This is checked exactly,
  not proved for every `t`.
- The exact LP (§10 data, `qhb/qudit_shadow_lp.py` at `q = 2`) independently gives `K = 3`
  infeasible for `t ≤ 4`.

**Not done.**
- *Every `t`.* Unlike `K = 2`, the weights of this family are not two-step hypergeometric with
  simple ratios. For example, at `t = 6` the even `w`-ratios are `33/85, 41/132, 49/205, …`,
  with numerators in arithmetic progression. A different canonical `b`, or a higher-degree
  factor, might give clean closed forms. The residue proof would then follow as in §4–5. Not
  attempted further.
- *The structural part (b).*
- *Necessity of the extra rows.* The certificate needs `A_{2t+1} ≥ 0`: `w_{2t+1} > 0`, and the
  choice making `w_{2t+1} = 0` (`b = 4t + 2`) is outside the valid interval.

### 10.1 Toward every `t`: what was tried

1. **Other choices of `b`**, i.e. another weight vanishing inside the valid interval. Among all
   roots of `wS_j` and `w_i` that lie inside `[b_lo, b_hi)` for `t = 3, …, 6`, only
   `wS_{2t−2} = 0` (`b_lo`) is linear in `t`. The choice `w_{2t+1} = 0` (`b = 4t + 2`) lies
   outside. No cleaner choice exists in this family.
2. **Other zero structures** (`/tmp` scans, summarised):
   - `g − h = ∏_{k=t}^{3t−1}(i − 2k)` (putting `w_{2t} = 0` into the product) with
     `g + h = −(i − b)·∏_odd`;
   - the mirror variant with `g + h` vanishing at `2t + 1`.

   Neither has any valid `b` for `t ≤ 4`.
3. **Averaging over 2-dimensional subcodes: a clean reduction** (`qhb/rains_moreover_avg.py`).
   - *The averaging identity.* For a 3-dimensional code `C` with projector `P`, a Haar-random
     2-dimensional subcode `P'` has `E[P' ⊗ P'] = (5/12) P ⊗ P + (1/12)(P ⊗ P)·SWAP`. This is the
     Weingarten formula for a rank-2 projector inside dimension 3:
     - `k² = 9a + 3b` and `k = 3a + 9b` with `k = 2`, so `a = 5/12` and `b = 1/12`.

     Hence, per weight, the unnormalised enumerators satisfy
     `E[A'_u] = (5A_u + B_u)/12` and `E[B'_u] = (5B_u + A_u)/12`. Inverting,
     `A_u(C) = (5 E[A'_u] − E[B'_u])/2`.
   - *Consequence.* In the normalisation of §1 (`A'_u = 4A'`, `B'_u = 2B'`), `A_u(C)_j ≥ 0`
     forces some 2-dimensional subcode, itself an `((6t−1, 2, ≥ 2t+1))` code, to satisfy
     `10 A'_j ≥ B'_j`.
   - *So (a) follows from:*

         (★★)  the K = 2 shadow LP at n = 6t−1, d = 2t+1, plus the row 10 A_d ≥ B_d, is infeasible.

   - Exact check: (★★) holds for `t = 1, …, 4`, with dual multipliers of the extra row `1/32`,
     `1/400`, `1/2048`, `3/44000`.
   - Numerically (floating LP), the `K = 2` feasible set at `n = 6t − 1` is a **single point** for
     `t ≤ 3`: the extremal enumerator, supported on even weights for `A`, while `B_{2t+1} > 0`
     (`30, 198, 1224`). This is the numerical content of "even subcode of a self-dual code". In
     particular `10 A_d − B_d = −B_d < 0` there.
   - *Dual form.* (★★) is a `K = 2` certificate at `n = 6t − 1` that uses `wB_d < 0` (allowed by
     (L1)) and the relaxed condition `w_d ≥ 9·2^{n−1}·wB_d` in place of `w_d ≥ 0`.
   - A product ansatz `g − h = (i − 2t)(i + p)∏_even`, `g + h = (i² + qi + r)∏_odd`, which is linear
     in `(p, q, r)` (`qhb/rains_moreover_ansatz.py`), has no feasible point for `t ≤ 4`.
4. **Not tried:**
   - convex combinations with the lifted `K = 2` certificate at `6t − 2`;
   - a proof that the `K = 2` feasible set at `6t − 1` is a single point for every `t` (with
     `A_odd = 0`). That would give (★★) directly, and also part (b) at the level of enumerators.

**Status of (a).**
- Certified for `t ≤ 25`, by the direct `K = 3` family.
- Reduced, by the averaging identity, to the `K = 2` statement (★★), which is checked exactly for
  `t ≤ 4`.
- Not proved for every `t`.

### 10.2 Uniqueness of the `K = 2` point at `n = 6t − 1` (time-boxed; not proved for every `t`)

**Exact results for `t ≤ 4`** (`qhb/rains_unique_dual.py`).
- *A zero-objective dual.* There is a dual vector with:
  - `wB_j` free for `j < d` and `wB_j ≤ 0` for `j ≥ d`;
  - `wS ≥ 0`;
  - `w_0 = 0`;
  - `w_i ≥ 0` for all `i`, and `w_i ≥ 1` on `Z = {i ≥ 1 : i odd or i ≤ 2t}`.

  For any feasible `A`, `∑_{i ≥ 1} A_i w_i = 2^r(∑ wB (B − A) − ∑ wS S) ≤ 0`, so `A_i = 0` on
  `Z`. Hence every feasible `A` is pure (`A_1 = … = A_{2t} = 0`) and **even** (`A_odd = 0`).
- *Uniqueness.* The `2t + 1` equations `B_j = A_j` (`j ≤ 2t`), in the `2t − 1` remaining unknowns
  `A_i` (even `i ≥ 2t + 2`), have a unique solution: the extremal enumerator
  - `t = 1`: `A* = 1 + 15 y⁴` (`n = 5`);
  - `t = 2`: `1 + 198 y⁶ + 495 y⁸ + 330 y¹⁰` (`n = 11`);
  - `t = 3`: `1 + 1530 y⁸ + 8160 y¹⁰ + 25704 y¹² + 24480 y¹⁴ + 5661 y¹⁶` (`n = 17`);
  - `t = 4`: `1 + 10626 y¹⁰ + 78246 y¹² + 478170 y¹⁴ + 1245519 y¹⁶ + 1562022 y¹⁸ + 733194 y²⁰ + 86526 y²²`
    (`n = 23`).

  So the feasible set is a single point, exactly, for `t ≤ 4`.
- *Shadow.* Since `A*` is even, `(−1)^i = 1` on its support, so `S* = B*`: the shadow equals the
  dual enumerator. This is the enumerator form of "even subcode of a self-dual code" (part (b)).
- *(★★) and part (a).* `A*_d = 0` (`d` is odd), and `B*_d = 30, 198, 1224` for `t = 1, 2, 3`. So
  `10 A_d − B_d < 0` on the feasible set, which is (★★); with §10.1 this gives (a) for these `t`.

**Toward every `t`.**
- *Which constraints a dual may use.* By complementary slackness, only rows tight at `A*`:
  - `B_j = A_j` for `j < d`;
  - `S_j ≥ 0` where `S*_j = B*_j = 0`, i.e. `j ≤ 2t`;
  - `B_j ≥ A_j` at even `j ≥ d`, where `B*_j = A*_j`.
- *A restricted dual exists.* A zero-objective dual with `wB`, `wS` both supported on `j ≤ 2t`
  (no rows above `d`) exists for `t = 2, 3, 4` (floating LP). For it:
  - `w_i = 0` at even `i ≥ 2t + 2` forces `g − h = (αi + β) ∏_{k=t+1}^{3t−1}(i − 2k)`;
  - `g + h` is a degree-`2t` polynomial that must be positive at the odd integers of
    `[2t+3, 6t−1]`.

  I did not find a closed form for `g + h` that makes all `wS ≥ 0`, nor one for `A*`.
- *A restricted dual for (★★) does not suffice.* A dual for (★★) restricted to the same supports
  is infeasible: (★★) needs wider supports.

**What would finish it.** Either of:
- a closed-form zero-objective dual (product form) with `w > 0` on `Z`, together with a closed
  form for `A*` and `B*_d > 0`;
- a structural argument: Rains' Theorem 14 at `n + 1 = 6t`, via the Bell-state enumerator
  `A' = xA + y(B − A)`. Once `A` is known to be pure (`A_1 = … = A_{2t} = 0`), the Bell route of
  §12 (5) in `qhb_crude_route.md` applies, and purity is exactly what the dual above gives
  (for `t ≤ 4`).

**Status.** Uniqueness and evenness are proved exactly for `t ≤ 4`, not for every `t`.

### 10.3 The "purity + evenness" dual for every `t`: what was tried (time-boxed; not found)

**Target.** At `n = 6t − 1`, `K = 2`: `wB`, `wS` satisfying (L1), (L2), with `w_0 = 0`, `w ≥ 0`, and
`w ≥ 1` on `Z = {odd i} ∪ {1, …, 2t}`. Then every feasible point is pure and even. With
Rains' Theorem 14 at length `6t`, via the Bell route of `qhb_crude_route.md` §12 (5), which is
valid for pure codes, it would give (a); uniqueness would give the enumerator part of (b).

**Findings** (floating LP, then exact on the active set):
- *Supports.* Zero-objective duals exist with `wB` supported on `j ≤ 2t` (no rows `B ≥ A` above
  `d`) and `wS` supported on the **even** indices `4, 6, …, 2t`, for `t = 2, …, 5`
  (`qhb/rains_purity_dual_support.py`).
  - `wS` on `{2t}` alone works only for `t = 2`.
  - `{2t − 2, 2t}` works only for `t ≤ 3`.
  - So the support must grow with `t`, like the shadow supports of §§2, 9.
- *Forced shape.* Since `w_i = 0` is forced at even `i ≥ 2t + 2` (complementary slackness with
  `A* > 0` there), `g − h = (αi + β) ∏_{k=t+1}^{3t−1}(i − 2k)`.
  - At odd `i ≥ 2t + 3` we need `(g + h)(i) > 0`. A product over a shifted range vanishes or
    alternates in sign there, so the naive analogue of the odd and even certificates (a product
    times a linear factor) cannot work for `g + h`.
  - One would have to split into two certificates, one for purity and one for evenness of the
    large odd weights, and add them. Not completed.
- *Max-min vertex.* The vertex maximising the minimal slack on `Z`, with
  `wS ⊂ {2, 4, …, 2t}`, solved exactly on its active set (`qhb/rains_purity_dual_vertex.py`),
  normalised to `wB_0 = 1`:
  - `t = 2`: `wB = (1, 1, 1/5, 1/5, 1/20)`, `wS_4 = 1/20`;
  - `t = 3`: `wB = (1, 7/4, 7/32, 7/16, 1/14, 1/16, 3/224)`, `wS_{4,6} = (3/56, 1/56)`;
  - `t = 4`: `wB = (1, 5/2, 5/22, 15/22, 9/110, 3/22, 7/330, 1/66, 1/330)`,
    `wS_{4,6,8} = (3/55, 4/165, 1/220)`.

  Neither a closed form nor a hypergeometric pattern is evident. The polytope of such duals has
  dimension about `t − 1`, so a canonical choice is needed.
- *Combination of known certificates (not completed).* The hint was the odd certificate at
  `6t − 2` "lifted by one qubit", plus a multiple of the even certificate at `6t + 3`.
  - The padding lift only goes from a longer to a shorter length. The even certificate lifted
    from `6t + 3` to `6t − 1` (`m = 4`) is a distance-`(2t+2)` certificate. It has
    `wB'_{2t+1} > 0`, which violates (L1) at `d = 2t + 1`, so it must be cancelled by another
    term.
  - There is no "upward" map from `6t − 2` to `6t − 1`. I did not find a combination that works.

**Status of "Moreover".**
- (a), `K ≤ 2` at `n = 6t − 1`, is certified for `t ≤ 25` (§10, direct `K = 3` family).
- Uniqueness, purity and evenness of the `K = 2` point, and with them (★★) and the enumerator
  part of (b), are proved exactly for `t ≤ 4` (§10.2).
- None of these is proved for every `t`. The open piece is a closed-form zero-objective dual,
  for example built from a canonical choice in the `(t − 1)`-dimensional family above.
