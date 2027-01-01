# Referee report: the even-distance part of Rains' Theorem 15 (`rains_thm15_proof.md` §9)

Date: 2026-12-25. Reviewed: `docs/research/rains/rains_thm15_proof.md` §9, together with §1 and §6, and
`qhb/rains_even_closed_form.py`, all on `claude/eager-pasteur-1slsni`. My independent checks are
in `qhb/referee_even/indep_check.py` and `qhb/referee_even/residue_steps.py`.

**Verdict: correct.** No `((n, K ≥ 2, 2t + 2))` qubit code exists with `n ≤ 6t + 3`, for every
`t ≥ 0`, impure and nonadditive codes included. Together with the odd part, this gives Rains'
Theorem 15 length bound for all `n`; the "Moreover" part is not treated.

## 1. The linear program is the library's, at distance `2t + 2`

§1 states the dual-certificate conditions (L1)–(L4) of `QCode.not_distGE_of_shadowLP_le`:
- (L1) `wB_j ≤ 0` for `j ≥ d`;
- (L2) `wS ≥ 0`;
- (L3) `w_0 > 0`;
- (L4) `w_i ≥ 0`;
- with `w_i = Σ_j wB_j (K_j(i) − 2^r[i=j]) − Σ_j wS_j (−1)^i K_j(i)`, which is
  `StabCode.shadowLPWeight` verbatim, and `K_j(i)` the library's `krawtchouk 3 n j i`.

The primal constraints used are exactly the general-code ones:
- `B_j = A_j` for `j < d`, via `DistGE.weightCoeff_eq`;
- `B_j ≥ A_j`;
- `S_j ≥ 0`;
- MacWilliams with `2^r B_j = Σ_i A_i K_j(i)` and `2^r S_j = Σ_i A_i (−1)^i K_j(i)`.

The scaling is `r = n − 1`, that is `K = 2`, and `K > 2` reduces to it via a subcode
(`DistGE.anti`). Only `d` changes, to `2t + 2`. My check computes `w` with exactly this formula,
independently of the note's `g, h` route.

## 2. Lemma D (closed forms)

I put the claimed closed forms in directly, without the inversion `wB = 4^{−n} K g`:
- `2^r wB_{2m} = 2^r wB_{2m+1} = X_m = 2^{2t}(3t+1−m)!/(t−m)!`;
- `2^r wS_{2m} = 2X_m`, and `wS` is `0` at odd indices;
- everything is `0` beyond index `2t + 1`.

I then computed `w` with the library formula. **For every `t = 0, …, 40`:**
- `w_{2m} = w_{2m+1} = X_m`;
- `w_i = 0` for `i ≥ 2t + 2`;
- (L1)–(L4) hold.

This is an exact rational check. It also confirms that the certificate is the one in the note:
the author's script gets `wB` by inversion from `g = −(Dp + Dm)/2`, and gives the same values
for `t ≤ 30`.

Rerun of `rains_even_closed_form.py 12`: (L1)–(L4), the support pattern and the closed forms are
`True` for `t = 1..12`, and the closed forms for `t = 0..30`. That script's main loop starts at
`t = 1`. `t = 0` is covered by its `check_values()` and by my check.

## 3. The residue proof, by hand and step by step

* **Step 1.**
  - For even `i`, `g − (−1)^i h = −Dm(i)`; for odd `i` it is `−Dp(i)`.
  - Both vanish on `[2t+2, 6t+3]` with the matching parity: `Dm` has roots at the even numbers
    `2t+2, …, 6t+2`, and `Dp` at the odd numbers `2t+3, …, 6t+3`.
  - For `m ≤ t`, `Dm(2m) = 2^{2t+1} ∏_{k=t+1}^{3t+1}(m − k)` has `2t + 1` negative factors, so
    `−Dm(2m) = 2X_m`.
  - Correct.
* **Step 2, generating functions.**
  - Index from the top: `r' = 2t + 1 − j`.
  - For `wB`, the coefficients are `c_{2l} = c_{2l+1} = X_{t−l} = 2^{2t}(2t+1)! C(2t+1+l, l)`,
    with generating function `(1+z)(1−z²)^{−2t−2} = (1−z)^{−2t−2}(1+z)^{−2t−1}`.
  - For `wS`, they are `c_{2l+1} = 2X_{t−l}` and `c_{2l} = 0`, with generating function
    `2z(1−z²)^{−2t−2}`.
  - The convolution with `Σ_j K_j(i) z^j = (1+3z)^{n−i}(1−z)^i` gives the stated `[z^{2t+1}]`
    forms.
  - Correct.
* **Step 2, the substitution `z = −s/(4+3s)`.**
  - It gives `1+3z = 4/(4+3s)`, `1−z = 4(1+s)/(4+3s)`, `1+z = 2(2+s)/(4+3s)` and
    `dz = −4(4+3s)^{−2} ds`.
  - The exponent of `4+3s` is `−(n−i) − (i−2t−2) + (2t+1) + (2t+2) − 2 = 6t + 3 − n = 0`. So it
    cancels **exactly because `n = 6t + 3`**.
  - The constant is `4^{n−i}·4^{i−2t−2}·2^{−2t−1}·(−4) = −2^{6t+3}`, with the stated sign.
  - Correct.
* **Step 3.** The residue forms of `Dm` and `Dp`, and the regrouping with `u = s(2+s)`, are
  correct. The constants match:
  `2^r·½·2^{2t+2}(2t+1)! = 2^{2t}(2t+1)!·2^{6t+3}`, both `2^{8t+3}(2t+1)!`.

**Exact checks of every displayed equality** (`residue_steps.py`, sympy, `t = 0..3`, all
`0 ≤ i ≤ n`):
- the `[z^{2t+1}]` forms equal the residue forms, for both `wB` and `wS`;
- the residue forms of `Dm` and `Dp` equal the products;
- `2^{2t}(2t+1)!·[z^{2t+1}](…) = 2^r g(i)`, and likewise for `h`.

All hold. The general-`t` argument above is symbolic. The residue identities are checked exactly
only for small `t`, and the final certificate for `t ≤ 40`.

## 4. Positivity and the edge case `t = 0`

- **Positivity.** `X_m > 0` for `0 ≤ m ≤ t`, so `w_0 = X_0 > 0` and `w ≥ 0`. `wS ≥ 0`.
  `wB_j = 0` for `j ≥ d`, so (L1) holds with equality.
- **`t = 0`.** Here `n = 3`, `d = 2`, `wB = (1,1,0,0)·2^{−2}` and `wS = (2,0,0,0)·2^{−2}`, with
  `w = (1,1,0,0)`. This excludes `((3, 2, 2))`, and agrees with `QCode.not_hasParams_three_two_two`
  (Gottesman §7.4.4). My check covers `t = 0`.

## 5. The padding lift

§6's lift transports a certificate at `N` to `N − m`:
- `wB'_l = 2^m Σ_k C(m,k) wB_{l+k}`;
- `wS'_l = 4^m wS_{l+m}`;
- `w'_l = Σ_k C(m,k) w_{l+k}`.

This rests on the enumerator identities for padding with `|0⟩`: `A(x+y)^m`, `B(x+y)^m`, `S(2y)^m`.
It applies unchanged to `d = 2t + 2`, because `wB_j = 0` for `j ≥ d`, so (L1) carries over.

Exact check: for `t ≤ 5`, every length `1 ≤ n ≤ 6t + 2` satisfies (L1)–(L4) with the lifted
certificate. Length 0 has `K ≤ 1`.

## 6. Theorem 15 as a whole

- For `n = 6m − 1 + l`, the odd part (`d = 2t+1` needs `n ≥ 6t−1`) and the even part
  (`d = 2t+2` needs `n ≥ 6t+4`) give `d ≤ 2m + 1` if `l < 5` and `d ≤ 2m + 2` if `l = 5`. This is
  exactly Rains' statement.
- The note's claim that the two parts together give the full length bound is correct.
- The "Moreover" part (`K = 2` and the even subcode at `n = 6m − 1`) is not proved, as the note
  says.

## 7. Minor remarks

1. The docstring of `rains_even_closed_form.py` defines `g = (Dp + Dm)/2` and
   `h = (Dp − Dm)/2`, while §9 uses the opposite sign. The script then flips the orientation, and
   `check_values()` uses §9's sign. It would be cleaner to state §9's sign in the docstring.
2. §9's "Checks" line says "including `t = 0`" for (L1)–(L4). In the script, that is only via
   `check_values()`. My check covers it directly.
