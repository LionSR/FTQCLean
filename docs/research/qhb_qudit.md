# The crude route for qudits: an assessment

**Verdict.**
- **Feasible for `q ≥ 5`.** Plausibly also for `q = 4`, with thin margins.
- **Not by this route alone for `q = 3`.**
- **Main obstacle:** for `q = 3`, the length bound available for impure codes (quantum
  Singleton, `n ≥ 4t + 1`) is too short. The route needs about `n ≥ 4.44 t`, and the crude
  inequality fails at `t = 25`, `n = 101`.
- **Caveat on novelty.** The qudit QHB for degenerate codes is no longer open on arXiv:
  - Zhang–Chen, arXiv:2606.22538, claim every local dimension `q ≥ 3`;
  - Grishin–Zabokritskiy, arXiv:2610.30088, claim every `p ≥ 2`.
  
  Both are unrefereed preprints (see `qhb_frontier.md`, table in §1). Sarvepalli–Klappenecker
  (arXiv:0812.2674) is the last refereed result: CSS codes for `q ≥ 5`, and codes with
  `k + d ≤ (1 − 2e q⁻²) n`.

Scripts: `qhb/qudit_crude.py`. All numbers below are exact rational computations unless they are
labelled asymptotic.

## 1. What carries over to local dimension `q`

Each site has `q²` Paulis. The Krawtchouk parameter is `c = q² − 1`, and
`V = ∑_{i≤t} c^i C(n, i)`.
- **Li–Xing reduction.** The LP with `f = L²` and `F(j) = ∑_i L(i)² K_i(j)` gives
  `K V ≤ qⁿ`, provided `V c(s) ≤ L(s)²` for `1 ≤ s ≤ 2t`. The two-centre identity holds
  verbatim, with `4ⁿ` replaced by `q^{2n}`. The library's qudit LP files
  (`QuditLinearProgramming.lean`, `ImpureCodeQuditShadow.lean`) are the natural base for this.
- **Crude count.** For `wt z = s`, classify `y` per coordinate:
  - off the support of `z`: nonzero, `q² − 1` choices (set `Q`);
  - on the support: either `0` or `−z_p` (2 choices), or "bad", `q² − 2` choices (set `R`).

  Then `s + #R + 2#Q ≤ wt y + wt(y + z) ≤ 2t`, so

      c(s) ≤ B_q(n, s) = ∑_{j, r : s + r + 2j ≤ 2t} C(n−s, j) C(s, r) (q²−2)^r 2^{s−r} (q²−1)^j.

  For `q = 2` this is `QHBGen.B`.
- **Lloyd values and the ratio bound.** `L(s) = K_t(s−1; n−1)` holds for every `q`. Lemma 3 of
  `qhb_crude_route.md` (the three-term recurrence) has a `c`-ary analogue. The analogue of
  "`L > 0` for `s ≤ 2t`" needs the first root of `K_t(·; n−1)` to lie beyond `2t − 1`.
- **Length bound.** No `((n, K ≥ 2, 2t+1))` code exists with `n ≤ 4t`. This is in Lean for any
  local dimensions and impure codes: `two_mul_add_one_le_card_of_distGE` (`Singleton.lean`), with
  `δ = 2t`. For `q ≥ 3` there is **no Rains-type shadow bound** of the qubit kind. The library's
  qudit shadow (Rains' reduction map, `ImpureCodeQuditShadow.lean`) gives LP inequalities, but
  no closed length bound is known to us. Quantum MDS codes of length close to `4t` exist for
  large `q`, so `n ≥ 4t + 1` is essentially sharp there.

## 2. Where the crude inequality `V B_q ≤ L²` holds

**Smallest `n*` such that `V B_q(n, s) ≤ L(s)²` for all `n ≥ n*` and all `s ≤ 2t`** (scanning `n`
up to `40t`):

| `q` | `t = 1 … 8` |
|---|---|
| 2 | 5, 10, 16, 21, 26, 31, 36, 42 (`≤ 6t − 1`; Rains) |
| 3 | 4, 8, 12, 15, 19, 23, 27, 31 |
| 4 | 3, 7, 10, 14, 17, 21, 24, 28 |
| 5 | 3, 6, 10, 13, 16, 20, 23, 27 |
| 7 | 3, 6, 9, 12, 15, 19, 21, 24 |
| 9 | 3, 6, 9, 11, 14, 17, 20, 24 |

So for every `q ≥ 3` and `t ≤ 8`, `n* ≤ 4t + 1`, and the quantum Singleton bound suffices.

**Larger `t`, at `n = 4t + 1`** (the shortest length allowed), worst ratio over `s`:
- `q = 4`: `0.4901` (`t = 40`), `0.4920` (`t = 60`).
- `q = 5`: `0.4708` (`t = 40`), `0.4726` (`t = 60`).
- `q = 3`:
  - `0.611`–`0.617` for `t = 22, 24, 26, 30`;
  - but **`t = 25` fails**: the ratio is `1.301` at `n = 101`, `s = 49`.
  - Scanning `n ∈ [4t+1, 5t]` for `21 ≤ t ≤ 40`, this is the only failure.

**Asymptotics.** By the standard first-root asymptotics of Krawtchouk polynomials, with
alphabet size `Q = q²` and `τ = t/n`,
`x₁/n ≈ (Q−1)/Q − ((Q−2)/Q) τ − (2/Q) √((Q−1) τ (1−τ))`.
The root reaches `s = 2t` when `n/t = ν*`:

| `q` | `ν*` | `x₁/n − 2t/n` at `n = 4t` |
|---|---|---|
| 2 | 5.886 (Rains' `6`) | — |
| 3 | 4.436 | −0.078 |
| 4 | 3.954 | +0.009 |
| 5 | 3.714 | +0.060 |
| 7 | 3.475 | — |
| 9 | 3.356 | — |
| 16 | 3.189 | — |

For `q = 3`, then, the root of `L` lies inside `s < 2t` at `n ≈ 4t` for large `t`. At `t ≥ 25` and
`n = 4t + 1`, `L` already changes sign before `s = 2t` (at `s = 50, 51, 58, 76` for
`t = 25, 26, 30, 40`). The crude inequality then fails whenever an integer `s` falls close to the
root, as at `t = 25`. Lemma 3's positivity is lost as well.

## 3. Verdict per `q`

- **`q ≥ 5`.** The crude route with quantum Singleton (no shadow) should prove the QHB for
  every `t`.
  - The margins resemble the qubit case: worst ratio about `0.47` at `n = 4t + 1`, and the root
    stays beyond `2t` by `0.06 n`.
  - The work: a `q`-ary version of `qhb_crude_route.md` §§3–7. That is the three-term recurrence
    with `c = q² − 1`, a ratio bound, Lemma 5 for `B_q`, monotonicity in `n`, and a certified
    step in `s` at `n = 4t + 1` for `t ≥ T₀`, plus finitely many exact checks.
  - Every ingredient has a direct analogue. Estimate: a few days on paper. Lean: the qubit
    stages with `c` as a parameter, `+30%`.
- **`q = 4`.** Numerically fine up to `t = 60` (ratio about `0.49`), but the root margin at
  `n = 4t` tends to `+0.009 n`. An analytic proof is possible but tight; the ratio bound of
  Lemma 3 may need sharpening. Partial.
- **`q = 3`.** The crude route with quantum Singleton fails: a counterexample to the crude
  inequality at `t = 25`, `n = 101`. Two remedies:
  - a length bound `n ≳ 4.44 t` for impure qutrit codes. Candidate: the qudit shadow LP of
    `ImpureCodeQuditShadow.lean`, untested here;
  - a different LP polynomial than `L²` near the root, as presumably in Zhang–Chen's `q ≥ 3`
    paper. Not checked.
- **`q = 2`.** Done (`qhb_crude_route.md`), with Rains' bound now proved for impure codes
  (`rains_thm15_proof.md`).

## 4. What is not done

- No `q`-ary analytic proof.
- No exact certificate of `V B_q ≤ L²` for all `t`; the checks above are per `(q, t)`.
- No test of the qudit shadow LP's length threshold for `q = 3`.
- No reading of Zhang–Chen's `q ≥ 3` paper or of Grishin–Zabokritskiy for how they handle the
  short lengths.

## 5. Qutrits: the qudit shadow LP gives about `n ≥ 4.5 t`

The test asks whether the qudit shadow inequalities exclude impure `((n, 2, 2t+1))₃` codes up to
the length the crude route needs (`qhb/qudit_shadow_lp.py`, exact phase-1 simplex).
- *The program.*
  - Unknowns `A_i ≥ 0`, with `A_0 = 1`.
  - `qⁿ B_j = K ∑_i A_i K_j(i)`, with the Krawtchouk polynomials for `q²` letters.
  - `B_j = A_j` for `j < d`, and `B_j ≥ A_j` for `j ≥ d`.
  - The shadow inequalities `∑_i (−1)^i (q−1)^{n−i} K_j(i) A_i ≥ 0`, which are
    `QCode.quditShadow_lp` (Rains' reduction map, `ImpureCodeQuditShadow.lean`).
- *Validation.* At `q = 2` it reproduces Rains: first feasible `n = 5, 11, 17` for
  `t = 1, 2, 3`.

**First feasible length at `q = 3`, `K = 2`.** Every shorter `n` checked from `4t + 1` up is
infeasible, i.e. excluded.

| `t` | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| first feasible `n` | 5 | 9 | 13 | 18 | 22 | 27 | 32 | 36 | 45 |
| `n/t` | 5.00 | 4.50 | 4.33 | 4.50 | 4.40 | 4.50 | 4.57 | 4.50 | 4.50 |

For `t = 10`, only `n = 43, 44` were run (both infeasible) and `n = 45` is feasible. The runs for
`t = 12, 14, 16` did not finish (stopped after about 15 minutes; `t = 12`, `n = 51` is
infeasible).

So the qutrit shadow LP excludes lengths up to about `4.5t − 1`. The crude route needs about
`4.44t` asymptotically, and only from `t ≈ 25` on; below that, Singleton (`4t + 1`) suffices.

**The crude inequality just above `4.5t`, at `q = 3`.** For `t = 25, 40, 60` and
`n ≈ 4.5t, 4.5t + 1`:
- `L > 0` for all `s ≤ 2t`;
- worst `V B₃/L² = 0.44`–`0.46`.

The only failure found, at `t = 25`, `n = 101`, lies inside the excluded range.

**Verdict for `q = 3`: within reach, numerically.** The route is: crude route above the LP
threshold, quantum Singleton plus the crude route for `t ≤ 24`.
- What a proof needs, beyond the `q`-ary version of the crude-route analysis (§3):
  - an **all-`t` dual certificate for the qutrit shadow LP** at `n ≈ ⌊4.5t⌋ − 1`, the analogue
    of the closed-form Rains certificate of `rains_thm15_proof.md`;
  - the padding lift for shorter `n`. The qudit analogue needs the enumerator identities of
    `C ⊗ |0⟩`. The single-site factor for `|0⟩` is `x + (q−1)y` for `A` and `B`, and has an
    analogous factor for the qudit shadow. This is to be checked.
- Margins: `4.5` against `4.436` is thin asymptotically. The finite-`t` checks have comfortable
  ratios (`≤ 0.46`).
- Not done: such a certificate, its pattern, or `t > 10`.

If the qutrit certificate has a closed form like the qubit one, the qudit QHB for every `q ≥ 3`
would follow by our route. That would be an independent proof of what Zhang–Chen and
Grishin–Zabokritskiy claim. Recommendation: continue only with a faster exact LP (to get `t` up to
about 20) and a search for the certificate pattern. Otherwise stop here.

## 6. Qutrit certificates: structure (first look)

Exact duals at the largest infeasible lengths (`qhb/qutrit_duals.py`; `n = ⌊9t/2⌋ − 1`):
- **The relaxed program is no longer enough.** At `t = 2, 3` it is infeasible: `n = 8, 12`,
  which is quantum Singleton, using only `wS_0`. At `t = 4, 5` (`n = 17, 21`) it is feasible.
  So, unlike qubits, the qutrit certificates need `A_i ≥ 0` or `B_j ≥ A_j` above `d`.
- **The full-LP duals.** At `t = 4` the dual uses one row `B_j ≥ A_j` (`j = 10`) and no shadow
  row at all. At `t = 5` it uses one such row (`j = 12`) and a single shadow row (`j = 3`). In
  both, `w_i > 0` for `i ≤ 2t − 1` or so, and `0` beyond.
- **The ordinary impure LP (no shadow) gives the same thresholds** at `t = 4, 5, 6` (infeasible
  at `n = 17, 21, 26`, feasible at `n + 1`). At `t = 7` it is feasible at `n = 31`, where the
  shadow LP is infeasible. So for qutrits, most of the length bound up to `4.5t` comes from the
  Shor–Laflamme/Rains LP itself.
- **No clean pattern yet.** The dual vertices change support from `t` to `t` (a single extra row
  `j = 2t + 2`, and a shadow row that appears or not). The qubit trick, where `w = 0` beyond
  `2t` forces a product form, does not apply directly. A canonical dual, e.g. one minimising
  support, and data for `t` up to about 15 would be needed. That needs a faster exact LP than
  the pure-Python simplex used here, which takes minutes at `n ≈ 40`.

**Assessment.** A closed-form all-`t` qutrit certificate is not in sight from these data. The
qutrit line is therefore paused at "numerically within reach" (§5), with the obstacle being an
all-`t` certificate whose structure is not yet visible. Recommendation: stop here unless a
faster exact LP becomes available.
