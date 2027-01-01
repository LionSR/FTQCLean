# The qudit quantum Hamming bound in Lean: plan and estimate

Status: **plan only, no Lean.** It complements `qhb_qudit.md` (§§3, 5, 6), which it does not repeat.

**Target.** Every qudit code `((n, K ≥ 2, d))_q` satisfies `K V_t(n) ≤ qⁿ`, with
`V_t(n) = ∑_{i ≤ t} (q² − 1)^i C(n, i)` and `t = ⌊(d − 1)/2⌋`. The route is the crude route of
`qhb_crude_route.md`:
- the Li–Xing LP with `f = L_t²`;
- the two-centre identity;
- the crude count `B_q`;
- a length bound below which no code exists: quantum Singleton `n ≥ 4t + 1` for `q ≥ 4`, and
  something better for `q = 3`.

## 1. What of the qubit Lean proof carries over

**Already general in the library (no work):**
- Krawtchouk polynomials for any `c` (`ForMathlib/Combinatorics/BooleanCube/Krawtchouk.lean`,
  `krawtchouk c n j z`).
- The qudit enumerators, the MacWilliams identities and the qudit LP in exclusion form
  (`QuditEnumerator.lean`, `QuditLinearProgramming.lean`, `QCode.not_distGE_of_quditLP`).
- Quantum Singleton for any local dimensions and impure codes
  (`QCode.two_mul_add_one_le_card_of_distGE`, `Singleton.lean`).
- The qudit shadow inequalities (`ImpureCodeQuditShadow.lean`). These are needed only for `q = 3`.

**Generalizes with moderate, mechanical work (infrastructure, about 700–1100 lines):**
| Piece | Qubit file | What changes | Estimate |
|---|---|---|---|
| Li–Xing bound, in the form "`f`, `F ≤ λ f` ⇒ `qⁿK ≤ λ`" | `LiXing.lean`, `QCode.liXing` (F₂ only) | restate over `QuditEnumerator` | 150 |
| Two-centre identity `∑_i L(i)² K_i(s) = Q^n |B_t ∩ (B_t + z)|`, `Q = q²` | `LiXing.lean`, `Pauli.sum_lloyd_sq_mul_krawtchouk` (uses `F₂` signs) | needs characters of `(ℤ_q)²` (roots of unity), or a proof inside the Hamming scheme for any alphabet size `Q` | 300–450 |
| Crude count `|B_t ∩ (B_t + z)| ≤ B_q(n, s)` | `QHBGen.B`, `Quantum/Code/HammingBound/Crude.lean` | per-coordinate count with `q² − 2` "bad" letters | 150–250 |
| Lloyd values `L(s) = K_t(s−1; n−1)`, three-term recurrence, ratio | `Quantum/Code/HammingBound/Crude.lean` (`kp` = coefficient of `(1+3X)^a(1−X)^b`) | `3 → c` | 100–200 |

**`q`-specific and not reusable: the analysis.**
- `QHBStep1`, `QHBParity`, `QHBStage2`, `QHBStage4` and the exact checks for `t < 60` of
  `QHBStage5*` are written for `c = 3` and `n ≥ 6t − 1`. Examples: the `E(s)` ratio bound, the
  Padé bound, the 40-interval table, `kappa`, and the `decide` checks.
- For qudits the regime is `n ≥ 4t + 1`, and every constant depends on `q`.
- They total about 2,500 lines for the one value `c = 3`. The **structure** (ratio bound,
  monotonicity in `n`, a certified step in `s` for `t ≥ T₀`, exact checks below `T₀`) carries
  over. The numbers do not.

## 2. Estimates

**`q ≥ 5`.**
- *The new difficulty is uniformity in `q`.* There are infinitely many `q`, so neither the
  large-`t` step nor the small-`t` checks can be done per `q` by `decide`. The numbers favour a
  uniform proof. At `n = 4t + 1`, the worst ratio `max_s V B_q / L²` decreases in `q` and
  converges:

  | `q` | `t = 1` | `2` | `5` | `10` | `20` |
  |---|---|---|---|---|---|
  | 5 | 0.328 | 0.389 | 0.437 | 0.456 | 0.466 |
  | 7 | 0.320 | 0.378 | 0.423 | 0.441 | 0.450 |
  | 16 | 0.314 | 0.369 | 0.413 | 0.429 | 0.438 |
  | 101 | 0.313 | 0.367 | 0.410 | 0.427 | 0.435 |

  In all of these, `L > 0` for `s ≤ 2t` (`qhb/qudit_crude.py`, exact). Two candidate plans:
  - prove monotonicity in `c = q² − 1 ≥ 24` of a normalised form of the crude inequality;
  - or prove the inequalities as polynomial inequalities in `c` for `c ≥ 24`. For small `t`, after
    substituting `c = 24 + u`, these might become polynomials with nonnegative coefficients,
    which `positivity` or `nlinarith` could check.
- *Paper:* 2–4 days (§3 of `qhb_qudit.md`) plus the uniformity in `q`, which is new and the
  main risk. Monotonicity in `n` from `4t + 1` also needs care: the qubit proof had the margin
  of `n ≥ 6t − 1`.
- *Lean:* infrastructure 700–1,100 lines, plus analysis 2,500–4,000 lines (the qubit analogue,
  plus uniformity in `c`). **About 3,500–5,000 lines in all: several sessions, not one task.**

**`q = 4`.**
- Numerically fine up to `t = 60` (ratio about `0.49`).
- The asymptotic root margin at `n = 4t` is only `+0.009 n` (`qhb_qudit.md` §2). The certified
  large-`t` step would need much finer bounds than the qubit Padé/table step.
- Estimate: the `q ≥ 5` effort plus 50%, with real risk that an analytic bound for all large `t`
  is out of reach. A fixed `c = 15` removes the uniformity problem.
- Recommendation: attempt only after `q ≥ 5`.

## 3. A closed-form qutrit shadow certificate by the residue method?

**What the residue method needs.**
- An ansatz in which the optimal dual has `w_i = 0` beyond some `i₀`. That forces
  `g ± h` to be products of linear factors.
- `wB` supported below `d`, so that `g` has degree `≤ d − 1`.
- A shadow kernel whose generating function is a product. For qudits the kernel is
  `(−1)^i (q−1)^{n−i} K_j(i)`, with generating function `(1 + cz)^{n−i}(1 − z)^i` times a
  constant. The substitution generalises: `1 + cz ↦ (c+1)/D`, `1 − z ↦ (c+1)(1+s)/D`,
  `D = c + 1 + cs`. So the **machinery** (`coeff_lhs_*`, integration by parts, polynomial
  identities) carries over formally.

**What the qutrit data show (`qhb_qudit.md` §6).**
- The duals need rows `B_j ≥ A_j` above `d` (some `wB_j < 0` for `j > d`). So `g` has degree
  above `d − 1`.
- The shadow row is used only sporadically.
- The support changes from `t` to `t`.
- The threshold `n = ⌊9t/2⌋ − 1` depends on the parity of `t`.
- The ordinary impure LP, without the shadow, already gives almost all of the bound. These are
  Delsarte-type LP bounds, which rarely have closed forms.

**Plausibility: low, perhaps 20%.**
- The cheapest test is 1–2 hours.
- First get exact duals for `t ≤ 15`, which needs a faster exact LP: for example floating LP
  plus rational reconstruction and an exact check.
- Then impose the qubit-style ansatz: `w_i = 0` beyond `2t` or `2t + 1`, and `g ± h` with
  prescribed integer roots and one or two free linear factors. Test whether any member is a
  valid certificate at `n = ⌊9t/2⌋ − 1`.
- If none is, the qutrit case needs another LP polynomial than `L²` near the root, presumably as
  in Zhang–Chen's `q ≥ 3` paper (arXiv:2606.22538, unread here). That would replace the length
  bound rather than certify it.

## 4. Recommendation

1. **Lean, now, independent of the analysis (about 600 lines, one session).**
   - The qudit Li–Xing bound and the two-centre identity for alphabet size `Q`.
   - The qudit crude count and the `c`-ary Lloyd values.
   - With these, any later analysis plugs in, and the qubit files could be restated as the case
     `q = 2`.
2. **Paper, time-boxed (3 hours).** A uniform-in-`q` proof of the crude inequality for `q ≥ 5` at
   `n ≥ 4t + 1`. Go to the Lean analysis only if it is found.
3. **Qutrits.** Run the 1–2-hour ansatz test of §3 before anything else. Stop if it fails.
