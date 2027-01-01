# The degenerate quantum Hamming bound: where the question stands (December 2026)

Follow-up to `docs/research/surveys/old_ftqc_open_questions.md`, item 5. Sources were read from the arXiv
PDFs (pdftotext). Quotations are verbatim.

**Library update.** The all-length question for binary degenerate stabilizer
codes raised in this survey is now resolved in Lean for every radius.
See [Section 9](#9-all-lengths-and-radii) for the theorem. The earlier targets
and numerical observations below record the state of the investigation
before the general proof.

## 1. What is settled

**Statement.** An `((n, K, d))` code with `t = ⌊(d − 1)/2⌋` satisfies the quantum Hamming bound
(QHB) if `K ∑_{j ≤ t} 3^j C(n, j) ≤ 2^n` (for qubits; `(q² − 1)^j` and `q^n` in local dimension
`q`).

| Result | Codes covered | Status |
|---|---|---|
| Gottesman, thesis quant-ph/9705052, §7.3 | stabilizer codes, `t = 1, 2`, all `n`; the source says all codes on fewer than 30 qubits follow from LP bounds | proof in the thesis |
| Yu–Lai–Oh, arXiv:1005.4758 | general codes at distance 3 and 4 (as reported by arXiv:2610.30088, §1) | published claim |
| Li–Xing (arXiv:0907.3802 and later work) | general codes, fixed `d`, `n ≥ M(t)` | asymptotic in `n` |
| Sarvepalli–Klappenecker, arXiv:0812.2674 | CSS codes over alphabets of size `q ≥ 5`, and codes with `k + d ≤ (1 − 2e q⁻²) n` | |
| Dallas–Andreadakis–Lidar, arXiv:2208.11800 | general qubit codes with `d < 127` | **conditional**: see below |
| Nemec–Tansuwannont, arXiv:2306.00048 | a bound *stronger* than the QHB for degenerate stabilizer codes; Corollary 2 for all `[[n, k, 3]]`; Corollary 1 for `t ≥ 2` only when `n ≥ N(t)`, with `N(2) = 60` | |
| **Zhang–Chen, arXiv:2606.15558 (June 2026)** | **every exact binary code with `K > 1`, all `n, d`** | preprint, 22 pages including supplementary material; Theorem 1 proved in Lean by a different route (`QCode.hamming_bound_qubit`, `Quantum/Code/HammingBound/Every.lean`) |
| Zhang–Chen, arXiv:2606.22538 (v2 October 2026) | every local dimension `q ≥ 3` | preprint, 45 pages |
| Grishin–Zabokritskiy, arXiv:2610.30088 (v2 October 2026) | Yu–Lai–Oh's strengthened bounds for every local dimension `p ≥ 2`, every `t`, `d = 2t + 1` and `2t + 2`; the case `e = 0` gives the ordinary QHB | preprint, 180 pages; states "our proof does not use their result" (Zhang–Chen's) |

**Why Dallas–Andreadakis–Lidar is conditional.** In their own words: "Li and Xing do not
explicitly prove that the minimum n for which this condition holds is N(d), but they take this to
be true in their numerical calculations of N(d). We conjecture this in our work as well" (their
eq. (14)). They checked the condition numerically for `d = 21`, `n ≤ 499`.

**So the question as Gottesman posed it ("It is still unknown whether there are any degenerate
codes that exceed the limits set by the quantum Hamming bound", thesis §7.3) is claimed solved,
twice and independently, in 2026 preprints.**
- Zhang–Chen, Theorem 1: "Every exact binary quantum subspace code ((n, K, d)) with K > 1
  satisfies Eq. (1)."
- Grishin–Zabokritskiy, abstract: the ordinary bound for general codes in every local dimension.

The proofs are the Li–Xing linear program plus combinatorial estimates. Zhang–Chen use an exact
count of intersections of quaternary Hamming balls, monotonicity in `n` and in the separation of
the centres, and a node–edge charging inequality at the shortest length allowed by Rains' bound
`n ≥ 3d − 4`. Grishin–Zabokritskiy prove `K f(0) ≤ p^n E f(X)`, with `X ~ Bin(n, 1 − p⁻²)`, for
every real polynomial `f` of degree less than `d` that is nonnegative on `{0, …, n}` and positive
at 0. Neither is refereed as far as I found.

**Smallest open case.** For the ordinary QHB: none, if the 2026 preprints are right. What remains
open, stated in the sources:
- **Nemec–Tansuwannont's stronger degenerate-stabilizer bound for `t ≥ 2` at short lengths.**
  Their eq. (18) is `k ≤ n − 1 − log₂ ∑_{i ≤ t} 3^i C(n − 2t, i)`, proved for `n ≥ N(t)`, with
  `N(2) = 60`. Their conclusion: "It would be interesting to see if the approach used by Li and
  Xing could lead to smaller values of N(t) that could be used to prove Corollary 1 holds for all
  n for values of t > 1." Also their eq. (17): "We conjecture that … N(0, t) = 2t a₀."
- Their question for nonadditive codes: "whether or not a similar bound can be found for
  nonadditive codes".

## 2. The library

- `QCode.hamming_bound` (`FTQCLean/Quantum/Code/Bounds.lean`, line 467) is what it says: Gottesman,
  Theorem 7.2, with the hypothesis `¬ IsDegenerateFor Q t` (nondegenerate). `StabCode.hamming_bound`
  and `FieldStabCode.hamming_bound` likewise assume nondegeneracy.
- `FTQCLean/Quantum/Code/Enumerators/LinearProgramming.lean` has, for general codes:
  - the weight enumerators `A_j`, `B_j` and the shadow;
  - the MacWilliams identities with `krawtchouk 3 n`;
  - the certificate theorem `QCode.not_distGE_of_shadowLP`;
  - specific non-existence results: no `((4, K, 3))`, no `((7, K ≥ 4, 3))`, no `((7–9, K, 4))`, no
    `((10, K, 5))`.

  The MacWilliams step there is stated for `K · 2^r = 2^n` (`macWilliams_of_finrank_mul`). Codes
  of dimension at least `2^{n−r}` are reduced to that case (`QCode.exists_hasParams_of_le`).
- **Not covered:** the QHB at `d = 3` for all `n`, for stabilizer or general codes. The LP
  machinery handles fixed small `n` only.

## 3. A new case within reach: Nemec–Tansuwannont, Corollary 1, at `t = 2` for all `n`

**Computation** (`docs/research/quantum-hamming/qhb/nt_lp.py`, floating-point LP with scipy/HiGHS). For each
`11 ≤ n ≤ 59` (Rains: `n ≥ 3d − 4 = 11`), I took every `k` that is allowed by the QHB but violates
their eq. (18) at `t = 2`. For each I solved the LP relaxation for a degenerate `[[n, k, 5]]`
stabilizer code:
- the stabilizer enumerator `A`, with `A₀ = 1` and `∑ A = 2^{n−k}`;
- the normalizer `B = 2^{−(n−k)} K A`, with `B ≥ A` and `B_j = A_j` for `1 ≤ j ≤ 4`;
- the shadow `≥ 0`;
- degeneracy: `A₁ + … + A₄ ≥ 1`.

| n | k excluded | LP that excludes it |
|---|---|---|
| 15 | 5 | the ordinary LP (degeneracy not needed) |
| 20, 21 | 9, 10 | the ordinary LP |
| 26 | 14 | **only with the degeneracy constraint** (the ordinary LP is feasible) |
| 27–30, 35–42, 47–59 | QHB value | the ordinary LP |
| all other n in 11–59 | none in the gap | — |

**Consequence, if confirmed with exact certificates.** Every degenerate `[[n, k, 5]]` stabilizer
code with `n < 60` satisfies eq. (18). With Nemec–Tansuwannont's proof for `n ≥ 60`, this gives
their Corollary 1 at `t = 2` for every `n`, the case they ask for. It is not yet confirmed: the LP
is floating-point, and exact rational dual certificates are the next step.

## 4. Proposed targets

1. **(Recommended, new, small.) Corollary 1 at `t = 2` for `11 ≤ n ≤ 59`, in Lean, by exact
   rational LP certificates.**
   - About 25 `(n, k)` pairs.
   - It needs the degeneracy constraint added to the library's stabilizer LP (`StabCode`
     weight counts, MacWilliams, shadow).
   - Estimate: 400–700 lines plus certificate data.
   - The part `n ≥ 60` stays on paper (Nemec–Tansuwannont's analytic proof) unless formalized
     later.
   - It settles a case that the source states as open. A first step is to recompute the
     certificates in exact arithmetic.
2. **(Large, high value.) Formal verification of Zhang–Chen, arXiv:2606.15558: the QHB for all
   qubit codes.**
   - This would be the first machine check of a claimed resolution of a question open since 1997.
   - It needs the Li–Xing LP theorem for general `K` (not only `K = 2^{n−r}`), the two-centre
     intersection identity (their eq. (3)), Lemmas 1–4 of their supplementary material and the
     node–edge charging inequality.
   - Estimate: 3000–8000 lines. Feasible in stages: first the reduction to the ratio inequality
     `R_{n,t}(s) ≤ 1`, then the estimates.
3. **(Base, known.) Gottesman, thesis §7.3, `t = 1`** for stabilizer codes (≤ 600 lines). This is
   library work only, since Yu–Lai–Oh already cover general codes at `d = 3`.

## 5. Result: Nemec–Tansuwannont, Corollary 1 at `t = 2` and Corollary 2 at `t = 1`, for every `n` (Lean)

`StabCode.degenerate_hamming_two` (`FTQCLean/Stabilizer/Bounds/DegenerateHammingAll.lean`, combining
`StabCode.degenerate_hamming_two_of_card_le_59` in `DegenerateHammingTwo.lean` with
`StabCode.degenerate_hamming_two_of_card_ge_57`): every stabilizer code on **any** `n` qubits with
distance at least 5 and a nonidentity stabilizer element of weight at most 4 satisfies
`2^(k+1) ∑_{i ≤ 2} 3^i C(n − 4, i) ≤ 2^n` (their eq. (18) at `t = 2`). The same file also proves
the general disjoint-stabilizer packing bound (`StabCode.exists_disjoint_degenerate_hamming`),
Corollary 1 asymptotically for every `t ≥ 1` (`StabCode.degenerate_hamming_asymptotic`), and
Corollary 2 (`t = 1`, `d = 3`) for every `n` (`StabCode.degenerate_hamming_one`).

- **`n ≥ 57` (`t = 2`), `n ≥ 11` (`t = 1`), and general `t ≥ 1`.** Taking a maximal pairwise
  support-disjoint family of `m ≥ 1` low-weight stabilizers gives `2^(k+m) V_t(n − 2tm) ≤ 2^n`,
  and step-`2t` induction (with Bernoulli's ratio inequality for general `t ≥ 1`) establishes
  `2 V_t(n − 2t) ≤ 2^m V_t(n − 2tm)` for all `n ≥ N(t)` (with `N(2) = 57 < 60` and `N(1) = 11`).

- **`n ≤ 10`.** Vacuous for `k ≥ 1`: Rains (`StabCode.rains_odd`) gives `n ≥ 11` at distance 5.
  For `k = 0` it is arithmetic, with `n ≥ 1` because the code is degenerate.
- **`11 ≤ n ≤ 59`.** Let `k₀(n)` be the least `k` violating eq. (18). A degenerate code with
  `k ≥ k₀` gives one with `k = k₀` (logical operators moved into the stabilizer; distance and
  degeneracy kept). That code is excluded by an exact integer certificate of the shadow linear
  program with the degeneracy constraint `A₁ + ⋯ + A₄ ≥ 1`.
- **Certificates.** Each has 6–7 nonzero entries of at most 13 digits. They were found by
  `qhb/certs2.py` (a floating-point LP maximizing a uniform margin, rounded and checked exactly
  in Python) and are checked in Lean by `rfl`. The Krawtchouk values use binomials through
  descending factorials; the file checks in about 33 s.
- **Degeneracy is needed at `n = 26, 27, 35–39, 47–58`.** At these lengths the plain shadow LP
  is (numerically) feasible at `k₀`.
- **Files.** `qhb/certs_all.json` holds the certificates. `qhb/genlean.py` and
  `qhb/DegenerateHammingTwo.template.lean` regenerate the Lean file.

## 6. Zhang–Chen at d = 5, in Lean

`QCode.hamming_bound_five` (`FTQCLean/Quantum/Code/HammingBound/Five.lean`): every qubit code `((n, K, 5))`
with `K ≥ 2`, degenerate or not and stabilizer or not, satisfies
`K (1 + 3n + 9 C(n, 2)) ≤ 2ⁿ`. This is Zhang–Chen's Theorem 1 at `d = 5`.

Ingredients:
- `QCode.liXing`: the Li–Xing linear program for every `K` (`LiXing.lean`).
- `Pauli.sum_lloyd_sq_mul_krawtchouk`: their two-centre identity, eq. (3).
- Direct bounds `c(s) ≤ 16n − 12, 16n − 16, 64, 16` for `s = 1, …, 4`, and `c(s) = 0` for
  `s ≥ 5`. They come from `s + #bad + 2 #outside ≤ wt y + wt(y + z) ≤ 4`.
- Polynomial inequalities `V c ≤ L₂²` for `n ≥ 11`, as explicit quartics in `n − 11` with
  positive coefficients.
- Rains at `t = 2` for every code (`QCode.not_distGE_five_of_card_le_ten`): shadow certificates
  for `n ≤ 9` (`qhb/rains2.json`), plus the library's `n = 10`.

Zhang–Chen's general proof of `R_{n,t}(s) ≤ 1` (supplementary sections S2–S8) is not used and not
formalized. For `d = 3, 4, 6, 7, 8` see §7.

## 7. Zhang–Chen at d = 3, 4, 6, 7, 8, in Lean

`FTQCLean/Quantum/Code/HammingBound/Small.lean`. Every qubit code with `K ≥ 2`, degenerate or not and
stabilizer or not:
- `QCode.hamming_bound_three`, `hamming_bound_four`: `K (1 + 3n) ≤ 2ⁿ` at `d = 3, 4`.
- `QCode.hamming_bound_six`: `K V₂(n) ≤ 2ⁿ` at `d = 6` (from `hamming_bound_five`).
- `QCode.hamming_bound_seven`, `hamming_bound_eight`:
  `K (1 + 3n + 9 C(n, 2) + 27 C(n, 3)) ≤ 2ⁿ` at `d = 7, 8`.

The even distances follow from `DistGE.mono`, as in the source. No puncturing is used.

Ingredients:
- `QCode.hamming_bound_of_lloyd` works for every `t`. It reduces the bound to
  `V_t(n) B_t(n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t`.
- `B_t(n, s)` is a uniform bound on `c(s)`. It sums `2^s 3^#Q` over sets `Q` off the support and
  `R` on it with `s + #R + 2#Q ≤ 2t` (`QHBGen.card_inter_le_B`).
- For `t = 1, 3` and `n ≥ 6t − 1`, `L_t(s)² − V_t B_t` is a polynomial in `n − (6t − 1)` with
  nonnegative coefficients (`qhb/genpoly.py`). It is checked by `ring_nf; positivity`.
- Rains at `t = 1, 3` for every code: `QCode.not_distGE_three_of_card_le_four` and
  `not_distGE_seven_of_card_le_sixteen`. These use shadow certificates with `r = n − 1`
  (`qhb/rains_d.py`, `qhb/rains1.json`, `qhb/rains3.json`), with at most 20 digits, checked by
  `decide`.

For `t = 2`, `B₂` also works (worst ratio 0.744), but `Quantum/Code/HammingBound/Five.lean` already proves that case.
Numerically, the worst ratio `V B / L²` is 1.0 at `t = 1` (`n = 5`, `s = 2`) and 0.69 at `t = 3`
(`n = 17`, `s = 2`). `t ≥ 4` is not proved; the uniform bound `B_t` has not been checked there.

## 8. Does the crude route work for every t? (numerics, no Lean)

**The bound.** For `wt z = s`, every `y` with `wt y ≤ t` and `wt(y + z) ≤ t` is fixed by its
nonzero coordinates `Q` off the support of `z` and the coordinates `R` of the support where it is
neither `0` nor `z`. Then `s + #R + 2#Q ≤ 2t`, and at most `2^s 3^#Q` words share `Q` and `R`. So
`c(s) ≤ B_t(n, s) = 2^s ∑_{j} 3^j C(n − s, j) ∑_{r ≤ 2t − s − 2j} C(s, r)`
(`QHBGen.card_inter_le_B`). Zhang–Chen use the exact count `c(s)` instead.

**(1) Numerics, exact in rationals (`qhb/uniform_t.py`).** For every `t ≤ 30` and every
`1 ≤ s ≤ 2t`:
- `L_t(s)² − V_t(n) B_t(n, s)` is a polynomial in `x = n − (6t − 1)` with all coefficients `≥ 0`.
  So `V B ≤ L²` holds for all `n ≥ 6t − 1`.
- The largest ratio `V B / L²` is always at `n = 6t − 1`, `s = 2`. It is 1 at `t = 1`, 0.744 at
  `t = 2`, 0.690 at `t = 3`, 0.629 at `t = 10` and 0.614 at `t = 30`.
- At `n = 6t − 1` for `t = 60, 100, 150, 400`, the worst `s` is still 2, with ratio 0.6078 at
  `t = 400`. At `s = 2t` the ratio is about `10⁻⁵⁸` at `t = 150`.

**Limit for fixed `s`.** At `n = 6t` and `t → ∞`, the ratio of consecutive volume terms tends to
15. This gives `L(s) ≈ V (7/9)^s` and
`V B / L² → (135/49)^s ∑_r C(s, r) 15^{−⌈(s + r)/2⌉}`.
- The values are 0.3673, 0.6072, 0.3963, 0.4321 for `s = 1, …, 4`, matching the computed values
  at `t = 400`.
- The limit decays like `0.895^s`, and its maximum is at `s = 2`.

So the crude bound never fails for `t ≤ 30`, and by this heuristic not for large `t` either. The
margin tends to about `1/0.607`.

**(2) Towards a uniform proof (not done).** This follows Zhang–Chen's frame but replaces their
node–edge charging (S4–S8, certificates P1–P4) by the explicit `B`. The account of S2–S8 below
comes from a summary of their HTML; I checked only the main text verbatim.
- *Separation step.* With `u_s = (L(s) − L(s+1)) / (4 L(s))`, their bound (as reported) is
  `u_s ≤ t / (18t − 5s − 1)` at `n₀ = 6t − 1`. It holds numerically for `t ≤ 30`.
- Using it, the two-step inequality `B(s+2)/B(s) ≤ ((1 − 4ū_s)(1 − 4ū_{s+1}))²` holds at `n₀` for
  all `2 ≤ s ≤ 2t − 2`, for `t ≤ 60` (`qhb/chain_t.py`). The minimum margin is 1.149, at
  `s = 3`.
- It fails at `s = 1` (margin 0.93), and the one-step version fails at `s = 3`. So the bases are
  `s = 1, 2, 3`, with limits 0.367, 0.607, 0.396.
- *Length step.* `V B / L²` decreases in `n` for `n₀ ≤ n ≤ n₀ + 60` and `t ≤ 16`. This is
  numerical only. Zhang–Chen's eq. (6) is for the exact `c`, and I have no proof for `B`.
- *What a uniform proof needs:*
  1. a closed-form bound on `B(s+2)/B(s)` at `n₀` (sums of binomials, plausibly termwise);
  2. bases `s = 1, 2, 3` for all `t`, in closed form;
  3. their `u_s` bound, or a proof of it;
  4. a length step for `B`, or nonnegativity of the coefficients in `x` for every `t`.
  None of these is proved. If 1 and 4 have short proofs, this replaces S4–S8; I have not found
  them.

**(3) Rains for every `t` in Lean.** The library has `StabCode.rains_odd` for stabilizer codes,
`t ≤ 7`, by per-`t` certificates. For every code, I have per-`t` certificates (`r = n − 1`) at
`t = 1, 2, 3`.
- Per `t`, certificates for `n ≤ 6t − 2` cost about `12t` table lines. The `decide` check takes
  4 s at `n = 16`. Digits grow with `n`, so `t ≈ 6–8` is probably reachable this way.
- Rains' Theorem 15 for every `t` needs a parametric dual certificate with closed-form Krawtchouk
  and shadow values for all `n`. My estimate is 1500–3000 lines, with low confidence. I have not
  worked out his proof's certificate.

**Line estimates.**
- One more `t` by the current route is 80–150 lines plus tables. The polynomial lemma has
  degree `2t`, and `ring_nf` gets slower with `t`.
- The uniform theorem, given paper proofs of items 1–4 above, is 2500–5000 lines, including
  general Rains.

## 9. All lengths and radii

[`StabCode.degenerate_hamming`](../../../FTQCLean/Stabilizer/Bounds/DegenerateHamming.lean)
proves Nemec–Tansuwannont (18) at **all** lengths and radii, including zero
logical qubits. For a binary stabilizer of distance at least `2t+1` containing
a nonidentity check of weight at most `2t`, the rank form is
`2 V_t(n−2t) ≤ 2^r`. Here subtraction of lengths is truncated at zero.

Puncturing a small check can destroy commutation. The symplectic Hamming
bound used on the complement only needs a weight-count comparison below
the distance, which survives puncturing. This covers `n ≥ 8t−1`.
At shorter lengths, comparing successive shells and using the ordinary
quantum Hamming bound handles every `t ≥ 3` for positive payloads.
The [proof outline](../../new-results/degenerate-hamming.md) gives the endpoint
arguments and the stronger bound for a patch containing several independent
checks. The disjoint-support and shadow-certificate arguments in Section 5
remain independent proofs in their respective ranges.
