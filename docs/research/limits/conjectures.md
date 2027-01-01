# Published conjectures on magic, transversal gates and small codes: status and checks

Collected from about 2,000 arXiv papers (2005–2026) found by keyword queries on the arXiv API
(magic-state distillation, triorthogonal and transversal-gate codes, the Clifford hierarchy,
stabilizer rank and extent, bivariate and generalized bicycle codes, hypergraph products, color
codes, T-count and CNOT-count, syndrome extraction, flags). The LaTeX sources were searched for
"we conjecture", `\begin{conjecture}`, "it is an open question whether" and similar phrases, and
the hits in this area were read. "Lean" means a kernel-checked theorem on the branch
`claude/refute-conjectures-lean`; everything else is numerics or literature, as stated.

Status legend: **refuted (Lean)**, **refuted (literature)**, **proved (literature)**, **open**,
**open, evidence** (our computations support it).

## Refuted here, in Lean

### A. Transversal gates of abelian two-block codes are Clifford
- Source: C. M. Hopkin, V. V. Albert, D. J. Williamson, *Translation-invariant quantum LDPC codes from compactified fracton
  models*, arXiv:2605.19298v1, Section "Transversal gates".
- Quote: "**Conjecture.** Any A2BGA code has transversal gates restricted to the Clifford group."
  Motivated by Fu et al., Theorem 39 (hypergraph-product codes with `d ≥ 3` have only Clifford
  transversal logical gates).
- Status: **refuted (Lean)**, `not_A2BGATransversalCliffordConjecture` in
  `FTQCLean/Codes/Quantum/Transversal/TwoBlockT.lean`. Counterexample: `G = ℤ₁₅`,
  `a = 1 + x⁴ + x⁷ + x⁸ + x¹⁰ + x¹² + x¹³ + x¹⁴` (an m-sequence), `b = 1 + x + ⋯ + x⁷`; the code is
  `[[30, 2, 3]]`, and `T^{⊗15} ⊗ I^{⊗15}` preserves the code space and acts as a logical
  non-Clifford gate (logical `T†` up to phase). The conjecture is refuted with the hypothesis
  `d ≥ 3` added.
- Mechanism: the first-block projection of the `X`-logical candidates lies in `R*(1,4)` and that
  of the `X`-stabilizers in the simplex code, as in the `[[15,1,3]]` Reed–Muller code.
- Second instance, one level up: `not_A2BGATransversalCliffordConjecture_sqrtT` in
  `FTQCLean/Codes/Quantum/Transversal/TwoBlockSqrtT.lean`, a `[[62, 2, 3]]` code on `ℤ₃₁` (`a` the
  m-sequence of `x⁵ + x² + 1`, `b = 1 + ⋯ + x¹⁵`) with transversal `√T^{⊗31} ⊗ I^{⊗31}`.
- Not proved: the general family `ℤ_{2^m-1}`, `a` = m-sequence, `b = 1 + x`, with a transversal
  gate of level `m − 1` on block 1, is checked numerically for `m = 3,…,7` only. The example has check
  weight 16 (10 with `b = 1 + x`); low-weight counterexamples were not searched for.
- Impact: moderate. Their parent-code picture does not control transversal gates of the
  descendants, and abelian two-block (and bivariate bicycle, via `ℤ₁₅ ≅ ℤ₃ × ℤ₅`) codes can carry
  Reed–Muller-type transversal non-Clifford gates.

### B. Distances of covers of bivariate bicycle codes
- Source: B. Symons, A. Rajput, D. E. Browne, *Sequences of bivariate bicycle codes from covering
  graphs*, arXiv:2511.13560v3, Section 4 and abstract.
- Quote: "**Conjecture.** *All* `h`-cover BB codes obey `d ≤ d_h ≤ hd`." The paper proves
  `d_h ≤ hd` for odd `h`, and `d ≤ d_h` for odd `h` with `k_h = k`, and calls its weight-8 codes
  "further empirical evidence that our conjectured bounds hold".
- Status: **refuted (Lean)**, `not_BBCoverConjecture` in
  `FTQCLean/Stabilizer/GroupAlgebra/BivariateBicycle/CoverConjecture.lean`, for codes with `k ≥ 1`. Both inequalities fail
  for `h = 2` with weight-8 checks and `k_h = k`: a `[[48,2,4]]` 2-cover of a `[[24,2,5]]` code
  (`low_counterexample`), and a `[[40,4,7]]` 2-cover of a `[[20,4,3]]` code
  (`high_counterexample`). The covering of Tanner graphs, `k` and all four distances are proved.
- Open part: weight-6 BB codes. Searched without finding a violation:
  - about `6 · 10⁶` random 2- and 4-covers of weight-6 base codes with `ℓm ≤ 18`;
  - every 2- and 3-cover (both orientations, `ℓ' = uℓ` or `m' = tm`) of the codes `[[72,12,6]]`,
    `[[90,8,10]]`, `[[108,8,10]]` and `[[144,12,12]]` of Bravyi et al., every 4-cover with
    `u = t = 2` of `[[72,12,6]]`, and every 2-cover of `[[288,12,18]]`: in all, the lifts of the
    six monomials with the first monomial of `A` and of `B` fixed (`16` per 2-cover family, `81`
    per 3-cover family, `256` for `u = t = 2`).
  The cover distances were bounded above by information-set decoding (200 rounds; up to 2000 for
  the three 2-covers of `[[288,12,18]]` first estimated above `36`, each of which has a logical
  operator of weight `36`). In every cover the decoder found a logical operator of weight at most `h d`, and in none one
  lighter than the base distance `d`. This is evidence, not a proof: information-set decoding
  gives only upper bounds on `d_h`, so a cover with `d_h > h d` among the large covers cannot be
  excluded rigorously, while `d_h < d` would have shown up only if the decoder found the light
  logical operator. The qudit version (their second conjecture) was not checked.
- Impact: moderate for code search. A cover can lose distance even when `k_h = k`, and gain more
  than a factor `h`, so the cover heuristic does not give distance guarantees for even `h`.

### C. The smallest codes with transversal Clifford group come from optimal doubly-even codes
- Source: S. P. Jain et al., *Transversal Clifford and T-gate codes of short length and high
  distance*, arXiv:2408.12752.
- Quote: "**Conjecture.** CSS codes constructed from classically optimal DE codes subsume the
  smallest stabilizer codes with transversal Clifford group for their respective distances."
  Their doubly-even codes are `[[7,1,3]]`, `[[17,1,5]]`, `[[23,1,7]]`, `[[47,1,11]]`, …
- Status: **refuted (Lean), with two cited classical facts**. `DoublyEven41.css` in
  `FTQCLean/Codes/Quantum/Transversal/DoublyEven41.lean` is a self-dual doubly-even CSS `[[41,1,9]]` code
  (`numLogical`, `distance`) on which `H^{⊗41}` and `S^{⊗41}` preserve the code space and act as
  logical `H` and `S`. It is built from an extremal double-circulant `[40,20,8]` code `D` and a
  triple of coordinates covered by no weight-8 word of `D`. The paper's construction punctures
  doubly-even self-dual codes of length `≡ 0 (mod 8)`; at length `40` these have `d ≤ 8`
  (Mallows–Sloane), so it gives `d ≤ 7` at `n = 39`, and its smallest code with `d ≥ 9` is
  `[[47,1,11]]`. Those two facts are cited, not formalized.
- Proved in Lean at `d = 5`, `7` and `9` (`FTQCLean/Codes/Quantum/Transversal/CliffordLength.lean`):
  every self-dual doubly-even CSS code with one logical qubit has `n ≥ 17` if `d ≥ 5`
  (`seventeen_le_card`), `n ≥ 23` if `d ≥ 7` (`twentyThree_le_card`) and `n ≥ 41` if `d ≥ 9`
  (`fortyOne_le_card`). The proof is a linear-programming argument: with `C^⊥ = C ⊕ ⟨1⟩`, the
  MacWilliams identities in coefficient form `∑_w A_w K_k(w) = 2^m (A_k + A_{n-k})` (for `k ≤ 4`
  at `d = 5, 7` and `k ≤ 7` at `d = 9`) have no solution for odd `n` below the bound. At `d = 9`
  the cases `n = 25, 31, 33, 39` also need `A_w ≥ 0`: their unique solution has
  `A_4 = -20, -155/7, -6, -57/7`. Each case is checked by `omega`.
  `FTQCLean/Codes/Quantum/Transversal/CliffordMinimal.lean` combines these with `tri17` and
  `DoublyEven41.css`: the smallest length in the class is exactly `17` at `d ≥ 5`
  (`smallest_length_five`) and exactly `41` at `d ≥ 9` (`smallest_length_nine`). At `d ≥ 7` the
  Golay `[[23,1,7]]` attains `23`, but its self-dual doubly-even CSS form is not packaged in that
  module. So the conjecture holds at `d = 5, 7` and fails at `d = 9`. Not covered: non-CSS codes,
  and gates other than the uniform `H^{⊗n}` and `S^{⊗n}`. We did not find these bounds in the
  literature.
- Follow-up, proved in Lean (`FTQCLean/Codes/Quantum/Transversal/Doubling.lean`,
  `FTQCLean/Codes/Quantum/Transversal/T177.lean`): the doubling map of the paper (Section II,
  Theorem II.1) is proved in general for uniform `T` (`Doubling.isTE_double`): a self-dual
  doubly-even input of distance `d_sd` and a triply-even input of distance `d_te`, with lengths
  summing to `0 (mod 8)`, give a triply-even code of distance `min(d_sd, d_te + 2)`. Applied along
  the chain `[[1,1,1]] → [[15,1,3]] → [[49,1,5]] → [[95,1,7]]` (with Steane, `tri17` and Golay)
  and then with `[[41,1,9]]`, it gives a `[[177,1,9]]` CSS code on which `T^{⊗177}` preserves the
  code space and acts as logical `T` up to a global phase (`TransversalT177.code177`, distance
  exactly `9`). This is smaller than the paper's `[[189,1,9]]` (and its triorthogonal
  `[[185,1,9]]`).
- Distance `11`, proved in Lean: every self-dual doubly-even CSS code with `k = 1` and `d ≥ 11`
  has `n ≥ 47` (`Codes/Quantum/Transversal/CliffordLength11.lean`, `fortySeven_le_card`; the lengths `31`, `39`,
  `41` need `A_4 ≥ 0`), and the quadratic-residue `[[47,1,11]]` code (`QuadraticResidue47.lean`)
  attains it (`smallest_length_eleven`). Doubling it with the `[[177,1,9]]` code gives a
  `[[271,1,11]]` code (`Codes/Quantum/Transversal/T271.lean`, `code271`) on which `T^{⊗271}` acts as logical
  `T† = T^7` up to a global phase; the paper lists `[[283,1,11]]` (triply even) and
  `[[279,1,11]]` (triorthogonal, `T` up to Clifford corrections).
- Distance `13`, proved in Lean: every such code with `d ≥ 13` has `n ≥ 65`
  (`Codes/Quantum/Transversal/CliffordLength13.lean`, `sixtyFive_le_card`, by `linarith`). The exact rational
  linear program is feasible at `n = 65`; we know no `[[65,1,13]]` code of this kind (the
  smallest we know is the quadratic-residue `[[79,1,15]]`).
- Distances `13` and `15` with signed transversal `T`, proved in Lean (`DoublingSigned.lean`:
  `isSTE_double`, signs `a`, `b` on the two copies, condition `8 ∣ ±n_sd + signedWeight 1`). The
  quadratic-residue `[[79,1,15]]` code (`QuadraticResidue79.lean`; distance by cyclic shifts and
  the multipliers by squares, which reduce the search to `y` of weight at most `4` in `38`
  coordinates, about `5` minutes of kernel time) doubled with `[[271,1,11]]` gives `[[429,1,13]]`
  (`Codes/Quantum/Transversal/T429.lean`, `code429`; `T†` on the two copies of the `79`-qubit code, `T`
  elsewhere, acts as logical `T`), and doubled again `[[587,1,15]]` (`code587`). The paper lists
  `[[441,1,13]]`, `[[599,1,15]]` (triply even) and `[[417,1,13]]`, `[[575,1,15]]`
  (triorthogonal, with Clifford corrections): these two codes beat the first column only.
- Not proved: minimality of `177`, `271`, `429`, `587` for transversal `T`; the wider literature
  was not searched.
- Impact: moderate. It shows that the smallest transversal-Clifford codes need not come from
  optimal classical doubly-even codes by puncturing, and gives a code of this kind at `d = 9`
  smaller than any listed in that paper.

## Checked numerically, not formalized

### D. Canonical generators are the minimum-weight stabilizers of BB codes
- Source: H. Sayginel, S. Koutsioumpas, M. Webster, A. Rajput, D. E. Browne, *Fault-tolerant
  logical Clifford gates from code automorphisms*, arXiv:2409.18175, section comparing matrix and
  code automorphisms.
- Quote: "We conjecture that the canonical stabilizer generators form a complete set of
  minimum-weight stabilizers for bivariate bicycle codes, though proving this is an open
  question."
- Our check: a meet-in-the-middle search for all `X`- and `Z`-stabilizers of weight `≤ 6` confirms
  it for all codes of Bravyi et al. up to `[[360,12,≤24]]` (`[[72,12,6]]`, `[[90,8,10]]`,
  `[[108,8,10]]`, `[[144,12,12]]`, `[[288,12,18]]`, `[[360,12,≤24]]`). It fails for small BB codes
  outside that family: the weight-6 `[[18,4,4]]` code (`ℓ = m = 3`, `A = 1 + x + y`,
  `B = 1 + x² + y²`) has 18 `X`-stabilizers of weight 6 but only 9 canonical `X`-checks.
- Status: **open, evidence** for the Bravyi family; false as literally stated for all BB codes,
  but only through small codes the authors probably did not mean. Low impact.

## Settled in the literature

| # | Conjecture (source) | Status |
|---|---|---|
| 4 | Bravyi–Haah, arXiv:1209.2426: "We conjecture that the scaling exponent `γ` cannot be smaller than `1` for any distillation protocol" | refuted (Hastings–Haah, arXiv:1709.03543, `γ ≈ 0.678`; later `γ → 0` and constant overhead) |
| 5 | Zeng–Chen–Chuang (2008): every gate of the Clifford hierarchy is generalized semi-Clifford | refuted, arXiv:2609.11903; third level proved by Beigi–Shor, arXiv:0810.5108 |
| 6 | Zeng–Chen–Chuang: all third-level gates are semi-Clifford | refuted by Gottesman–Mochon (7 qubits), see arXiv:2006.14040 |
| 7 | Yu–Lai–Oh, arXiv:1005.4758: the strengthened quantum Hamming bound holds for impure codes | proved, arXiv:2610.30088 |
| 8 | LU = LC for graph states | refuted (27 qubits, Ji et al.); minimality of 27 proved, arXiv:2603.25219 |
| 9 | Codes with Clifford stabilizers exceed the stabilizer level by one level of the hierarchy (stated in arXiv:2611.25025) | refuted in that paper |
| 10 | Mehraban–Tamasbi quantitative stabilizer-extent conjecture | proved, arXiv:2610.06819 |
| 11 | Bravyi–Hastings (2014) codes with transversal CCZ (large alphabet) | resolved, arXiv:2510.06798 |

## Open

| # | Conjecture (source, location) | Smallest computer-checkable case | Judgement |
|---|---|---|---|
| 12 | Impure distance-3 codes: "Any impure `[[n,k,3]]` stabilizer code satisfies `log₂(3(n−2)+1) ≤ (n−1)−k`." (arXiv:2302.01527, Conjecture boundconj) | an impure `[[8,3,3]]`, or impure `[[13,7,3]]`…`[[21,15,3]]`, `[[24,17,3]]` would refute it | promising target; small cases searchable by SAT |
| 14 | Anderson et al., arXiv:1409.8320, Conclusion: for multi-qubit diagonal transversal gates, logical gates of a code lie in one level of the hierarchy | 3-qubit logical gates on small CSS codes | plausible; not checked |
| 15 | Anderson Conjecture D.1 (quoted in arXiv:2410.11818): every permutation in `C₃` is a product of commuting Toffolis up to Clifford permutations | 7 qubits (≤ 6 done, arXiv:2510.04993) | open, hard |
| 16 | arXiv:2610.06402: for `n = 4`, the hierarchy is generalized semi-Clifford (conjecture in abstract) | `n = 4`, `k = 4` | open |
| 17 | Two-qubit hierarchy classification (arXiv:2501.07939, Conjecture) | levels 4–5 on two qubits, numerically | open |
| 18 | Weight-4 codes obey `d = O(√n)` (arXiv:2601.19848, Section 6) | asymptotic only | no finite check |
| 19 | CNOT counts: `M` and its embedding in a larger `GL(n,2)` have the same CNOT distance (arXiv:2503.01467, Conjecture `no_shortcuts`); permutation of `p` cycles at distance `3(n−p)` (Bataille, arXiv:2009.13247; checked `n ≤ 8`) | `n = 9` permutations by BFS: `|GL(9,2)|` too large for plain BFS | open |
| 20 | `2n` `T` gates are necessary for an informationally complete `t`-doped POVM (arXiv:2510.00157, conjecture `conj:2n`) | `n = 1, 2` exhaustive | open |
| 21 | An explicit syndrome-extraction circuit of the gross code has circuit distance 11 (arXiv:2603.05481, abstract) | the circuit itself; needs a circuit-level distance computation | open; checkable with a SAT or MIP distance computation |
| 22 | Directional codes have distance exactly `d` (arXiv:2507.19430, Section 3) | `d = 16` | open, verified `d ≤ 12` |
| 23 | Smallest `ℓ` with `U_ℓ^β` in level `t` is `2^t − 1` (arXiv:2502.01864, "we believe") | `t = 6` | open |
| 24 | Stabilizer rank `χ(|T⟩^{⊗6}) = 7` (stated in arXiv:2106.07740) | lower bound hard | open |
| 25 | Second conjecture of arXiv:2605.19298: energy barriers of compactified codes are limited by the parent | — | not checked |

## Ideas that failed or were not pursued

- Weight-6 counterexamples to Conjecture 2: none in the random search above.
- Conjecture 3 on the BB family: no counterexample up to `n = 360`.
