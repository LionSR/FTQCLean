# Rains, quant-ph/9611001 (IEEE TIT 45 (1999)), Theorem 15: the impure case has no written proof

**The statement.** Theorem 15 of v2: "If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and d ≤ 2m + 2 for l = 5". Equivalently, `n ≥ 6t − 1` for `d = 2t + 1`.

**What the paper gives.** It is introduced only by "Also from [6], we get the following:", and no proof follows. [6] is "Shadow bounds for self-dual codes, manuscript in preparation", later IEEE TIT 44 (1998). Its title concerns self-dual codes, and per Theorem 14 it "is stated in terms of additive codes".

**The history.**
- v1 proved only a weaker bound for pure codes (Corollary 15, `d ≤ 2m + 2` at length `6m + l`) and wrote: "it seems likely that this corollary holds for impure codes as well."
- The arXiv comment on v2 says: "Updated 2/19/97 to reflect strengthening of the n/6 bound to impure codes".

**Why it is a gap.** The reduction from Theorem 14 encodes half of a Bell pair: `Ψ = (|0⟩|c₀⟩ + |1⟩|c₁⟩)/√2`. Its enumerator is `A_Ψ = x A_C + y(B_C − A_C)`, so `Ψ` is pure iff `C` is. For Shor's `((9,2,3))`, `A_{Ψ,2} = 9`. Theorem 14 requires purity. The impure case therefore needs an argument that is not in the paper. "No assumptions of integrality" addresses nonadditivity, not impurity.

**Who relies on it.**
- Huber–Grassl (arXiv:1907.07733, eq. (53)), which also cites Nebe–Rains–Sloane Theorem 13.4.1;
- Zhang–Chen (arXiv:2606.15558, the reduction to `n₀ = 6t − 1`);
- Grishin–Zabokritskiy (arXiv:2610.30088, §2.4);
- this library's route to the quantum Hamming bound.

**Status.** For impure general codes, the shadow linear program proves the bound for `t ≤ 7`:
- in Lean for `t ≤ 3` (`QCode.not_distGE_{three,five,seven}_of_card_le_*`);
- for `t ≤ 7`, by the certificates of `StabCode.rains_odd`, which are general-code certificates.

Not checked: whether [6] as published, the IEEE 1999 version or Nebe–Rains–Sloane contains a proof of the impure case. See `docs/research/rains/rains_thm15.md`.

**Lean.** `QCode.six_mul_sub_one_le_card` (`FTQCLean/Quantum/Code/Rains/General.lean`) proves the
bound for every qubit code with `K ≥ 2` and `1 ≤ t ≤ 9`.

**Update (paper, every `t`).** Proved for every `t`: the odd-distance part (no
`((n, K ≥ 2, 2t+1))` code for `n ≤ 6t−2`), refereed (`referee_rains_thm15.md`), and the
even-distance part (no `((n, K ≥ 2, 2t+2))` code for `n ≤ 6t+3`), `rains_thm15_proof.md` §9,
refereed (`referee_rains_even.md`). Hence the full length bound of Theorem 15 and its `⌊(n+1)/6⌋` corollary, for every
qubit code with `K ≥ 2`, impure and nonadditive included. Not covered: the "Moreover" statement
(`K ≥ 3` excluded at `n = 6t−1` numerically for `t ≤ 4`, §10).

**Update (Lean, every `t` — Theorems 14 & 15 and "Moreover" complete).** In Lean, for every `t`
and every qubit code (impure and nonadditive included):
- **Theorem 15 length bounds (`K ≥ 2`):** odd distance `QCode.six_mul_sub_one_le_card_of_distGE`
  (`FTQCLean/Quantum/Code/Rains/Final.lean`), `QCode.le_card_add_one_div_six_of_distGE`
  (`t ≤ ⌊(n+1)/6⌋`), and even distance `QCode.six_mul_add_four_le_card_of_distGE_even`
  (`FTQCLean/Quantum/Code/Rains/EvenFinal.lean`).
- **Theorem 15 "Moreover" for every `m ≥ 1`:** via the formal power-series change of variables
  `φ(X) = 8X(1 − X)/(1 + X)²` (`FTQCLean/Quantum/Code/Rains/EvenSubcode.lean`), every
  `((6m − 1, K ≥ 2, 2m + 1))` code (impure and nonadditive included) has `K = 2`
  (`QCode.finrank_eq_two_of_card_eq_six_mul_sub_one`), is pure and even with `Sh_j = B_j`
  (`QCode.isPure_and_even_of_card_eq_six_mul_sub_one`, `QCode.isPure_of_card_eq_six_mul_sub_one`,
  `QCode.weightCoeff_eq_zero_of_odd_of_card_eq_six_mul_sub_one`,
  `QCode.shadowCoeff_eq_dualWeightCoeff_of_card_eq_six_mul_sub_one`), has `B_j = A_j` for all even
  `j` (`QCode.dualWeightCoeff_eq_weightCoeff_of_even_of_card_eq_six_mul_sub_one` in
  `FTQCLean/Quantum/Code/AME/RainsBellCorrespondence.lean`), and has unique extremal enumerators
  (`QCode.enumerators_eq_of_card_eq_six_mul_sub_one`). For every `[[6m − 1, k ≥ 1, 2m + 1]]`
  stabilizer code, `StabCode.exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one` and its
  converse `StabCode.distGE_iff_exists_selfDual_evenSubcode_of_card_eq_six_mul_sub_one`
  (`FTQCLean/Quantum/Code/Rains/TheoremFourteen.lean`) give the exact `↔` characterization as the
  even-weight subcode of a self-dual `[[6m − 1, 0, 2m + 1]]` stabilizer code (preserving all Pauli
  phases); for nonadditive codes "even subcode" has no standard operator-level definition beyond
  the proved enumerator/purity/evenness/uniqueness statements and the Bell-pair equivalence below.
- **Theorem 14 & Bell-pair correspondence:** `FTQCLean/Quantum/Code/Rains/TheoremFourteen.lean`
  proves Theorem 14 for all `m ≥ 0`, `0 ≤ l ≤ 5` (`QCode.rains_theorem_fourteen`,
  `StabCode.rains_theorem_fourteen`), Type II evenness and enumerator uniqueness for pure
  `((6m, 1, 2m + 2))` codes (`QCode.even_and_shadow_eq_of_isPure_six_mul`,
  `QCode.enumerators_eq_of_isPure_six_mul`), and enumerator uniqueness for pure
  `((6m + 5, 1, 2m + 3))` codes (`QCode.enumerators_eq_of_isPure_six_mul_add_five`).
  `FTQCLean/Quantum/Code/AME/RainsBellCorrespondence.lean` proves the exact Bell-pair `↔` equivalence
  between extremal `((6m − 1, K ≥ 2, 2m + 1))` and pure Type II `((6m, 1, 2m + 2))` codes for
  every `m ≥ 1` (both general nonadditive `QCode.exists_six_mul_sub_one_iff_exists_pure_six_mul`
  and stabilizer `StabCode.exists_six_mul_sub_one_iff_exists_selfDual_six_mul`, plus odd-weight
  nontrivial logicals `StabCode.odd_weight_of_mem_dual_notMem_hat_of_card_eq_six_mul_sub_one`).
