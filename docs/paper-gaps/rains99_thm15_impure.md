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

Not checked: whether [6] as published, the IEEE 1999 version or Nebe–Rains–Sloane contains a proof of the impure case. See `docs/research/rains_thm15.md`.

**Lean.** `QCode.six_mul_sub_one_le_card` (`FTQCLean/Quantum/Code/RainsGeneral.lean`) proves the
bound for every qubit code with `K ≥ 2` and `1 ≤ t ≤ 9`.

**Update (paper, every `t`).** Proved for every `t`: the odd-distance part (no
`((n, K ≥ 2, 2t+1))` code for `n ≤ 6t−2`), refereed (`referee_rains_thm15.md`), and the
even-distance part (no `((n, K ≥ 2, 2t+2))` code for `n ≤ 6t+3`), `rains_thm15_proof.md` §9,
refereed (`referee_rains_even.md`). Hence the full length bound of Theorem 15 and its `⌊(n+1)/6⌋` corollary, for every
qubit code with `K ≥ 2`, impure and nonadditive included. Not covered: the "Moreover" statement
(`K ≥ 3` excluded at `n = 6t−1` numerically for `t ≤ 4`, §10).

**Update (Lean, every `t`).** In Lean, for every `t` and every qubit code with `K ≥ 2`: the odd-distance part,
`QCode.six_mul_sub_one_le_card_of_distGE` (`FTQCLean/Quantum/Code/RainsFinal.lean`, one closed-form
certificate at length `6t − 2`), its corollary `QCode.le_card_add_one_div_six_of_distGE`
(`t ≤ ⌊(n+1)/6⌋`), and the even-distance part, `QCode.six_mul_add_four_le_card_of_distGE_even`
(`FTQCLean/Quantum/Code/RainsEvenFinal.lean`). The "Moreover" statement is proved only in part:
`QCode.not_distGE_of_card_eq_six_mul_sub_one` (`RainsMoreover.lean`) excludes `K ≥ 3` at
`n = 6t − 1` for every `t` (`RainsMoreoverAll.lean`; first for `t ≤ 7` by kernel certificates); that the code is the even subcode of a `((6t−1, 1, 2t+1))` is not proved.
