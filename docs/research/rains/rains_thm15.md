# Rains' length bound for codes with K > 1 (quant-ph/9611001, Theorem 15): where is the proof?

Date: 2026-12-25.

**Short answer.** For impure codes, I found no written proof of Theorem 15 in any source I could read. Rains conjectured the impure case in v1 of his paper. In v2 he asserted it, with the proof deferred to his "[6]", then a manuscript in preparation. Every later paper I read cites Theorem 15 without proof:
- Huber–Grassl;
- Zhang–Chen;
- Grishin–Zabokritskiy.

Three sources might contain a proof, and I could not read any of them:
- [6] as published, Rains, "Shadow bounds for self-dual codes", IEEE Trans. Inf. Theory 44 (1998) 134–139;
- the journal version of the paper itself, IEEE TIT 45 (1999) 2361–2366;
- Nebe–Rains–Sloane, *Self-Dual Codes and Invariant Theory*, Theorem 13.4.1.

The natural reduction to Theorem 14 does need purity (§2, checked on Shor's code). For impure general codes, the shadow linear program does prove the bound for each `t ≤ 7`, by exact certificates (§3). The general case is open as far as this note goes.

## 1. The statement and its history

* **v2** (arXiv:quant-ph/9611001v2, 19 Feb 1997), read in the PDF:
  - Theorem 15: "If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 for l < 5, and d ≤ 2m + 2 for l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a ((6m − 1, 1, 2m + 1)) (in particular, K = 2). In particular, any quantum code of length n can correct at most ⌊(n+1)/6⌋ errors."
  - It is introduced by "Also from [6], we get the following:". No proof follows.
  - Theorem 14, the pure `K = 1` case, says: "The proof is outside the scope of this paper; see [6] for more details. (It should be noted that the version in [6] is stated in terms of additive codes; however, the proof makes no assumptions of integrality, so carries over directly.)"
  - The arXiv comment on v2 reads: "Updated 2/19/97 to reflect strengthening of the n/6 bound to impure codes".
  - v2's reference [6] is "E. M. Rains, Shadow bounds for self-dual codes, manuscript in preparation".
* **v1** (Nov 1996), read in the arXiv HTML, as reported by a fetch agent:
  - Corollary 15: "If a pure ((6m+l,K,d)) exists, with 0≤l≤5, then" `d ≤ 2m+2` (`l < 5`), `d ≤ 2m+3` (`l = 5`).
  - Its proof: "If a pure ((6m+l,K,d)) exists, then so does a ((6m+l,1,d))."
  - After it: "it seems likely that this corollary holds for impure codes as well."
  - Its §1 sets the convention: "a ((n,1,d)) must be pure".
  - So v1 proves a weaker bound, and only for pure codes.
* **Later citations**, read through fetch agents:
  - **Huber–Grassl**, arXiv:1907.07733 §10, eq. (53): "the minimum distance of codes ((n,K,d))_2 with K>1 is bounded by" `2⌊(n+1)/6⌋+1`, or `+2` if `n ≡ 4 (mod 6)`, "(cf. Theorem 15 in Ref. [56] and Theorem 13.4.1 in Ref. [57])". There is no proof and no mention of purity. Their eq. (52) for `K = 1` says "pure".
  - **Zhang–Chen**, arXiv:2606.15558: "The Rains shadow bound gives n≥6t−1 for every nontrivial binary code correcting t errors". This is cited, not proved, and their Theorem 1 claims to hold "without assuming either nondegeneracy or additivity".
  - **Grishin–Zabokritskiy**, arXiv:2610.30088 §2.4: "Rains's length bound for binary codes [16, Theorem 15] shows that every binary code satisfies it". This is applied to arbitrary exact codes, without proof.

  Not read: Nebe–Rains–Sloane (the host neilsloane.com is not reachable from this session), and the two IEEE papers (paywalled).

## 2. The Bell-pair reduction needs purity

Let `C` be an `((n, 2, d))` code with orthonormal basis `c₀, c₁`. Let `Ψ = (|0⟩|c₀⟩ + |1⟩|c₁⟩)/√2` on `n + 1` qubits. For `E' = P ⊗ E`, with `M_E = (⟨c_a|E|c_b⟩)_{ab}`:

`⟨Ψ|P⊗E|Ψ⟩ = tr(P M_E)/2`.

Pauli completeness gives `Σ_P |tr(P M)/2|² = tr(M†M)/2`. With the normalization `A_0 = B_0 = 1`, the weight enumerators therefore satisfy

    A_Ψ(x, y) = x · A_C(x, y) + y · (B_C(x, y) − A_C(x, y)).

The `P = I` part gives `A_C`, and `P ≠ I` gives `B_C − A_C` one weight higher.

- If `C` has distance `d`, then `B_j = A_j` for `j < d`, so `A_{Ψ,w} = A_{C,w}` for `w ≤ d`.
- **So `Ψ` is a pure `((n+1, 1, d+1))` iff `C` is pure** (`A_{C,w} = 0` for `0 < w < d`).
- For a pure `C`, Theorem 14 at length `n + 1 = 6m + l` gives `d + 1 ≤ 2m + 2` (or `2m + 3` for `l = 5`). That is exactly Theorem 15. **For pure codes, Theorem 15 follows from Theorem 14.** The impure case is genuinely additional.

Check on an impure code (`qhb/bell_reduction_shor.py`, exact). For Shor's `((9, 2, 3))`:
- `A_C = (1,0,9,0,27,0,75,0,144,0)`;
- `B_C = (1,0,9,39,27,207,75,333,144,189)`;
- `A_Ψ = (1,0,9,0,66,0,282,0,477,0,189)`, which equals `x A_C + y(B_C − A_C)`.

`A_{Ψ,2} = 9 ≠ 0`, so `Ψ` is not pure, and Theorem 14 does not apply.

**On "distance in the `K = 1` sense".** A one-dimensional code satisfies the Knill–Laflamme condition for every error, so for `K = 1` the only meaningful notion of distance is purity. Rains adopts it by convention, and Theorem 14 uses it. The reduction therefore does not work for impure codes without a new argument. Such an argument would be a version of Theorem 14 for states whose low-weight part has the special form `A_{Ψ,w} = A_{C,w}` with `A_C = B_C` below `d`.

## 3. What the shadow linear program gives for impure general codes

The library's linear program uses only constraints valid for every code, impure and nonadditive included (`QCode.not_distGE_of_shadowLP_le`):
- MacWilliams;
- `0 ≤ A_j ≤ B_j`;
- `A_j = B_j` for `j < d`;
- shadow coefficients `≥ 0` (`QCode.shadowCoeff_nonneg`, `shadow_macWilliams`).

What has been proved with it:
* **General codes** (`QCode`), with `K ≥ 2`:
  - `QCode.not_distGE_three_of_card_le_four` (`t = 1`);
  - `QCode.not_distGE_five_of_card_le_ten` (`t = 2`);
  - `QCode.not_distGE_seven_of_card_le_sixteen` (`t = 3`).

  So Theorem 15 holds for impure general codes for `t ≤ 3`, in Lean.
* **Stabilizer codes**: `StabCode.rains_odd` and `rains_even` cover `t ≤ 7`, by exact certificates (`FTQCLean/Stabilizer/Bounds/RainsSmall.lean`). The certificates `(wB, wS)` are inputs to the same weight function `StabCode.shadowLPWeight` that `QCode.not_distGE_of_shadowLP_le` uses. So they prove the general-code statement for `t ≤ 7` as they stand. The only extra step is the lengthening `((n, K, d)) → ((n+1, K, d))` by adding a qubit in `|0⟩`, which preserves `K` and the distance. Certificates were also found for `t = 8`, but not elaborated.
* **No formula in `t`** for the certificates is known here. A family valid for all `t` would prove Theorem 15 for all codes, and would be the natural way to settle the gap.


**Update (Lean, `FTQCLean/Quantum/Code/Rains/General.lean`).** Theorem 15 is now proved for every
qubit code, impure and nonadditive included, for `1 ≤ t ≤ 9`: `QCode.six_mul_sub_one_le_card`.
For `t = 8, 9` the certificates at `6t − 2` are the exact Farkas certificates of
`qhb/rains_certs` (branch `claude/matching-growth-lean`).
The certificates at the critical length `6t − 2` are transported to the shorter lengths
`6t − 7, …, 6t − 3` by the lengthening identities `A' = A (x+y)^m`, `B' = B (x+y)^m`,
`S' = S (2y)^m`, that is, `wB'_l = 2^m ∑_k C(m,k) wB_{l+k}` and `wS'_l = 4^m wS_{l+m}`
(checked exactly in `qhb/rains_lift.py`, and by `decide +kernel` in Lean). Lengths below
`6t − 7` follow from `t − 1`. Build times: `RainsGeneral` (t ≤ 7) about 2.4 min, `Quantum/Code/Rains/GeneralEight.lean` 1.5 min, `Quantum/Code/Rains/GeneralNine.lean` 2.3 min.

**Update (paper, every `t`).** Proved for every `t`: the odd-distance part (no
`((n, K ≥ 2, 2t+1))` code for `n ≤ 6t−2`), refereed (`referee_rains_thm15.md`), and the
even-distance part (no `((n, K ≥ 2, 2t+2))` code for `n ≤ 6t+3`), `rains_thm15_proof.md` §9,
refereed (`referee_rains_even.md`). Hence the full length bound of Theorem 15 and its `⌊(n+1)/6⌋` corollary, for every
qubit code with `K ≥ 2`, impure and nonadditive included. Not covered: the "Moreover" statement
(`K ≥ 3` excluded at `n = 6t−1` numerically for `t ≤ 4`, §10).

**Update (Lean, every `t`).** In Lean, for every `t` and every qubit code with `K ≥ 2`: the odd-distance part,
`QCode.six_mul_sub_one_le_card_of_distGE` (`FTQCLean/Quantum/Code/Rains/Final.lean`, one closed-form
certificate at length `6t − 2`), its corollary `QCode.le_card_add_one_div_six_of_distGE`
(`t ≤ ⌊(n+1)/6⌋`), and the even-distance part, `QCode.six_mul_add_four_le_card_of_distGE_even`
(`FTQCLean/Quantum/Code/Rains/EvenFinal.lean`). The "Moreover" statement is proved only in part:
`QCode.not_distGE_of_card_eq_six_mul_sub_one` (`Quantum/Code/Rains/Moreover.lean`) excludes `K ≥ 3` at
`n = 6t − 1` for every `t` (`Quantum/Code/Rains/MoreoverAll.lean`; first for `t ≤ 7` by kernel certificates); that the code is the even subcode of a `((6t−1, 1, 2t+1))` is not proved.

## 4. Consequences

* **Zhang–Chen Theorem 1, and our proof** (`qhb_crude_route.md`):
  - For `n ≥ 6t − 1` both are complete without Theorem 15.
  - For `n < 6t − 1`, both use Theorem 15 to say that no code with `K ≥ 2` exists.
  - This use cannot be avoided cheaply. The Singleton bound gives only `n ≥ 4t + 1`. At `n ≈ 5t`, `V_t(n) > 2^{n−1}`, so the Hamming bound itself would fail for a `K = 2` code. And (★) fails at `n = 6t − 2` (for example `t = 1, s = 2`).
* **What is unconditional:**
  - the quantum Hamming bound for every `((n, K ≥ 2, d))` qubit code, every `n` and `d`, in Lean
    (`QCode.hamming_bound_qubit`, `FTQCLean/Quantum/Code/HammingBound/Every.lean`);
  - for pure codes, the classical counting argument anyway.
* **What rests on an unverified citation:** nothing; the length bound of Theorem 15 is proved in
  Lean for every `t` (see the update in §3).

## 5. To close the gap

1. **Read the candidate sources.** Rains, IEEE TIT 44 (1998) 134–139 (does it treat impure additive codes with `k > 0`, and how?), the journal version IEEE TIT 45 (1999), and Nebe–Rains–Sloane Theorem 13.4.1. This needs library access; neilsloane.com is blocked here.
2. **Find the certificate family.** Find closed-form shadow-LP certificates for `((6t − 2, 2, 2t + 1))` for all `t`. The exact certificates for `t ≤ 8` are the data to fit.
3. **Extend Theorem 14 directly.** Prove Theorem 14 for states of the Bell form of §2: an impurity profile `A_{Ψ,w} = A_{C,w}` for `w ≤ d`, where `C` has `A = B` below `d`.

See `docs/paper-gaps/rains99_thm15_impure.tex`.
