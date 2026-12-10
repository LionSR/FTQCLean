# Coverage ledger: constant-overhead fault tolerance from hypergraph-product codes

Tracking issue: LionSR/FTQCLean#201. Statuses: **done**, **restricted** (a narrower or
differently phrased Lean statement exists; the restriction is named), **open**, **excluded**
(reason given).

## Gallager, *Low-Density Parity-Check Codes* (1963), Chapter 2

| Item | Status | Lean |
|---|---|---|
| The ensemble: `c` column-permuted copies of the block matrix of `r`-ones rows | **done** | `Gallager.checkMatrix` (`FTQCLean/Classical/LDPC/GallagerCode.lean`); row weight `r` (`hammingNorm_row`), column weight `c` (`hammingNorm_col`), dimension `≥ n - c b` (`finrank_ker_add`) |
| Codewords: the support meets each block of each layer evenly | **done** | `Gallager.checkMatrix_mulVec_eq_zero_iff`, `Gallager.BlockEven` |
| All images of a set under a uniform permutation are equally likely | **done** | `Gallager.card_filter_map_mul_choose` (`FTQCLean/Classical/LDPC/Gallager.lean`) |
| Minimum-distance bound by the first moment | **restricted** | `Gallager.exists_noSmallSupport`, `Gallager.exists_ldpc_code`: for `c ≥ 4`, `16 D⁷ r⁴ ≤ n`, some code of the ensemble has distance `> D`, i.e. distance of order `n^{1/7}`. Gallager's bound is linear in `n`; the polynomial bound is enough for the superlogarithmic distance of `GoodLDPCFamily` |

## Hypergraph-product family and `GoodLDPCFamily`

| Item | Status | Lean |
|---|---|---|
| HGP of Gallager codes: constant rate, distance of order `n^{1/14}` or better | **open** | ingredients: `CSSCode.min_minDist_le_distance_hgp`, `finrank_mul_add_rank_hgpHX` |
| Instance of `GoodLDPCFamily` (constant-overhead theorem without a hypothesis on the family) | **open** | |
| Small-set-flip decoding (Leverrier–Tillich–Zémor, arXiv:1504.00822) | **open** | |
| Single-shot decoding with noisy syndromes (Fawzi–Grospellier–Leverrier, arXiv:1808.03821) | **open** | |
