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
| Minimum-distance bound by the first moment | **done** | Polynomial: `Gallager.exists_noSmallSupport`, `Gallager.exists_ldpc_code` (`c ≥ 4`, distance of order `n^{1/7}`). Linear: `Gallager.exists_flipDecodable_linear` (`c ≥ 8`, distance `> A` for `4·36^r r² A ≤ n`), via expansion instead of the first moment of codewords |

## Sipser–Spielman, *Expander codes* (1996)

| Item | Status | Lean |
|---|---|---|
| Unique-neighbour count `2|N(S)| ≤ |U(S)| + Σ deg`; an `(A, c)`-expander gives `|U(S)| > c|S|/2` | **done** | `FlipDecoder.two_mul_card_nbhd_le`, `FlipDecoder.card_uniq` (`FTQCLean/Classical/LDPC/FlipDecoder.lean`) |
| Expander codes have distance `> A` | **done** | `FlipDecoder.lt_hammingNorm_of_mulVec_eq_zero` |
| Flip decoder: each round lowers the syndrome weight; it stops | **done** | `FlipDecoder.hammingNorm_add_col`, `hammingNorm_step_lt`, `exists_terminal` |
| Theorem 10: the flip decoder corrects every error of weight `≤ A/2` | **done** | `FlipDecoder.flip_corrects`, `flip_decodes`, with expansion as a hypothesis (`FlipDecoder.Expands`, `|N(S)| > 3c|S|/4`) |
| Random LDPC codes expand (vertex expansion of the bits) | **done** | Polynomial range: `Gallager.exists_expanding`. Linear range: `Gallager.exists_expanding_linear` (`FTQCLean/Classical/LDPC/GallagerLinear.lean`), `K s = (c-2)s`, `4·36^r r² A ≤ n`. Both from the union bound `Gallager.two_mul_card_badL_lt_of` over check sets `M ⊇ N(S)` with Vandermonde's inequality `Gallager.prod_choose_le` |
| Random LDPC codes expand on the checks, and on both sides at once | **done** | Polynomial range: `Gallager.exists_expandingT`, `Gallager.exists_expanding_both`. Linear range: `Gallager.exists_expanding_linear` (`L t = (r-2)t`), from `Gallager.two_mul_card_badR_lt_of` |
| Flip-decodable codes exist | **done** | `Gallager.exists_flipDecodable`: `8 ≤ c ≤ r`, row weight `r`, column weight `c`, rate `≥ 1 - c/r`, distance `> A`, and the flip decoder corrects every error of weight `≤ A/2` |
| Flip-decodable codes with linear radius | **done** | `Gallager.exists_flipDecodable_linear`: `8 ≤ c ≤ r`, `4·36^r r² A ≤ n`, distance `> A`, flip decoder corrects every error of weight `≤ A/2` |

## Hypergraph-product family and `GoodLDPCFamily`

| Item | Status | Lean |
|---|---|---|
| Removing redundant checks (same code, `ker Hᵀ = 0`, no heavier rows or columns) | **done** | `LDPC.exists_independent_rows` (`FTQCLean/Classical/LDPC/FullRank.lean`) |
| HGP of Gallager codes: `≥ (n - c b)²` logical qubits on `n² + m²` qubits (`m ≤ c b`), weights `≤ r + c`, `X`/`Z` distance `> D` | **done** | `HGPGallager.exists_hgp_gallager` (`FTQCLean/Stabilizer/HGPGallager.lean`), from `CSSCode.numLogical_hgp`, `CSSCode.min_minDist_le_xDistance_hgp`, `min_minDist_le_zDistance_hgp` |
| Instance of `GoodLDPCFamily` (constant-overhead theorem without a hypothesis on the family) | **done** | `ConstantOverhead.GallagerHGP.gallagerFamilyX`, `gallagerFamilyZ` (rate `≥ 1/5`, check weight `≤ 12`, `Δ = 132`, distance `m + 2 ≥ c_d N^{1/14}`), `gallager_constant_overhead` (overhead `≤ 10 κ`, below `p < (2 e · 132)⁻²`) (`FTQCLean/FT/ConstantOverheadGallager.lean`). The previous instantiation route, `ClassicalExpanderFamily`, assumes a classical family with linear distance and constructs none |
| Small-set-flip decoder; Lemma 10 (correct decoding from the existence of good small flips) | **done** | `SmallSetFlip.Step` (ratio-maximizing flip inside one generator), `SmallSetFlip.exists_terminal`, `SmallSetFlip.corrects`, `SmallSetFlip.decodes` (`FTQCLean/Classical/LDPC/SmallSetFlip.lean`): if every vector of weight `< W` with nonzero syndrome has a small flip with `|f| ≤ β Δ`, and `(1 + β D)|e| < W`, every stopped run corrects `e` up to `S` |
| LTZ Lemmas 7–8 (good small flips for reduced errors) | **done (new proof)** | `HGPSSF.exists_flip_local`, `HGPSSF.exists_good_flip` (`FTQCLean/Stabilizer/HGPSmallSetFlip.lean`): under unique-neighbour expansion of `H` and `Hᵀ` below `W` (`UniqA`, `UniqB`), every vector of weight `< W` with nonzero syndrome has a flip inside one generator with `|f| ≤ Δ` (ratio `β = 1`, better than the published `1/3`). Self-contained proof: grid of unique neighbours `U_A × U_B`, three local cases, and reduction modulo generators for the full-grid case. The published proof has unchecked steps in Lemma 7's mixed case and Lemma 8 case 4 |
| LTZ Theorem 2 (small-set-flip decodes `hgp H H`) | **done** | `HGPSSF.hyp`, `HGPSSF.decodes`: errors with `(1 + D)|e| < W` are corrected up to a `Z`-stabilizer, given `ZDistGE W` and degrees `≤ D` |
| Small-set-flip on HGP of random Gallager codes | **done** | `HGPSSF.uniqA_of_expansion` (bit degree `c ≥ 14` and `(c-2)|S|`-expansion give unique-neighbour expansion), `HGPSSF.lt_hammingNorm_of_uniqA`, `HGPSSF.exists_hgp_ssf` (`FTQCLean/Stabilizer/HGPGallagerSSF.lean`): for `14 ≤ c ≤ r`, `4(2cA²r)^c ≤ n`, `4(rA)^r ≤ n`, some Gallager `H` has `ZDistGE (A+1)` for `hgp H H`, and small-set-flip corrects every `X`-error with `(1+r)|e| ≤ A`. The error radius is polynomial `n^{1/r}`, not linear: linear-radius expansion needs the linear-size ensemble estimate |
| Linear-size expansion of the Gallager ensemble (both sides) | **done** | `Gallager.choose_mul_pow_le` (`C(m,k) k^k ≤ (3m)^k`), `Gallager.two_pow_mul_expansion_linear_le`, `Gallager.two_pow_mul_expansionT_linear_le`, `Gallager.exists_expanding_linear` (`FTQCLean/Classical/LDPC/GallagerLinear.lean`): for `4 ≤ c ≤ r`, `4·36^r r² A ≤ n`, sets of at most `A` bits have `> (c-2)|S|` checks and sets of at most `A` checks read `> (r-2)|T|` bits |
| LTZ main theorem: quantum expander codes with linear-weight (in `n`, i.e. `√N`) small-set-flip decoding | **done** | `HGPSSF.exists_hgp_ssf_linear`: for `14 ≤ c ≤ r`, `4·36^r r² A ≤ n = b r`, some Gallager `H` gives `hgp H H` with at least `(n - cb)²` logical qubits, `X`/`Z`-distance `> A`, and small-set-flip correcting every `X`-error with `(1+r)|e| ≤ A` |
| Noisy-syndrome small-set-flip decoder (FGL Algorithm 2) and its residual bound | **done** | `SingleShot.Step` (flips `F` inside one generator with `\|F\| ≤ K\|σF\|` and syndrome drop `≥ \|σF\|/2`), `SingleShot.exists_terminal`, `SingleShot.claim`, `SingleShot.round`, `SingleShot.round_preserves` (`FTQCLean/Classical/LDPC/SingleShot.lean`): under the hypothesis `Key` (good flips inside reduced vectors with `4\|σF\| + 5\|σ(x+F)\| ≤ 5\|σx\|`), every stopped run leaves a residual within `20 K \|D\|` of `S`, and the bound is preserved from round to round |
| FGL Lemma 18 (good flips inside reduced errors, `hgp H H`) | **done (new proof)** | `HGPSSF.key40` (`FTQCLean/Stabilizer/HGPSingleShot.lean`): under `39/40`-unique-neighbour expansion of `H` and `Hᵀ` (`UniqA40`, `UniqB40`), `Key` holds with `K = 5`. The flip is the part `P₀ ∪ Q₀` of the reduced vector on the grid of unique neighbours; reducedness gives `2(p+q) ≤ \|Γ(a)\|+\|Γ(b)\|`, hence `8pq ≤ 3(p\|Γ(a)\| + q\|Γ(b)\|)` (`eight_mul_le`) |
| FGL Theorem 17, adversarial form (single-shot decoding of `hgp H H`) | **done** | `HGPSSF.round` (residual within `100\|D\|` of a `Z`-stabilizer when `\|e\| + 10\|σ\| < W`), `HGPSSF.round_preserves` (residual `≤ 100 B` is preserved over rounds with syndrome errors `≤ B` and new errors `≤ B'`) |
| Single-shot decoding on HGP of linear-size random Gallager codes | **done** | `HGPSSF.uniqA40_of_expansion` (`c ≥ 121`), `HGPSSF.exists_hgp_single_shot_linear` (`FTQCLean/Stabilizer/HGPGallagerSingleShot.lean`): for `121 ≤ c ≤ r`, `4·36^r r² A ≤ n = b r`, some Gallager `H` has `(n-cb)²` logical qubits, distances `> A`, single-round residual `≤ 100\|D\|`, and residual `≤ 100 B` preserved over rounds when `(100B+B') + 10(r(100B+B')+B) ≤ A` |
| FGL stochastic part (random errors beyond the adversarial radius, percolation on the syndrome adjacency graph) | **open** | |
