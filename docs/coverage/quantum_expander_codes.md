# Coverage of the quantum expander code papers

**Sources**, read in full from the TeX sources, December 2026.

- A. Leverrier, J.-P. Tillich and G. Zémor, *Quantum expander codes*, arXiv:1504.00822. [LTZ]
- O. Fawzi, A. Grospellier and A. Leverrier, *Constant overhead quantum fault-tolerance with quantum
  expander codes*, arXiv:1808.03821v1. [FGL]

**Statuses.** *proved*: a Lean theorem states the assertion. *narrower*: a Lean theorem states a
part of it; the part is named. *missing*: a mathematical assertion with no Lean theorem. *source*:
the assertion or a step of its proof is wrong as printed; the correction is given. The longer ledger
[hgp_constant_overhead.md](hgp_constant_overhead.md) lists the Lean theorems beyond these papers.

**Expansion.** A graph is `(γ, δ)`-expanding if `|Γ(S)| ≥ (1 - δ) Δ |S|` for all sets with
`|S| ≤ γ n`. By counting edges some vertex of `S` then has at least `(1 - 2δ) Δ` unique neighbours.
The main standalone theorems for [LTZ] Theorem 2 (`HGPSSF.decodes_of_expansion`,
`HGPSSF.decodesZ_of_expansion`) and [FGL] Section 3 (`HGPSSF.FGL.algorithm2_of_expansion`,
`HGPSSF.FGL.proposition14_of_expansion`, `HGPSSF.FGL.theorem13_exact_of_expansion`,
`HGPSSF.FGL.theorem13_exact_of_expansion_cond`) now use the papers' exact expansion fractions
(`δ < 1/6` and `δ < 1/16`), while the multi-round / memory / constant-overhead stack still uses
stronger unique-neighbour fractions:

| | Source | Unique neighbours, source | Standalone / one-round theorems | Multi-round / Gallager stack | Bit degree for random codes |
|---|---|---|---|---|---|
| [LTZ], Theorem 2 | `δ < 1/6` | more than `2/3` | `HGPSSF.UniqA23` (`> 2/3`) | `HGPSSF.UniqA` (`> 3/4`) | at least 14 |
| [FGL], Section 3 | `δ < 1/16` | more than `7/8` | `HGPSSF.FGL.UniqAδ` (`δ < 1/16`) | `HGPSSF.UniqA40` (`> 39/40`) | at least 121 |

## Leverrier, Tillich, Zémor

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Theorem 1 (Sipser, Spielman): the flip decoder corrects `γ n/2` errors for `δ < 1/4`, in linear time | proved | `FlipDecoder.flip_corrects`; the number of tests is linear: `FlipDecoder.flip_decodes_linear` |
| The matrices `H_X`, `H_Z` define a CSS code with row weight `Δ_A + Δ_B` | proved | `CSSCode.hgp`, `hgpHX_mulVec_hgpHZ` |
| Parameters `[[n_A² + n_B², ≥ (n_A - n_B)², min(d, dᵀ)]]` | narrower | `CSSCode.numLogical_hgp`, `CSSCode.min_minDist_le_xDistance_hgp`: the lower bound on the distance |
| Theorem 2: for `δ_A, δ_B < 1/6` the decoder corrects all errors of weight below `min(γ_A n_A, γ_B n_B)/(3(1 + Δ_B))` | proved | `HGPSSF.decodes_of_expansion` (`X` errors) and `HGPSSF.decodesZ_of_expansion` (`Z` errors) in `Stabilizer/ProductCodes/HGP/SmallSetFlipLTZ.lean` (plus `CSSCode.add_ssfDecoder_hgp_both` on `SmallSetFlip.decoder`). Earlier stronger-expansion version: `HGPSSF.decodes` (`> 3/4` unique neighbours, radius `W/(1 + Δ)`) |
| The decoder runs in linear time | missing | The number of tests is linear for the decoder with a noisy syndrome: `SingleShot.search_linear`. It does not apply to the rule of this paper, which takes a flip of largest ratio |
| It is enough to treat `X` errors | proved | `HGPSSF.hgpHZ_mulVec_eq_comp` and `HGPSSF.decodesZ_of_expansion` (and `CSSCode.add_ssfDecoder_hgp_both`), using the relabelling of the two sectors (`SingleShotCSS.stabZ_eq_comap`) |
| Lemma 3: unique neighbours from expansion | proved | `HGPSSF.uniqA23_of_expansion` (and `HGPSSF.uniqA_of_expansion` for more than `(c - 2)\|S\|` neighbours) |
| Proposition 4: the distance of the classical code is at least `γ_A n_A` | proved | `HGPSSF.lt_hammingNorm_of_uniqA` |
| Corollary 5: the distance of the quantum code | proved | with the row on the parameters |
| Lemma 7: a critical generator exists | narrower | Inside the proof of `HGPSSF.exists_good_flip_of_reduced`, for a generator chosen in the same way |
| Lemma 8: a flip `e₁` lowers the syndrome weight by at least `\|e₁\|/3` | proved | `HGPSSF.exists_good_flip23` (ratio `1/3`, `> 2/3` unique neighbours); earlier version `HGPSSF.exists_good_flip` (ratio 1, `> 3/4` unique neighbours) |
| Lemma 8: the reduced weight does not grow | source | The proof has a gap in case 4 for `Δ_A < Δ_B` (`docs/paper-gaps/ltz15_lemma8_unequal_degrees.tex`); `Stabilizer/ProductCodes/HGP/SmallSetFlipRobust.lean` proves the lemma for a weighted norm (`HGPSSF.exists_good_flip_of_nred`) |
| Proof of Lemma 8, bound on `z` and `t` | source | `3zΔ_B ≤ Δ_B - 1` and `3tΔ_A ≤ Δ_A - 1`; the print has `3Δ_B - 1` and `3Δ_A - 1`. Formalized counterexample: `HGPSSF.ltz_lemma8_printed_bound_insufficient` |
| Proof of Lemma 8, "formal equality" in case 4 | source | The left side must be `(1-z)(1-t) - t(1-z) - z(1-t)`. The next line uses this form. Formalized: `HGPSSF.ltz_lemma8_case4_identity` and `HGPSSF.ltz_lemma8_case4_printed_false` |
| Corollary 9 (robustness): `\|σ(e)\| ≥ w_R(e)/3` | proved | `HGPSSF.robust_of_expansion_w` (for any degrees, by the weighted norm; equal-degree Hamming form `HGPSSF.robust_of_expansion`). Earlier version: `SingleShot.robust` with `HGPSSF.key40` |
| Lemma 10: the decoder does not fail and is correct | proved | `SmallSetFlip.decodes`, from the existence of good flips |

The misprints are also in [the note on both papers](../paper-gaps/expander_codes_corrections.tex).

## Fawzi, Grospellier, Leverrier

| Assertion | Status | Lean, or what is missing |
|---|---|---|
| Theorem 1: universal fault-tolerant computation with constant overhead and an efficient decoder | narrower | `SingleShotCSS.hgp_constant_overhead_main` (memory, CNOT circuits, resets, noisy measurements), extended to Clifford+T circuits with ancilla-tower noise on `main` in `SingleShotCSSFamily.constant_overhead_main`, `SingleShotCSSFamily.staggered_overhead_tower_noise`, and `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit` (scope restrictions in `docs/paper-gaps/gottesman_unencoding.tex` and `docs/paper-gaps/gottesman_threshold_universal.tex`) |
| Theorem 4 (Sipser, Spielman), quoted: radius `γ(1 - 2δ)n` for `δ < 1/4` | narrower | `FlipDecoder.flip_corrects`: half of the expansion range |
| Theorem 5, quoted: random biregular graphs expand, for degrees above `1/δ` | narrower | `Gallager.exists_expanding_linear`: the Gallager ensemble, `(c - 2)\|S\|` neighbours |
| Theorem 6, quoted: parameters of the hypergraph product | narrower | As for [LTZ] |
| Theorem 7, quoted: Theorem 2 of [LTZ] | proved | See above (`HGPSSF.decodes_of_expansion`, `HGPSSF.decodesZ_of_expansion`) |
| Lemma 11, quoted: ancilla states prepared by concatenated codes | narrower | Steane ancilla-tower preparation wired into `SingleShotCSSFamily.staggered_overhead_tower_noise` and `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved` |
| Theorems 8 and 12, quoted: random errors of linear weight, perfect syndrome, `δ < 1/8` | narrower | `HGPSSF.hgp_prob_fails_le` with no syndrome error, more than `39/40` unique neighbours |
| Theorem 13: after one round the residual error is local stochastic | proved | `HGPSSF.FGL.theorem13_exact_of_expansion` (joint) and `HGPSSF.FGL.theorem13_exact_of_expansion_cond` (conditional, `FT/ConstantOverhead/SingleShot/FGLTheorem13Exact.lean`) prove Theorem 13 for Algorithm 2 at the paper's exact `δ < 1/16`, `0 < β < 1 - 16 δ`, conditional probability on `NoFrac`, AND exact syndrome-error exponent `p_synd^{1/c₀}` (using qubit-graph cluster covers `SingleShotPerc.qubitGraph` / `SingleShotPerc.GoodQ` to eliminate the `+1` inflation of `FT/ConstantOverhead/SingleShot/FGLTheorem13.lean`). On the older `39/40` stack: `HGPSSF.hgp_residual_localStochastic` (joint) and `HGPSSF.hgp_residual_localStochastic_cond` (conditional) |
| Proposition 14: a valid flip exists if `\|σ(E)\| > c₂ \|D ∩ σ(E)\|` (and sum bound over all valid flips) | proved | `HGPSSF.FGL.proposition14_of_expansion` (`FT/ConstantOverhead/SingleShot/ParallelHGP.lean`, full sum bound at exact `δ < 1/16`, `0 < β < 1 - 16 δ`), `HGPSSF.FGL.claim`, and `SingleShot.proposition14_of_key` / `SingleShot.claim` on the `SingleShot.Key` stack |
| Lemma 15 (robustness): `\|σ(E)\| ≥ (β₀ d_A/2) \|E\|` | proved | `HGPSSF.FGL.lemma15` (`δ < 1/8`). In the percolation stack: `SingleShot.robust`, `4\|x\| ≤ 5K\|σ(x)\|` with `K = 5` |
| Corollary 16: `\|E ⊕ Ê\| ≤ c₀ \|D ∩ σ(E ⊕ Ê)\|` | proved | `HGPSSF.FGL.corollary16_of_expansion`, `HGPSSF.FGL.algorithm2_of_expansion`. In the percolation stack: `SingleShotPerc.le_of_terminal`, with `20K` in place of `c₀` |
| Lemma 17: a part of a reduced error is reduced | proved | Weighted norm in `Stabilizer/ProductCodes/HGP/SingleShotFGL.lean`; Hamming weight in `SingleShot.Red.of_sub` |
| Lemma 18: a good flip inside a reduced error | proved | `HGPSSF.FGL.lemma18` (with `δ < 1/16`); Hamming-weight version `HGPSSF.key40` |
| Lemma 19: the decoder is local | proved | `SingleShot.Run.restrict`, `SingleShot.terminal_res` |
| Lemma 21 and Proposition 22: the support of a run is an `α`-subset | proved | `SingleShotPerc.card_le_of_sep`, with the constant `(1 + 2K)(1 + Δ)` |
| Count of the sets in `M(S)`, quoted | proved | `SimpleGraph.card_clusterCover_le` |
| Lemmas 25 and 26: witnesses exist | proved | `SingleShotPerc.witnessed_of_terminal`, `SingleShotPerc.witnessed_of_noFracCluster`, from the hypothesis `SingleShot.Key` |
| Lemma 27 (percolation), quoted | proved | `BadFamily.prob_exists_fracFaulty_le` |
| Proof of Theorem 13: `n ↦ n h(k/n)` is decreasing | source | It is strictly increasing on `[k, ∞)`, and the bound needs this. Formalized: `Real.strictMonoOn_mul_binEntropy_div`, `Real.not_antitoneOn_mul_binEntropy_div` (`ForMathlib/Combinatorics/BinomialEntropy.lean`), `HGPSSF.FGL.theorem13_mul_binEntropy_strictMono` |
| Proof of Theorem 13: the conditional probability is equal to 2 times the joint one | source | At most 2 times (`SingleShotPerc.cond_prob_le_two_mul`); strictly less whenever `P[E] > 1/2` and `P[E ∧ B] > 0` (`HGPSSF.FGL.cond_prob_lt_two_mul_joint`) |
| Lemma 28: colouring of the generators with `χ` colours | proved | `SingleShot.exists_coloring_parAdm` (`SingleShotParallel.lean`) and `HGPSSF.exists_isParColoring_hgp` (`FT/ConstantOverhead/SingleShot/ParallelHGP.lean`, explicit chromatic bound `χ = (c * r)² + 1` for HGP generators) |
| Theorem 30: the parallel decoder with logarithmically many steps | proved | At the paper's exact `δ < 1/16` and `0 < β < 1 - 16 δ`: `HGPSSF.FGL.exists_fglMass_of_expansion`, `HGPSSF.FGL.FGLMaxRun.contract_of_expansion`, `HGPSSF.FGL.FGLMaxRun.round_of_expansion`, and `HGPSSF.FGL.exists_parallel_fgl_of_expansion` (`FT/ConstantOverhead/SingleShot/ParallelFGL.lean`) prove unconditional `O(log \|σ₀\|)`-sweep parallel single-shot decoding (repairing Lemma 32's multi-flip-per-generator slip); `HGPSSF.FGL.decodes_parallel_of_noFracCluster`, `HGPSSF.FGL.prob_fails_parallel_le`, and `HGPSSF.FGL.exists_parallel_percolation_of_expansion` (`FT/ConstantOverhead/SingleShot/ParallelFGLPercolation.lean`) prove whole-residual percolation under local stochastic noise; and `HGPSSF.FGL.theorem30_parallel_residual_synd_of_expansion`, `HGPSSF.FGL.theorem30_parallel_residual_synd_of_expansion_cond`, and `HGPSSF.FGL.exists_parallel_residual_synd_of_expansion_cond` (alongside `theorem30_parallel_residual_of_expansion_cond`, `FT/ConstantOverhead/SingleShot/ParallelFGLResidual.lean`) prove arbitrary-subset joint and conditional local-stochastic residual bounds controlled solely by the syndrome-error rate `p_D` at fixed sub-threshold qubit error rate (`docs/paper-gaps/fgl18_parallel_rounds.tex` resolved; also on the `β = 1/2` / Gallager stack in `SingleShot.mass_of_key`, `HGPSSF.exists_gallager_parallel_single_shot`, `HGPSSF.exists_gallager_parallel_random`) |
| Proof of Lemma 32, equation for `\|G₂\|` | source | The flips in `G` have disjoint syndromes "by the coloring property". This holds for flips in different generators only, and the decoder makes one flip in a generator. Disjoint flips in one generator have total syndrome weight at most `2 d_A d_B`, so the lemma holds with `1 - β c₁ (c - 1 - c₂)/(2 d_A d_B χ c)` in place of `η`; `SingleShotRounds.lean` repairs this step by keeping the flip of largest syndrome per generator |
| Proof of Lemma 33: `f₀(s) = ⌈χ log_{1/η} s⌉` steps are enough | source | They contain `⌊f₀/χ⌋` rounds through all colours, which gives a syndrome weight below `1/η`, not below 1. With `f₀ + χ` steps the argument is complete |

## What is still missing

- [LTZ], Theorem 2: the linear running time of the ratio-maximizing decoder (both `X` and `Z`
  errors at `δ < 1/6` are now proved).
- [FGL], Theorem 13: exact one-round Theorem 13 (exact `δ < 1/16`, `0 < β < 1 - 16 δ`,
  conditional probability, and exact exponent `p_synd^{1/c₀}`) is now proved in
  `HGPSSF.FGL.theorem13_exact_of_expansion_cond` (`FT/ConstantOverhead/SingleShot/FGLTheorem13Exact.lean`); the
  iterated multi-round / constant-overhead stack (`SingleShotRounds.lean`,
  `FT/ConstantOverhead/HGP/Random.lean`) still uses `SingleShot.Key` (`39/40`).
- [FGL], Theorems 1, 8 and 12, as in the table (scope restrictions of the Clifford+T constant-overhead
  extensions and `δ < 1/8` random-error decoding).
- [FGL], Theorem 30 (parallel single-shot decoding) is now proved in full, including syndrome-rate-controlled
  subset residual bounds (`HGPSSF.FGL.exists_parallel_residual_synd_of_expansion_cond`,
  `docs/paper-gaps/fgl18_parallel_rounds.tex` resolved).
