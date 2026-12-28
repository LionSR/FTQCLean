# Fidelity audit: Lean statements against their sources

Scope: the main theorems of `FTQCLean/Classical/LDPC`, `FTQCLean/Codes`, `FTQCLean/Stabilizer` and
`FTQCLean/FT` (except `FT/AharonovBenOr`) whose docstrings cite a numbered result. For each, the
question is whether the Lean statement has more hypotheses or a weaker conclusion than the source,
and whether its name and docstring say so. The numbering was checked against the arXiv sources
listed with each item; where a version matters it is given.

Files that other branches were changing at the time (December 2026) were recorded in the second
table; since then those branches have been merged onto `main`, and the items that were resolved on
`main` have been moved to the first table.

## Fixed on main

| Source | Lean | Finding | Change |
|---|---|---|---|
| Leverrier–Tillich–Zémor, arXiv:1504.00822, Theorem 2 and Corollary 5 | `HGPSSF.decodes` | Distance of the hypergraph product taken as a hypothesis `hdist`; the paper derives it from expansion | `HGPSSF.decodes_of_uniq` and `HGPSSF.zDistGE_of_uniq` derive it; the docstrings list the remaining differences (`δ ≤ 1/8 − 1/(4Δ)` against `1/6`, `X` errors only, no running time, radius). `HGPSSF.decodes_of_expansion` and `HGPSSF.decodesZ_of_expansion` (`HGPSmallSetFlipLTZ`) prove Theorem 2 for both `X` and `Z` errors with the paper's `δ < 1/6` (and `CSSCode.add_ssfDecoder_hgp_both` covers both sectors on `SmallSetFlip.decoder`); `HGPSSF.robust_of_expansion_w` (`HGPSmallSetFlipRobust`) proves Corollary 9 for any degrees, through Lemma 8 (ii) for a weighted reduced weight |
| Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 13, Proposition 14, Corollary 16, and §4 parallel decoder | `HGPSSF.round`, `HGPSSF.round_preserves`, `SingleShotFGLTheorem13Exact`, `SingleShotParallelHGP`, `SingleShotParallelFGL`, `SingleShotParallelFGLPercolation`, `SingleShotParallelFGLResidual` | Cited as "Theorem 17", which does not exist; distance hypothesis; Theorem 13 and §4 parallel decoding previously only on the `39/40`, `β = 1/2`, joint-probability stack | Re-cited; `round_of_uniq`, `round_preserves_of_uniq` drop the distance hypothesis; `HGPSSF.FGL.corollary16_of_expansion` and `HGPSSF.FGL.algorithm2_of_expansion` (`HGPSingleShotFGL`) prove Corollary 16 with `δ < 1/16`, `0 < β < 1 - 16 δ`; `HGPSSF.FGL.proposition14_of_expansion` (`SingleShotParallelHGP`) proves the full sum bound of Proposition 14; `HGPSSF.FGL.theorem13_exact_of_expansion` and `HGPSSF.FGL.theorem13_exact_of_expansion_cond` (`SingleShotFGLTheorem13Exact`) prove Theorem 13 in joint and conditional form at exact `δ < 1/16`, `0 < β < 1 - 16 δ`, and exact syndrome-error exponent `p_synd^{1/c₀}` (alongside `SingleShotFGLTheorem13` and `HGPSSF.hgp_residual_localStochastic_cond`); `HGPSSF.FGL.exists_parallel_fgl_of_expansion`, `HGPSSF.FGL.exists_parallel_percolation_of_expansion`, and `HGPSSF.FGL.exists_parallel_residual_of_expansion_cond` (`SingleShotParallelFGL`, `SingleShotParallelFGLPercolation`, `SingleShotParallelFGLResidual`) prove unconditional `O(log \|σ₀\|)`-sweep parallel single-shot decoding, whole-residual percolation, and arbitrary-subset local-stochastic residual bounds at exact `δ < 1/16`, `0 < β < 1 - 16 δ` |
| Sipser–Spielman (1996); LTZ Proposition 4 | `FlipDecoder.lt_hammingNorm_of_mulVec_eq_zero` | Needs more than `3c|S|/4` neighbours; the sources need `c|S|/2` | `lt_hammingNorm_of_mulVec_eq_zero_of_half`; the module says that the running time is not bounded |
| Razborov, arXiv:quant-ph/0310136, Theorem 2.4 | `UpperBounds.abs_sub_le_card_mul_pow` | Cited as Theorem 1; unitary layers only, where Razborov allows quantum operations of fan-in `k` | Re-cited, restriction stated, listed under *Not formalized* |
| Rains, arXiv:quant-ph/9611001, Theorem 12 | `StabCode.shadowCount_eq_zero_of_parity` and neighbours | Cited arXiv:quant-ph/9809078 (a paper on distillable entanglement) and Theorem 6 | Re-cited |
| Campbell, arXiv:1805.09271v6, Definition 3 and Lemma 2 | `IsSound`, `singleShot_residual_*` | Cited Definition 2 and Theorem 2; no code is shown to be sound | Re-cited; *Not formalized* says the single-shot theorems are conditional |
| Ross–Selinger, arXiv:1403.2975, Lemma 4.4 | `GridProblem.solvable_of_le_mul` | Cited Proposition 5.21 | Re-cited (the constant `λ³` against `λ²` was already stated) |
| Kliuchnikov–Maslov–Mosca, arXiv:1206.5236 | `exists_word_of_hasDenom` | Called "optimal"; it is optimal up to constant factors | Docstrings corrected. The exact `T`-count formula of Appendix B is false as printed (`U = HTHTH`); paper-gap note `docs/paper-gaps/kmm13_tcount_formula.tex` |
| Aliferis–Gottesman–Preskill, arXiv:quant-ph/0504218 | `ThresholdTheorem` | The module gave arXiv:0904.2557 (Gottesman's introduction) as AGP; the concatenation results bound the recursion `levelErr` only | Citations corrected; *Not formalized* added |
| Gottesman, arXiv:1310.2984v3 | `hgp_css_constant_overhead` | Docstring promised a total variation bound that the statement drops | `hgp_css_constant_overhead_tv` states it (the old statement is kept for `RandomLDPCFamily`) |
| Gottesman, arXiv:1310.2984v3 | `ConstantOverhead` | "Achieves fault-tolerant quantum computation": the statements are a union of Peierls bounds under code-capacity noise and a qubit count; the residual-error half of Theorem 3 is absent | Docstrings corrected; *Not formalized* added |
| Kempe–Regev–Unger–de Wolf, arXiv:0802.1464 | `KRUW` files | Out-of-date *Not formalized* sections; the channel corollary is stated for the `29.3%` bound only | Updated |
| Chao–Reichardt, arXiv:1705.02329, Claim 1 | `FlagHamming.hammingFTEC_isFTEC` | The case `r = 4` only, not said | Said |
| Leverrier–Zémor, arXiv:2202.13641, Lemma 29, Theorems 9 and 30 | `RandomRobust`, `RandomRobustPuncture` | The lemmas carry the paper's names but are its counting and deterministic steps at fixed parameters | Docstrings say so |
| Dennis–Kitaev–Landahl–Preskill; AGP | `CircuitMemory.Threshold` (removed on main; the bound is now `TVExtraction.IsMemory.memErr_le_clusterBound` in `CircuitTV/MemoryError`, which does not cite AGP) | The memory bound was attributed to AGP | Corrected |
| Zhou et al., arXiv:2406.17653v2, SI Theorems 10 and 11 | `zhou_si_theorem_10`, `zhou_si_theorem_11` | Called the "exact printed" theorem; the degree, volume and fault-weight facts the paper derives are hypotheses, and one failure event is bounded | Docstrings say so |
| FGL, Theorem 1 (constant-overhead computation) | `exists_hgp_memory_threshold`, `exists_single_shot_memory_family`, `exists_css_constant_overhead_gates_meas` and `FT/HGPSingleShot*.lean` | Cited as "Theorem 1" though those base theorems cover memory and CNOT circuits without universal gates | Docstrings updated to "a step toward Fawzi–Grospellier–Leverrier, Theorem 1"; `docs/coverage/hgp_constant_overhead.md` marks restricted rows **restricted**; Clifford+T extensions merged (`SingleShotCSSFamily.constant_overhead_main`, `SingleShotCSS.gallager_exists_threshold_of_cliffordTCircuit`) |
| FGL, Theorem 17 / LTZ, Theorem 2 | `HGPGallagerSingleShot`, `HGPGallagerSSF` | Nonexistent "Theorem 17" citation; special-case restrictions (`c ≥ 14`, `X` errors, no running time) | Docstrings updated in `HGPGallagerSingleShot` and `HGPGallagerSSF` |
| Leverrier–Zémor, Lemma 31 | `LinearCode.exists_small_cover_of_half`, `LinearCode.exists_small_cover` | Old docstring claimed Lemma 31 was false from a counterexample exceeding the `D/2` cover hypothesis | `LinearCode.exists_small_cover_of_half` proves Lemma 31 verbatim; `LinearCode.exists_small_cover` keeps the `D - |S|` variant with an accurate docstring |
| Leverrier–Zémor, Lemma 17 & rate | `QuantumTannerMismatch`, `QuantumTannerOverhead` | Only first inequality of Lemma 17; old rate `1/s^16` | Both inequalities of Lemma 17 proved (`hammingNorm_mismatch_le`, `exists_decomp_mismatchU`); `QuantumTannerOverhead` proves rate `(g / Δ)²` |

## Still open on main

| Source | Lean | Finding |
|---|---|---|
| FGL, Theorem 13 (multi-round stack) | `SingleShotResidual`, `HGPSingleShotRandom` | One-round Theorem 13 (exact `δ < 1/16`, `0 < β < 1 - 16 δ`, conditional probability, exact exponent `p_synd^{1/c₀}`) and §4 parallel decoding / percolation / subset residual are now proved (`HGPSSF.FGL.theorem13_exact_of_expansion_cond`, `HGPSSF.FGL.exists_parallel_fgl_of_expansion`, `HGPSSF.FGL.exists_parallel_percolation_of_expansion`, `HGPSSF.FGL.exists_parallel_residual_of_expansion_cond`, with parallel subset rate depending on combined `p` rather than `p_D` alone); the iterated multi-round / constant-overhead stack still uses `UniqA40` (`39/40`) and `SingleShot.Key` (`β = 1/2`) |
| Leverrier–Zémor, §4.4 eqs. (12)–(13) | `QuantumTannerLTC.ltc_soundness` | Constant `Δ²(1 + Δ²)` reported against the paper's; not checked here |
| Gottesman, arXiv:1310.2984v3, Theorem 3 | `PeierlsResidual` | The code-capacity residual-error half is now proved in joint and conditional literal `IsLocalStochastic` form with explicit `(1 - ε)⁻¹` factor (`Decoder.IsClusterHalving.isLocalStochastic_residual_cond`, `CSSCode.isLocalStochastic_xResidual_cond`, `CSSCode.isLocalStochastic_zResidual_cond`); the multi-round spacetime circuit handoff (`p₀/3` into Condition 4) remains unwired in `ConstantOverheadProtocol` |

## Not checked

The Gottesman book (2026 draft) could not be fetched, so citations to its numbered results were
not compared. Items reported by the search but not read against the source are marked "not
checked here".
