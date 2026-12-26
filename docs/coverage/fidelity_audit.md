# Fidelity audit: Lean statements against their sources

Scope: the main theorems of `FTQCLean/Classical/LDPC`, `FTQCLean/Codes`, `FTQCLean/Stabilizer` and
`FTQCLean/FT` (except `FT/AharonovBenOr`) whose docstrings cite a numbered result. For each, the
question is whether the Lean statement has more hypotheses or a weaker conclusion than the source,
and whether its name and docstring say so. The numbering was checked against the arXiv sources
listed with each item; where a version matters it is given.

Files that other branches were changing at the time (December 2026) were not edited; their
findings are listed in the second table and left for those branches.

## Fixed on this branch

| Source | Lean | Finding | Change |
|---|---|---|---|
| Leverrier–Tillich–Zémor, arXiv:1504.00822, Theorem 2 and Corollary 5 | `HGPSSF.decodes` | Distance of the hypergraph product taken as a hypothesis `hdist`; the paper derives it from expansion | `HGPSSF.decodes_of_uniq` and `HGPSSF.zDistGE_of_uniq` derive it; the docstrings list the remaining differences (`δ ≤ 1/8 − 1/(4Δ)` against `1/6`, `X` errors only, no running time, radius). `HGPSSF.decodes_of_expansion` (`HGPSmallSetFlipLTZ`) proves Theorem 2 for `X` errors with the paper's `δ < 1/6`; `HGPSSF.robust_of_expansion_w` (`HGPSmallSetFlipRobust`) proves Corollary 9 for any degrees, through Lemma 8 (ii) for a weighted reduced weight |
| Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Proposition 14 and Corollary 16 | `HGPSSF.round`, `HGPSSF.round_preserves` | Cited as "Theorem 17", which does not exist; distance hypothesis | Re-cited; `round_of_uniq`, `round_preserves_of_uniq` drop the distance hypothesis; `HGPSSF.FGL.corollary16_of_expansion` (`HGPSingleShotFGL`) proves Corollary 16 with the paper's constants, and `HGPSSF.FGL.algorithm2_of_expansion` adds the termination of Algorithm 2; FGL Theorem 13 (`hgp_residual_localStochastic`) no longer assumes the distance; the module lists the differences (`39/40` expansion against `δ < 1/16`, the decoder's set of flips, `100 |D|` against `c₀ |D ∩ σ|`) |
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

## Recorded only (files changed on other branches)

| Source | Lean | Finding |
|---|---|---|
| FGL, Theorem 1 (constant-overhead computation) | `exists_hgp_memory_threshold`, `exists_single_shot_memory_family`, `exists_css_constant_overhead_gates_meas` and the other memory and CNOT-circuit theorems of `FT/HGPSingleShot*.lean`, `FT/SingleShot*.lean` | Cited as "Theorem 1"; they are the memory and Clifford parts, without universal gates, ancilla preparation or a total variation bound for computation. The docstrings describe the content correctly; the citation should read "toward Theorem 1" |
| FGL, Theorem 13 | `SingleShotResidual`, `HGPSingleShotRandom` | Extra expansion (`UniqA40`) and distance hypotheses; joint rather than conditional probability. The distance hypothesis can now be removed with `HGPSSF.zDistGE_of_uniq` |
| FGL, Lemma 18 / Algorithm 2 | `HGPSSF.key40`, `SingleShot.Adm` | `39/40` expansion (about `δ < 1/80`) against `δ < 1/16`; flips with `\|F\| ≤ 5 \|σ(F)\|` and drop `β = 1/2`, a larger set than the paper's |
| FGL, Theorem 17 | `HGPGallagerSingleShot` | Cites "Theorem 17", which does not exist (Proposition 14 and Corollary 16) |
| LTZ, Theorem 2 | `HGPGallagerSSF` | Special case `c ≥ 14`; `X` errors only; no running time |
| Leverrier–Zémor, Lemma 31 | `RobustCover.exists_small_cover` | The docstring says Lemma 31 is false; its counterexample is covered by `d - 1` rows, more than the `d_A/2` that Lemma 31 assumes, so Lemma 31 stands. The Lean statement has `D - \|S\|` in place of `D` |
| Leverrier–Zémor | `QuantumTannerOverhead` | Rate `≥ 1/s^16` stated though `k ≥ n/4` is available |
| Leverrier–Zémor, §4.4 eqs. (12)–(13) | `QuantumTannerLTC.ltc_soundness` | Constant `Δ²(1 + Δ²)` reported against the paper's; not checked here |
| Leverrier–Zémor | `QuantumTannerMismatch` | Lemma 17: first inequality only |
| Gottesman, arXiv:1310.2984v3, Theorem 3 | none | The residual-error half (local stochastic of rate `p₀/3`) is not stated anywhere |
| — | `docs/coverage/hgp_constant_overhead.md` | Every row is **done**; the rows above should be **restricted** |

## Not checked

The Gottesman book (2026 draft) could not be fetched, so citations to its numbered results were
not compared. Items reported by the search but not read against the source are marked "not
checked here".
