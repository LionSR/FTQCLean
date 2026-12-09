# Coverage of the constant-overhead fault-tolerance papers

**Status.** This is the working ledger for formalizing the theory of constant-space-overhead fault tolerance. It covers the LDPC route (Gottesman; Fawzi–Grospellier–Leverrier; Kovalev–Pryadko), the concatenated route (Yamasaki–Koashi), and the two 2024 sequels that fix gaps in both (Tamiya–Koashi–Yamasaki; Nguyen–Pattison).

The audit of 2026-12-08 ran against FTQCLean revision `203bc033998a1e05b89d959af6aa2f603780817f`. The tree moved during the audit: it began at `a21ffcb`, then `c33ddb9` and `caf6e73`, all work-in-progress commits from other agents. None of those commits touched the files cited here.

The audit compared every definition, lemma, theorem and main theorem in the theory parts of the sources, appendices included, with the library. A **done** status was given only after reading the Lean statement.

Sources are mirrored in `References/arXiv/<id>/`, which holds `src.tar` and the extracted `src/`. That directory is git-ignored.

Status values:

- **done**: the declaration is named and its statement matches.
- **restricted**: the declaration covers a stated special case, or takes as a hypothesis something the source proves.
- **open**: not covered.
- **excluded**: discussion, numerics or architecture remarks. The reason is given.

## Versions read

| Id | Version read | Title, authors | Main file |
|---|---|---|---|
| 1310.2984 | v3 (22 Jul 2014) | *Fault-Tolerant Quantum Computation with Constant Overhead*. Gottesman | `src/main.tex` |
| 1808.03821 | v1 (11 Aug 2018; the only version) | *Constant overhead quantum fault-tolerance with quantum expander codes*. Fawzi, Grospellier, Leverrier (FGL18) | `src/main.tex` |
| 1711.08351 | v2 (25 Mar 2018) | *Efficient decoding of random errors for quantum expander codes*. Fawzi, Grospellier, Leverrier (FGL17) | `src/main.tex` |
| 1208.2317 | v2 (1 Sep 2012) | *Fault-Tolerance of "Bad" Quantum Low-Density Parity Check Codes*. Kovalev, Pryadko (KP), PRA 87, 020304 (2013) | `src/ft-def26.tex` |
| 2207.08826 | v3 (28 Jan 2025) | *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum Computation*. Yamasaki, Koashi (YK) | `src/main_file.tex` |
| 2411.03683 | v2 (5 Dec 2024) | *Polylog-time- and constant-space-overhead fault-tolerant quantum computation with quantum low-density parity-check codes*. Tamiya, Koashi, Yamasaki (TKY) | `src/main.tex` |
| 2411.03632 | v2 (14 Aug 2025) | *Quantum fault tolerance with constant-space and logarithmic-time overheads*. Nguyen, Pattison (NP) | `src/main2.tex`, `main-proof.tex`, `state-prep.tex`, `magic-states.tex` |

All seven ids were verified on arxiv.org against title and authors. The Kovalev–Pryadko arXiv title is the one above. "Fault tolerance of quantum LDPC codes with sublinear distance scaling" describes the paper's content and is not its title.

## Library baseline

The library already contains the following.

**Peierls layer.** `FT/Counting/Peierls.lean` and `FT/ConstantOverhead.lean` hold:

- `peierlsThreshold Δ = (2 e Δ)^{-2}`;
- `Decoder.IsMinWeight.isClusterHalving`;
- `IsClusterHalving.prob_logicalFail_le_of_ldpc`, which is Gottesman Thm 3;
- the erasure analogues;
- the structure `GoodLDPCFamily`;
- `gottesman_constant_overhead_threshold`;
- `hgp_constant_overhead_threshold`, built from an assumed `ClassicalExpanderFamily`.

**Circuit-level layer.** This is `FT/ConstantOverheadCircuit.lean`, from commit `e763572` ("... circuit-level constant overhead and AKP thresholds ..."). What its main theorems prove and assume:

- `prob_logicalFail_circuit_le`. Model: one sector, bit flips only. Syndrome extraction uses one ancilla per check, with CNOTs scheduled by `τ : C → Q → Fin S`, followed by a transversal destructive readout. The adversary chooses a classical bit pattern on the extraction locations, and the spreading lemmas (`card_spread_le`, `card_touch_le`) bound how far it spreads. The decoder is any cluster-halving decoder on the spacetime problem, for example minimum weight. Its running time is not bounded. The bound is the Peierls bound at the induced rate `extRate r c S p = (extK r S · p)^{1/(c+1)}`, where `extK r S = (r+1)(S+1)+1`.
- `circuit_constant_overhead_threshold`. Below `circuitThreshold F S`, every polynomial-depth computation that is wide enough has some block size `m` meeting all of the following:
  - `k m ≤ W`;
  - `physQubits ≤ (2κ/R) W`;
  - `totalFail ≤ ε`;
  - every protocol `runComposed` is within `ε` of ideal, provided it is exact whenever each block-round avoids `blockBad`.

  The **exactness hypothesis carries all the gadget content**: logical gates, teleportation, measurement and their correctness are assumed, not constructed. The multiplier `κ` is a free natural number, so the overhead bound `2κ/R` is not tied to what any gadget needs. There is no phase-flip sector, no classical-time bound, and no residual-noise clause.
- `constant_overhead_with_factories`. This is a union bound of the theorem above with abstract factories. Two things are assumed rather than proved:
  - the factory hypotheses: `G W ((1−a)^{r W} + ε_f W) ≤ ε/2` and `N_f W ≤ η W` eventually;
  - the independence of the LDPC noise from the factory noise. The weight is a product `v x · runWeight y`, which adversarial local stochastic noise does not provide.
- `FT/Assumptions/PowerLawThreshold.lean`. This holds the AKP thresholds (`akp_tower`, `akp_threshold`), whose level reductions are hypotheses.

**Concatenation tower.** This is `FT/Tower/`, with layers described in `docs/tower_layers.md`. The interface is `Gadgets` (`Compile.lean`) and `Gadgets.Certificate`. The theorem is `Gadgets.Certificate.toleratesRate`, with `totalVariationDistance_out_ideal_le` giving error at most `|C₀| p (C(A,2) p)^{2^l−1}`. The one-level step is `levelReduces_compile`, at rate `C(exRecBound, 2) q²`. Its constant does not depend on the circuit. The CSS instance is `CSS.certificate`; the Steane instance is `Steane.steane_toleratesRate`.

Restrictions of the tower:

- one code at every level;
- one logical qubit per block (`CSS.Checks.L : B → F2`);
- `t = 1`;
- gadgets are fixed, non-adaptive stabilizer fragments over `Kind = {prep0, prepPlus, wait, H, S, cnot, measZ, measX}`;
- noise is Pauli (`pauliModel`);
- corrections are tracked in a Pauli frame, not applied;
- every rectangle gets **fresh ancillas**. `EncQ = C.Q × B ⊕ C.Loc × (GAnc ⊕ Fin 2 × EAnc)`, so the qubit count of `compile C` grows with the number of locations. The tower has no notion of space in use at one time.

**Codes.** `Codes/Quantum/HammingFamily.lean` (`QuantumHamming.exists_stabCode`) holds the GF(4) quantum Hamming codes `[[(4^r−1)/3, (4^r−1)/3 − 2r, 3]]`. These are **not** the binary CSS family `[[2^r−1, 2^r−1−2r, 3]]` that YK use. `Classical/HammingCode.lean` has binary and q-ary Hamming matrices (`IsHammingMatrix`, `hammingNorm_vecMul`, `minDist_ofCheck`).

**Abstract threshold.** `FT/Threshold/Threshold.lean` holds `totalVariationDistance_out_ideal_le_of_levelReduces` and `exists_advNoise_zero_of_levelReduces`. Both require **one** constant `c` for all levels. `FT/GenericThreshold.lean` holds `exists_level_tvDist_le_and_card_le`, with the same restriction.

## Errors, gaps and imprecise steps in the sources

| Place | Printed | Correct | Discharged by | Library |
|---|---|---|---|---|
| Gottesman, lines 206, 312, 321, 326 | `Prob(error) = …` | `≤`. These are the upper bounds of lines 202, 308, 317 rewritten | — | `IsClusterHalving.prob_logicalFail_le_of_ldpc` states `≤` |
| Gottesman, Thm 4 (line 214) | "if there is no logical error, the state … has errors from a local stochastic model with rate ≤ p₀/3" | A conditional law is local stochastic only up to the factor `1/Pr(no failure)`. Moreover, the residual error is correlated with the rest of the circuit through the decoder, so conditioning one block does not give a joint local stochastic model. The correct statement bounds `Pr(S ⊆ E_res and no failure)` jointly with the faults outside the block | FGL18 Thm 6 bounds the conditional law with an explicit `1/Pr(succ)`, which is ≤ 2 for large `n`. The joint correlation is fixed by TKY's partial circuit reduction (δ-reducibility with a failure flag; lines 175–182 and 1910–1935) and by NP's bad-fault-path formalism | open (U12, U16) |
| Gottesman, §6, lines 449–502 (Fig. "create any ancilla") | ancillas are prepared by a concatenated-code simulation and then unencoded; the output is a state with local stochastic error | The step is right but unproved. It needs an unencoding gadget whose bad fault paths have weight enumerator `≤ c x` (one level at a time, EC and then a logical unencoder), plus the conditioning repair above | FGL18 Lemma 5 (`lem:concat`, line 477) states it and cites Gottesman for the proof, which is not there. NP `state-prep.tex` Lemma `lemma:ab-unencode` (line 71) proves it; TKY's open-circuit appendix Thm (line 3485) proves the reduction | open (U15) |
| Gottesman, Main Thm condition (iv) | some decoder meets the thresholds `p₀, p₁, p₂` with classical depth `h(n)` | For hypergraph-product codes, (iv) was established only by an exponential-time minimum-weight decoder (Thm 4). The theorem's classical-depth claim `O(h(2k^{α'}) + log log(k/ε))` is therefore vacuous for those codes until an efficient decoder exists | FGL18 Thm 6 / Thm 22: small-set-flip, single shot, depth `O(log n)`, for expansion `δ < 1/16` (random graphs; no explicit construction is known). TKY add the "single-shot with threshold for reducing errors" definition (Def at line 1186) | the library's decoder is minimum weight only (`hgp_constant_overhead_threshold`) |
| Gottesman, model (lines 115, 653) | classical computation is free and instantaneous | False on large scales: the decoder's running time grows with `n`. YK (threshold section, eq. `growing_runtime`) give a local stochastic model, exactly one fault per window of `1/p` steps on each qubit, under which waiting `T > 1/p` for the decoder produces a weight-`n` error with probability one | YK replace the LDPC code by concatenated Hamming codes, whose per-level waits are absorbed in `G(l)`. TKY count classical time with polylog decoders. NP use `O(1)` classical time per step | `circuit_constant_overhead_threshold` also assumes zero classical time; the counterexample is unit U11 |
| Gottesman, Main Thm | sequential circuits | With constant space the time overhead is polynomial: ancilla factories serve only a polynomially small fraction of blocks per step | YK (quasi-polylog), TKY (polylog), NP (`log^{1+o(1)}`) | — |
| Gottesman, Thm 4 vs condition (iv) | `T = d_i` rounds | consistent, because `d_i ≤ n_i` is polynomial, but `T` must grow; `T = O(1)` needs single-shot decoding | FGL18 (single shot) | `blockFail_circuit_le` takes `T` free |
| Gottesman, notation | `p₀` names the Thm 3 threshold, the Thm 4 input threshold and a physical rate | unambiguous only from context | — | — |
| FGL18 Lemma 5 (`lem:concat`) | "proved in [Got14]" | unproved there, as above | NP Lemma `ab-unencode` | open (U15) |
| FGL18 §2 | random bipartite graphs have the required vertex expansion | true with high probability; no explicit family with `δ < 1/16` is known | — | `ClassicalExpanderFamily` is a hypothesis |
| FGL17 Thm 12 | `p_ls = (2^{−h(α)} / ((d−1)(1+1/(d−2))^{d−2}))^{1/α}` | correct but conservative: the count of connected sets uses `K(d) = (d−2)(1+1/(d−2))^{d−2}`; any bound `(Δe)^{s−1}` gives a threshold of the same form | — | `card_connectedFinset_le` gives `(Δ e)^{s−1}`; the theorem with that constant is `SimpleGraph.prob_maxConnAlpha_ge_le_threshold` (E4) |
| FGL17 | syndrome errors "left for future work" | analysed in FGL18 | FGL18 | — |
| KP, text before Lemma 1 | a distance-`d` code corrects "up to `⌊d/2⌋`" errors | `⌊(d−1)/2⌋` | — | — |
| KP Thm 2 | threshold for maximum-likelihood decoding | The proof bounds the probability of a violating set `(s, m ≥ s/2)`, which is the minimum-weight argument. ML decoding inherits it only through optimality under independent noise. Under local stochastic noise ML has no such advantage | Gottesman Thm 3 restates it for minimum weight under local stochastic noise | `IsMinWeight.isClusterHalving` |
| KP, syndrome errors | sketch only (`z' = j(ℓ+1)`) | made rigorous in Gottesman Thm 4 (syndrome adjacency degree `z + 2c`) | Gottesman | `spacetimeΔ` |
| YK Prop 1 (line 215) | `p_L = exp(−O(2^L))` | `exp(−Ω(2^L))`: eq. `p_L` gives `p_L ≤ (p₀/p_th)^{2^L} p_th` | — | — |
| YK Thm `general_logical_error_rate` (line 2293) | for `[[n_l, k_l, 2t+1]]`, `t ≥ 1`: `p_l ≤ (p₀/p_th)^{(t+1)^l} p_th` | Proved only for `t = 1`: the filters and gadget conditions are given only for `t = 1` (the statement itself says so), and the general-`t` recursion `p_l ≤ C(A(l), t+1) p_{l−1}^{t+1}` is not carried out. The hypothesis `n_l = exp(O(poly l))` is not used; what is used is the exRec bound. The sharp sufficient condition for a positive threshold with squaring is `∑_l 2^{−l} log A(l) < ∞` (NP Lemma `concat-threshold`: `log f(i) / ∏_{j<i} g(j) = O(i^{−2})`) | — | open (U2) |
| YK Thm `general_overhead` (line 2526) | "under the assumptions of Thms `general_rate`, `general_logical_error_rate`, with `n_l + O(1)` registers per level-`l` register" | The proof needs `∑ (n_l + c − k_l)/k_l < ∞`, which `∑ (n_l − k_l)/n_l < ∞` does not state. It follows for distance at least 3: the quantum Singleton bound gives `n_l − k_l ≥ 4`, so `∑ 1/n_l < ∞`, and `k_l ≥ n_l/2` eventually | — | U9: `ConcatOverhead.summable_add_sub_div_of_distGE` |
| YK §IV, Hamming logical operators (line 192) | "the same bit string" for `X̄_k` and `Z̄_k` | This needs a basis of `C_r / C_r^⊥` that is orthonormal for the dot product, which exists iff the induced form is not alternating. It holds because the all-ones word lies in `C_r` (every row of `H_r` has even weight `2^{r−1}`) and has odd weight `2^r − 1`. The step is left to the citation | — | U5: `BinaryHamming.basis` |
| YK magic-state gadget (Fig. `preparation_magic`) | the `2K` operators of eq. `H_stabiliziers` "specify" the state | They generate a group of rank `K + 1` on `2K` qubits, so they do not specify the state in general. They do specify it under the single-fault hypothesis, which leaves one of `A`, `B` fault-free, and that is all the `t = 1` condition needs. The argument is correct but narrower than its wording | — | — |
| YK gadgets, general | level-`l` gadgets are level-`(l−1)` circuits | The magic-state gadget contains the level-`l` two-register Clifford abbreviation expanded into level-`l` gadgets, which are themselves level-`(l−1)` circuits. The nesting is well founded, but `G(l)` must count it (eq. `depth_magic` does) | — | — |
| NP, `main2.tex` line 303 | Gottesman, FGL and YK "assume the locally-stochastic Pauli noise model" | YK v3's model (line 47 of the supplement) allows arbitrary channels at faulty locations | — | the tower uses Pauli noise (`pauliModel`) |
| NP Claim `thm:yk-sim` (main-proof line 704) | YK's gadgets with register fault paths | stated as a "claim (modified version of YK)", without a proof in NP | — | — |

Whether a 2014–2025 paper discharged each of Gottesman's conditions:

| Condition | Status |
|---|---|
| (i)–(iii) | satisfied by hypergraph-product expander codes (Tillich–Zémor, cited by Gottesman) |
| (iv), efficient | FGL18, for `δ < 1/16` vertex expansion |
| Residual local-stochastic clause | FGL18 Thm 6 (conditionally); jointly, TKY and NP |
| Ancilla preparation (`lem:concat`) | NP; TKY appendix |
| Zero classical time | removed by YK, TKY, NP |
| Sequential-time restriction | removed by YK, TKY, NP |

**Chain status of Gottesman's Main Theorem 1** (1310.2984v3, line 150), link by link:

1. *Code family*, conditions (i)–(iii): **restricted**. `GoodLDPCFamily` (growth `n(m+1) ≤ γ n(m)`, `d / log n → ∞`); the hypergraph-product instance takes the expander family as a hypothesis (`ClassicalExpanderFamily`, `hgp_constant_overhead_threshold`).
2. *Decoding data errors*, Thm 3: **done** for minimum weight (`IsClusterHalving.prob_logicalFail_le_of_ldpc`, `IsMinWeight.isClusterHalving`). The efficient decoder is **restricted**: LTZ's small-set-flip on `hgp H₁ H₂`, threshold `(2eD)^{−k}` (`CSSCode.sum_ssfDecoder_hgp_fail_le`); α-percolation is available separately (`SimpleGraph.exists_alphaPercolation_threshold`).
3. *Noisy syndromes*, Thm 4 and condition (iv): **restricted**. Bit-flip extraction circuit, `T` rounds, spacetime cluster-halving decoder (`prob_logicalFail_circuit_le`, `blockFail_circuit_le`); single-shot small-set-flip on faults placed on data qubits and syndrome bits (`SmallSetFlip.residual_rounds_isLocalStochastic`), and on the bits left by the bit-flip extraction circuit under circuit noise (`CircuitMemory.memory_residual_rounds_circuit`; for `hgp H₁ H₂`, `CSSCode.hgp_memory_circuit`, below the explicit threshold `hgpMemoryThreshold > 0`, which depends on the cluster radius `d`).
4. *Residual clause* (the output of error correction is local stochastic, jointly with the other faults): **restricted** for small-set-flip (joint form, rate `2^V s`, `SmallSetFlip.residual_isLocalStochastic`; under circuit noise after any number `T` of rounds, rate `memResRate D k` independent of `T` and of `p`, `CSSCode.hgp_memory_circuit`); **open** for the spacetime decoder of Thm 4 (U12, U16).
5. *Extraction circuit*, §5: **restricted**. The threshold conditions are proved (`GottesmanConditions.exists_threshold`, G8); the rates `p_P`, `p_B` are not derived from a cat-state circuit (G7); the bare one-ancilla circuit spreads faults boundedly (`isLocalStochastic_inducedWeight`), and its data and syndrome-bit errors feed small-set-flip (`CircuitMemory.isLocalStochasticSet_dataSet`, `isLocalStochasticSet_syndQubits`). Bit-flip sector only.
6. *Logical gates by teleportation with encoded ancillas*, §6: **open** (G9).
7. *Ancilla preparation* by a concatenated code and unencoding, §6 (FGL18 Lemma 5): **open** (G10, U15). The concatenated tower exists (`Gadgets.Certificate.toleratesRate`, `Steane.steane_toleratesRate`); the unencoding gadget does not.
8. *Composition* over blocks and rounds, §7: **restricted**. `circuit_constant_overhead_threshold` assumes that the protocol is exact whenever every block-round avoids `blockBad`; that hypothesis carries links 4, 6 and 7. `CSSCode.hgp_composed_tv_le_of_memory` (non-asymptotic, quantum expander codes) asks at the wait stages only that the small-set-flip memory gadget succeed, an event whose failure probability `T n/(eD) (1/2)^d / (1 − 1/2)` is proved, with no transversal readout and no cluster condition there; the gate stages keep the exactness hypothesis for an arbitrary bad family, which carries links 6 and 7 and the hand-off of the memory residual to the next stage (link 4).
9. *Overhead and location count*, §7: **restricted** (`physQubits ≤ (2κ/R) W` with `κ` free, G11); classical depth **open** (G12).
10. *Factories*: **restricted** (`constant_overhead_with_factories`; factory success and independence are hypotheses, G13).

Links 3–5 are now joined for small-set-flip (`FT/ConstantOverheadMemory.lean`): `isLocalStochastic_inducedWeight` composed with `SmallSetFlip.residual_rounds_isLocalStochastic` gives the memory gadget `CSSCode.hgp_memory_circuit`, and `FT/ConstantOverheadMemoryStages.lean` uses it at the wait stages of the composition (`CSSCode.hgp_composed_tv_le_of_memory`). Its threshold depends on the cluster radius `d` (the constants of BE-17), so a threshold uniform over a code family needs `d` fixed, and then the failure bound grows with `n`. The next unproved links are 6 and 7 (teleported gates and the preparation and unencoding of their ancillas), the use of the memory residual by the following gate stage, and an asymptotic form of the composition with a block-independent threshold.

## Per-paper items

### Gottesman 1310.2984v3

| # | Item | Hypotheses | Status | Library |
|---|---|---|---|---|
| G1 | Def: local stochastic (adversarial) noise; per-type rates (lines 115–117) | `P[S ⊆ F] ≤ ∏ p` | done | `IsLocalStochastic` (`FT/Noise/LocalStochastic.lean`), `AdvNoise` |
| G2 | Main Thm conditions (i)–(iii): `(r,c)`-LDPC, `k_i/n_i → R`, `0 < n_i − n_{i−1} < n_{i−1}^β` | — | restricted: the library has `n(m+1) ≤ γ n(m)` (`jump_le`) and adds `d / log n → ∞` (`d_growth`) | `GoodLDPCFamily` |
| G3 | Main Thm 1 (line 150): `η k/R` qubits, TV `ε`, for `f(k)`-location sequential circuits, `f = o(g(n^α))` | (i)–(iv), zero-time classical computation, fresh ancillas, long-range gates | restricted: code-capacity version and circuit version with gadget exactness assumed; a non-asymptotic circuit version whose wait stages are small-set-flip memory gadgets with proved failure probability; no teleportation and no classical depth | `gottesman_constant_overhead_threshold`, `circuit_constant_overhead_threshold`, `CSSCode.hgp_composed_tv_le_of_memory` |
| G4 | Lemma 2: clusters of size `s` containing given vertices, `e^{t−1}(ze)^{s−t}` (from AGP) | degree `z` | restricted: the one-vertex form `(Δe)^{s−1}`; the cover form exists but was not compared with `e^{t−1}(ze)^{s−t}` | `card_connectedFinset_mem_le`, `card_clusterCover_le` |
| G5 | Thm 3 (line 188): minimum-weight decoding, `n_i (p/p₀)^{d_i/2}`, `p₀ = (2ze)^{−2}` | adversarial local stochastic data noise, perfect syndrome | done | `IsClusterHalving.prob_logicalFail_le_of_ldpc`, `peierlsThreshold` |
| G6 | Thm 4 (line 214): repeated noisy syndromes, `T = d_i`, thresholds `p₀ = p_f = (2z'e)^{−4}`, `p₁ = p₂ = (192 z'^5 e^6)^{−2}`, residual rate `p₀/3` | local stochastic `(p̃, p, q)` | restricted: logical failure for a concrete bit-flip extraction circuit and the spacetime decoder; residual clause open for that decoder, proved for small-set-flip on the same circuit (rate independent of `T`, BE-17 constants) | `prob_logicalFail_circuit_le`, `blockFail_circuit_le`, `CSSCode.hgp_memory_circuit` |
| G7 | §5 Shor syndrome extraction with cat states; `p_P`, `p_B`, `p_D = √p_P/(1−p_B)`, `q = max(2p_P^{1/(c+1)}, 2p_B/(1−p_B))` | — | restricted: bare one-ancilla extraction with induced rate `(K p)^{1/(c+1)}`; Gottesman's rate formulas are stated as functions with `2^{(c+1)/2} p_P/(1−p_B) ≤ p_D q^{(c+1)/2}` (`GottesmanConditions.pow_le_pD_mul_q_pow`, `le_q`) but not derived from a circuit | `extRate`, `isLocalStochastic_inducedWeight` |
| G8 | §5 conditions `2p₀/3 + (B+4)p < p₀`, `p₀/3 + 2(B+4)p < p₀` | — | done: both conditions are `3(B+4)p < p₀`, and for any `A, B, c, r, s, l` and positive `p₀, p₁, p₂` there is `p_T > 0` below which `p_D < p₁`, `q < p₂` and both conditions hold, with `p_P, p_B, p_D, q` as printed. Local fix `docs/paper-gaps/gottesman_threshold_conditions.tex` | `GottesmanConditions.exists_threshold`, `cnot_condition_iff`, `magic_condition_iff` (`FT/ConstantOverheadConditions.lean`) |
| G9 | §6 Knill teleportation of logical gates with encoded ancillas | — | open (assumed through `runComposed`) | `FT/GateTeleportation.lean` has unencoded teleportation identities only |
| G10 | §6 ancilla preparation by concatenation and unencoding (lines 449–502) | — | open (gap; see table) | — |
| G11 | §7 overhead: `n_i < (k/R)(log …)^{−(a+1)}`, `η k / R` qubits | — | restricted: `physQubits ≤ (2κ/R)W` with `κ` free | `gottesman_constant_overhead_threshold` |
| G12 | §7 location count and classical depth `O(h(2k^{α'}) + log log(k/ε))` | — | open | — |
| G13 | factories for teleported gates | — | restricted: factory success and independence are hypotheses | `constant_overhead_with_factories` |
| G14 | §§2–3: polylog overhead of concatenated and surface codes, for comparison | — | done (library extras) | `concatenated_overhead_ge_polylog`, `surfaceCode_overhead_tendsto_atTop`, `constant_overhead_beats_polylog` |
| G15 | hypergraph-product codes satisfy (i)–(iii) | expander base family | restricted: the base family is a hypothesis | `hgp_constant_overhead_threshold`, `ClassicalExpanderFamily` |
| G16 | §8 hyperbolic and other families; constant-time remarks | — | excluded: discussion, no theorem | — |

### Fawzi–Grospellier–Leverrier 1808.03821v1

| # | Item | Status | Library |
|---|---|---|---|
| F1 | local stochastic noise with parameters `(p, q)` on qubits and syndrome bits | restricted: one rate on combined spacetime bits | `isLocalStochastic_stageBits`, `IsLocalStochastic` |
| F2 | quantum expander codes (hypergraph product of a `(γ, δ)` vertex-expanding biregular graph) | restricted: product and Tanner graph done; expansion is a hypothesis | `hgp_self_of_linearIndependent`, `Stabilizer/HGPTannerGraph.lean`, `ClassicalExpanderFamily` |
| F3 | Thm 1: `η k` qubits, depth `O(f(k))`, `O(k f(k))` locations | restricted: inefficient decoder | `hgp_constant_overhead_threshold` |
| F4 | Algorithm 2 (small-set-flip with parameter `β`), constants `β₀ = 1−8δ`, `β₁ = 1−16δ` | restricted: the decoder is LTZ's (apply a flip of maximal ratio while some flip lowers the syndrome weight), not the `β`-threshold variant; the noisy-syndrome analysis uses only its stopping condition, which is the case `β = 0`, giving `β₁ = 1 − 16δ` | `SmallSetFlip.decoder`, `CSSCode.exists_residual_hgp` (`Stabilizer/SmallSetFlip{,Noisy}.lean`) |
| F5 | Thm 5 (`thm:stoc`), Thm 6 (`thm:correction`): conditioned on success (prob. `1 − e^{−Ω(√n)}`), residual error local stochastic with rate `K p_synd^{1/c₀}` | restricted: Thm 5 for `Z`-errors with threshold `(2eD)^{−k}`, `k = 1 + (Δ₁+Δ₂) max(Δ₁,Δ₂)`, failure exponentially small in the adversarial radius; Thm 6 for the generic decoder in joint (not conditional) form, residual support of rate `2^V s` with `p ≤ s^V`, `V = ⌈d²(eD)^d⌉`, and over `T` rounds with a rate independent of `T`, also for the bits left by the bit-flip extraction circuit under circuit noise (`Z`-errors of `hgp H₁ H₂`, explicit threshold depending on `d`); constants crude (BE-17 of `docs/paper-gaps/breuckmann_eberhardt_errata.tex`) | `CSSCode.sum_ssfDecoder_hgp_fail_le`, `SmallSetFlip.residual_isLocalStochastic`, `SmallSetFlip.residual_rounds_isLocalStochastic`, `CSSCode.hgp_memory_circuit` |
| F6 | Prop 7, Lemma 8 (robustness), Cor 9, Lemma 10, Lemma 11 (critical generator) | restricted: `Z`-errors, adversarial, LTZ decoder (`β = 0`): robustness `(1 − 8δ) N(e) ≤ 2 \|H e\|`, residual `(1 − 16δ) min(Δ₁,Δ₂) \|r\| ≤ 4 \|D\|`, critical generators | `CSSCode.robust_hgp`, `CSSCode.exists_residual_hgp`, `CSSCode.exists_subflip_hgp`, `CSSCode.peel_hgp`, `exists_critical_left_sharp` |
| F7 | Lemma 12 (locality of the decoder) | restricted: used inside the component argument (flips inside a separated set, syndrome next to it), not stated as a valid execution on the restricted input | `SmallSetFlip.flipWeightIn_run_le`, `SmallSetFlip.exists_add_decoder_noisy_of_sparse` |
| F8 | Def 13 (α-subset), Lemma 14, Prop 15 | restricted: Def 13 and Lemma 14 done; Prop 15 for the LTZ decoder with density `1/(1 + MΔ)` (flips of weight `≤ M`, columns of weight `≤ Δ`) in place of `2α₀`, inside the component argument | `IsAlphaSubset`, `SimpleGraph.maxConnAlpha`, `IsAlphaSubset.union_of_card_le` (`FT/Counting/AlphaPercolation.lean`), `SmallSetFlip.exists_add_decoder_noisy_of_sparse` |
| F9 | Def 16 (`𝓜(S)`), Def 17 (witness), Lemmas 18–19 | open (building block: `IsClusterCover`; the residual clause of F5 is proved by a different route, cluster neighbourhoods of syndrome errors, `SmallSetFlip.residualSupport`) | `ForMathlib/Combinatorics/ConnectedSetCount.lean` |
| F10 | Lemma 20 (α-percolation) | done: for every `α ∈ (0,1]` and degree bound `Δ ≥ 1` there is `p_th > 0`, and for `0 ≤ p < p_th` a constant `C`, with `P[MaxConn_α(E) ≥ t] ≤ C \|V\| (p/p_th)^{αt}` for every graph of degree `≤ Δ`, every local stochastic `E` of rate `p` and every `t ≥ 1` | `SimpleGraph.exists_alphaPercolation_threshold` (`FT/Counting/AlphaPercolation.lean`) |
| F11 | Lemma 21 (χ-colouring), Algorithm 3 (parallel SSF), Thm 22, Lemmas 23–26 | open (Lemma 21 in generic form: sets meeting at most `m` others split into `m + 1` classes of pairwise disjoint sets, `Finset.exists_disjoint_coloring_of_card_filter_le` in `ForMathlib/Combinatorics/GreedyColoring.lean`; the degree bound `χ − 1` of the conflict graph of quantum expander codes is not derived) | — |
| F12 | Lemma 5 (`lem:concat`) | open (gap) | — |
| F13 | §2 overview of Gottesman's scheme with expander codes | restricted, as G3 | — |

### Fawzi–Grospellier–Leverrier 1711.08351v2

| # | Item | Status | Library |
|---|---|---|---|
| E1 | Def 6, small-set-flip (perfect syndrome) | restricted: LTZ's decoder (maximal ratio among improving flips), not the `β`-threshold variant | `SmallSetFlip.decoder` |
| E2 | Prop 7: SSF corrects all errors of weight `≤ rβ/(1+β) · min(γ_A n_A, γ_B n_B)` | restricted: LTZ's radius `min(m₁, m₂)/(1 + 3 max(Δ₁, Δ₂))` (LTZ Thm 1, `δ < 1/6`), both error types | `CSSCode.add_ssfDecoder_hgp`, `CSSCode.add_ssfDecoder_hgp_both` |
| E3 | Prop 8 (locality), Def 9, Lemma 10, Prop 11 (`MaxConn_α ≤ t` ⇒ corrected) | restricted: Def 9 done; Prop 11 for the LTZ decoder at density `α = 1/(1 + MΔ)` (in place of `β/(1+β)`): an error supported in `Φ` is corrected when no connected set of at least `d ≤ W + 1` qubits has `\|C\| ≤ (1 + MΔ)\|C ∩ Φ\|`; locality inside the proof (as F7) | `SimpleGraph.maxConnAlpha`, `SmallSetFlip.add_decoder_mem_of_sparse` |
| E4 | Thm 12 (α-percolation threshold) | restricted: local stochastic part with threshold `p_α = (2^{−h(α)}/(eΔ))^{1/α}` in place of `p_ls` (count constant `eΔ` for `K(d)`), bound `\|V\|/(eΔ(1 − (p/p_α)^α)) · (p/p_α)^{αt}`, without the factor `1/(1 − 2^{h(α)/α}p)`; the independent-noise bound (`eq:probiid`) is open. Scope restriction `docs/paper-gaps/fgl17_alpha_percolation.tex` | `SimpleGraph.prob_maxConnAlpha_ge_le_threshold`, `SimpleGraph.prob_maxConnAlpha_ge_le`, `sum_powerset_alphaSubset_le` |
| E5 | Lemma 27, Cor 28 (connected-set counting) | done | `card_connectedFinset_le` |
| E6 | Thm 1: failure `≤ C n (p/p₀)^{C'√n}` for SSF | restricted: failure `≤ n/(eD) (2eD p^{1/k})^{min(m₁,m₂)+1}/(1 − 2eD p^{1/k})`, `Z`-errors, LTZ decoder, threshold `(2eD)^{−k}` | `CSSCode.sum_ssfDecoder_hgp_fail_le` |

### Kovalev–Pryadko 1208.2317v2

| # | Item | Status | Library |
|---|---|---|---|
| K1 | Lemma 1: disjoint clusters of weight `< d` are detectable | done | `IsClusterHalving.exists_halfFaulty_cluster_of_fail` |
| K2 | Lemma 2: exponential tail for `p < (z−1)^{−1}` (tree perimeter) | restricted: Peierls constant `(2eΔ)^{−2}` | `peierlsThreshold` |
| K3 | Thm 1: erasure threshold for power-law and logarithmic distance | restricted: Peierls constants | `ErasureDecoder.IsClusterHalving.prob_logicalFail_le_of_ldpc` |
| K4 | Consequence: rate bound (Delfosse–Zémor) | open: needs Delfosse–Zémor Thm 3.8 (the rate of a stabilizer code family correcting erasures at rate `p` is at most `1 − 2p`, a capacity bound) and the site-percolation threshold `p₀ = (z−1)^{−1}` of KP Lemma 2; no colouring is involved | — |
| K5 | Thm 2: depolarizing threshold `4p₁(1−p₁) = p₀²(1−p₀)^{2(z−2)}` | restricted: minimum weight, Peierls constant | `IsMinWeight.isClusterHalving` |
| K6 | syndrome-error sketch | restricted, as G6 | `spacetimeΔ` |

### Yamasaki–Koashi 2207.08826v3

Line numbers refer to `main_file.tex`.

| # | Item | Hypotheses | Status | Library |
|---|---|---|---|---|
| Y1 | Setting (line 536): local stochastic, per-location rates, arbitrary channels; parallel operations; faultless classical computation with nonzero runtime; allocation and deallocation; no geometry | — | restricted: Pauli noise in the tower; no allocation or width | `pauliModel`, `IsLocalStochastic` |
| Y2 | binary quantum Hamming codes `Q_r = CSS(C_r, C_r)`, `[[2^r−1, 2^r−1−2r, 3]]`, `r ≥ 3` | — | done | `BinaryHamming.css`, `BinaryHamming.numLogical_css`, `BinaryHamming.distance_css`, `BinaryHamming.reindex_css_three` |
| Y3 | concatenated `Q^{(L)}` with interleaving, `[[∏N_{r_l}, ∏K_{r_l}, 3^L]]` | — | restricted: CSS codes; distance as lower bound `≥ 3^L` (Local fix) | `BinaryHamming.ykCode`, `BinaryHamming.card_ykCode`, `BinaryHamming.numLogical_ykCode`, `BinaryHamming.distGE_ykCode`, `CSSCode.interleave` |
| Y4 | Thm `general_rate` (line 898): `∑(n_l−k_l)/n_l < ∞` ⇒ rate `> ∏ k_l/n_l > 0` | — | restricted: CSS codes, distance `≥ d^L` (U4) | `CSSCode.ConcatData.card_iterate`, `CSSCode.ConcatData.numLogical_iterate`, `CSSCode.ConcatData.distGE_iterate`, `ConcatRate.tprod_le_rate`, `ConcatRate.tprod_lt_rate` |
| Y5 | `η_∞ < 36`; space factor 1163 (Fig. `space_overhead`) | — | excluded: numerics (a certified bound is possible but low value) | — |
| Y6 | compilation (line 917): registers, abbreviations, on-demand operations, `(K^{(L)}+1)`-edge colouring of each depth-one layer | — | open (colouring step only, with `2K − 1` colours in place of Vizing's `K + 1`, which changes only the constant of eq. `level_L_time`: `SimpleGraph.exists_edgeColoring_of_degree_le`, `ForMathlib/Combinatorics/GreedyColoring.lean`; Scope restriction `docs/paper-gaps/yk22_edge_coloring.tex`); registers, abbreviations and on-demand operations open | — |
| Y7 | FT conditions: ideal decoder, `0`/`1`-filters (interleaved: weight ≤ 1 per lane) | `t = 1` | restricted: frame side per logical qubit of a block (`RGadgets.frame_of_lanes`, `RGadgets.RCertificateT.isLaneFT`); the noiseless law of a register with `K > 1` is derived from per-gadget logical data (`RGadgets.IsLogical.law`, `IsLogical.SupportedIn.recordsIdeal`), which is derived from tableau certificates (`RGadgets.RTableauCert0.isLogical`, `RTableauCert0.supportedIn_of`, `RGadgets.RTableauCertT`); the frame fields for register gadgets of self-dual CSS codes are proved generically (`CSS.rcertificate`) | `Gadgets.IsFT`, `Frag.isFTEC_of_single`, `RGadgets.RCertificateT`, `RGadgets.isLaneFT_of_certificateT`, `RGadgets.RLogicalCertT.toRCertificateT` |
| Y8 | measurement gadget, Hamming decoder of depth `O(log N_r)` | — | restricted: one block, one logical | `Gadgets.meas_of_decoder` |
| Y9 | transversal `H`, CNOT, CZ, Pauli gadgets | — | restricted: CZ is not a `Kind`; Paulis go to the frame | `CSS.gate_transversal` |
| Y10 | initial-state preparation with verification and one rerun | — | open: adaptive | — |
| Y11 | Knill EC gadget | — | open in the tower | — |
| Y12 | Clifford-state preparation with flag verification | — | open | — |
| Y13 | two-register Clifford abbreviation (gate teleportation), depth `O(log N^{(l)})` | — | restricted: unencoded teleportation identities | `FT/GateTeleportation.lean` |
| Y14 | Clifford on `2N` registers with `O(N²)` two-register gates | — | open | — |
| Y15 | `R_y(±π/4)` abbreviation by magic-state teleportation | — | restricted: `T`-gate identity only | `magicStateT` (`FT/GateTeleportation.lean`) |
| Y16 | magic-state preparation with `H`-stabilizer verification | — | open | — |
| Y17 | exRec size `[8(N_{r_l}+8) + 4(N_{r_{l+1}}+8)(3N_{r_l}+2)] G(l)`, `A(l) ≤ 2^{αl}` | `G(l) = poly(N_{r_l})` | restricted: the arithmetic is proved, `G(l) ≤ a N_{r_l}^b` gives exRec size `≤ 70 a 2^{(b+2)(l+2)}` and `C(S, 2) ≤ 2^{αl}` with `α = 6(log₂(70a) + b + 2)` for `l ≥ 1`; the exRec count of the level-`l` gadgets is a hypothesis. Scope restriction `docs/paper-gaps/yamasaki_koashi_general_threshold.tex` | `FTQCLean.Tower.ykExRecFactor_mul_le`, `choose_two_le_of_ykExRec` (`FT/Tower/Register/YKExRec.lean`) |
| Y18 | level-`l` circuit is local stochastic, `p_l ≤ A(l) p_{l−1}²` | FT gadgets at level `l` | restricted: holds per level with a constant independent of the circuit | `Gadgets.levelReduces_compile` |
| Y19 | recursion `2^{g(l)} p_l ≤ (2^{g(l−1)} p_{l−1})²`, `g(l) = α(l+2)`, `p_th ≥ 2^{−2α}`; poly variant `g = α(l²+4l+6)`, `p_th ≥ 2^{−6α}` | — | done | `two_rpow_mul_le_of_rec`, `le_threshold_of_rec_le_two_rpow_mul`, `le_threshold_of_rec_le_two_rpow_sq` |
| Y20 | Thm `general_logical_error_rate` | see error table | restricted: `t = 1`; from the abstract level-reduction interface, from certificates of the levels (U3), and with no hypothesis only for the fixed code `Q_4` at every level on registers (constant `A = 2299440`, accuracy `\|C₀\| (2299440 p)^{2^L} / 2299440`, threshold `1/2299440`), not for the family `Q_{r_l}` with `r_l` growing | `totalVariationDistance_out_ideal_le_of_le_two_rpow_mul`, `exists_threshold_of_summable_log`, `totalVariationDistance_out_ideal_le_reg_of_le_const`, `Hamming.Q15.regLevelCompile_totalVariationDistance_out_ideal_le`, `Hamming.Q15.exists_level_regLevelCompile` |
| Y21 | `L_M = Θ(log log(M/ε))` from `p_L ≤ ε/(C W D L²)` | — | done (explicit inequalities, U10) | `ConcatOverhead.rate_le_of_two_pow_mul_log_ge`, `ConcatOverhead.log_add_le_two_pow_mul` |
| Y22 | space overhead `11(N_{r_1}/K_{r_1}) ∏(N_{r_l}+10)/K_{r_l} (1 + K^{(L)}/M) = O(1)` | — | restricted: qubit-count arithmetic (U9); for the fixed code `Q_4` the counts of the compiled circuits: `7^L` logical qubits on `15^L` data qubits per register (rate `(7/15)^L`, so the data overhead `(15/7)^L` is unbounded for a fixed code), `15 \|Q\| + 210 \|Loc\|` qubits after one level (`30` ancillas per rectangle, `90` per error correction, fresh for every rectangle), at most `15^L \|Q\| + 210 L 891^L \|Loc\|` qubits and `891^L \|Loc\|` locations after `L` levels; no ancilla reuse, so not the width of eq. `space_overhead` (U8) | `ConcatOverhead.spaceFT_le`, `ConcatOverhead.exists_spaceFT_le`, `Hamming.Q15.card_lanes_eq_rate_mul`, `Hamming.Q15.card_compile_q`, `Hamming.Q15.card_regLevelCompile_q_le`, `Hamming.Q15.card_regLevelCompile_loc_le`, `CSS.rectBound_le` |
| Y23 | time overhead `exp(O(log² log(M/ε)))`; `exp(O(log log · log log log))` for `r_l = ⌈β log₂ l⌉` | — | restricted: depth factors in `L` (U10) | `ConcatOverhead.hamming_depthFactor_le`, `ConcatOverhead.prod_hammingN_le_of_le_logb` |
| Y24 | Thm `general_overhead` | see error table | restricted: arithmetic only (U9, U10) | `ConcatOverhead.summable_add_sub_div_of_distGE`, `ConcatOverhead.exists_spaceFT_le` |
| Y25 | Props 1–2 (main) | — | restricted: accuracy, threshold `2^{−2α}` and constant data-qubit overhead of the Hamming tower `r_l = l + 2` from register certificates of the levels and exRec sizes `≤ a 2^{b r_l}`, both hypotheses (the exRec sizes are discharged for the gadget data built from the instruction lists, `Hamming.exists_level_of_cssData`, `a = 148`, `b = 2`) (no `Q_r` gadget set constructed for the tower; for `Q_4` alone the one-level register statement `Hamming.Q15.levelReduces` holds with no hypothesis, the single-fault checks being proved (`Hamming.Q15.singleFault`), and iterates to every level of the fixed-code tower `r_l = 4` with threshold `1/2299440` (`Hamming.Q15.regLevelCompile_totalVariationDistance_out_ideal_le`, `Hamming.Q15.exists_level_regLevelCompile`, `Hamming.Q15.regLevelCompile_toleratesRate`), without constant overhead (Y22); noiseless register law derived from tableau certificates `RGadgets.RTableauCert0`); for register CSS gadgets the exRec constant is explicit, `a = 4 + 6 c` for preparation and EC fragments of at most `c 2^{b r_l}` locations | `Hamming.totalVariationDistance_out_ideal_le`, `Hamming.exists_level`, `Hamming.exists_card_data_le`, `Hamming.exists_level_of_logical`, `Hamming.exists_level_of_tableau`, `Hamming.exists_level_of_css`, `Hamming.exists_level_of_cssData` |
| Y26 | runtime counterexample for LDPC protocols (eq. `growing_runtime`) | — | done (U11) | `WindowedNoise.isLocalStochastic_weight_natCeil`, `WindowedNoise.sum_weight_faulty_wait` |
| Y27 | threshold improvements (Steane or surface code below the Hamming levels; postselection) | — | excluded: discussion | — |

### Tamiya–Koashi–Yamasaki 2411.03683v2

| # | Item | Status | Library |
|---|---|---|---|
| T1 | Def, local stochastic Pauli model (line 551) | done | `IsLocalStochastic`, `pauliModel` |
| T2 | Defs, single-shot decoding (Gu et al.), with thresholds for reducing errors, log-time decoding (lines 1130–1222) | open | — |
| T3 | Assumption (line 1258): non-vanishing-rate CSS LDPC family with both decoders, `D_i = Θ(N_i^γ)`, `N_i − N_{i−1} ≤ N_{i−1}^β` | restricted (no decoders; multiplicative growth) | `GoodLDPCFamily` |
| T4 | FT conditions for qLDPC gadgets, with width and depth constants (lines 1279–1316) | open | — |
| T5 | Thm, threshold with constant space and polylog time (line 1668) | open | — |
| T6 | Def, incomplete circuits and δ-reducibility with failure flag `m` (lines 1934–1950) | restricted: δ = 0 | `LevelReduces` |
| T7 | Lemma, transitive rule (line 1985) | restricted: δ = 0 is composition of `LevelReduces` | `LevelReduces` |
| T8 | Lemma, extension rule (line 2090) | open | — |
| T9 | Lemma, condition for reducibility (line 2240) | open | — |
| T10 | Lemma, reducibility of rectangles (line 2517) | open | — |
| T11 | Appendix Thm, open-circuit threshold for concatenated Steane codes (line 3485) | restricted: closed circuits with classical output | `Steane.steane_toleratesRate` |

### Nguyen–Pattison 2411.03632v2

| # | Item | Status | Library |
|---|---|---|---|
| N1 | Thm `main-result-concat` (constant space, `log^{1+o(1)}` time, `O(1)` classical time per step, arbitrary CPTP faults) | open | — |
| N2 | Lemma, constant-depth qLDPC encoding (`state-prep.tex` line 32) | open | — |
| N3 | Lemma `ab-unencode`, concatenated-code unencoding (line 71) | open (U15) | — |
| N4 | Lemma `concat-threshold` (`magic-states.tex` line 463): `W_i = (f(i) W_{i−1})^{g(i)}`, condition `log f(i) / ∏_{j<i} g(j) = O(i^{−2})` | done: `W_i ≤ (β W_0)^{∏_{j≤i} g(j)}` for some `β > 0`, with `f, g > 0` and the printed `O(i^{−2})` condition. Local fix `docs/paper-gaps/nguyen_pattison_concat_threshold.tex` | `NPConcat.exists_W_le`, `NPConcat.W_eq` (`FT/Threshold/NPConcatThreshold.lean`) |
| N5 | Claim `thm:yk-sim` | open; not proved in the source | — |
| N6 | weight-enumerator formalism, adaptive circuits, faults | restricted: enumerators of bad sets | `LevelReduction.enumerator` |
| N7 | qLTC single-shot decoder, sheaf complexes, stabilizer and magic distillation | excluded: outside this ledger's target (constant-overhead threshold theorems); revisit after U13 | — |

## Yamasaki–Koashi from the concatenation tower

### What the tower proves already, and the gap

`levelReduces_compile` is one level of reduction, and its constant `C(exRecBound G, 2)` does not depend on the circuit. Composing it over **different** gadget sets is therefore immediate in principle. What is missing is the iteration: `toleratesRate_iterate` and `totalVariationDistance_out_ideal_le_of_levelReduces` fix one `G` and one `c`.

YK's code changes with the level, and its exRec bound grows as `A(l) ≤ 2^{αl}`. Their argument (§V) is exactly "apply the one-level reduction with `A(l)` and solve the recursion". The quantum and Pauli-frame part of the tower carries over unchanged. The generalization is bookkeeping plus a new recursion lemma.

### Which YK gadgets fit `Gadgets`/`Certificate`

**Fit**, modulo multiple logical qubits per block:

- transversal `H` and CNOT (`Kind.H`, `Kind.cnot`);
- `wait`;
- the transversal measurement with a classical decoder (`meas_of_decoder`);
- Pauli gates and teleportation Pauli corrections. These need no physical gates: the Pauli frame absorbs them (`track`, `ecTrack`), and this removes YK's on-demand Pauli operations;
- the synchronization waits of eq. `G_l_def`, which are extra `wait` locations in the fragments and enter only through `exRecBound`.

**Fit after a small extension.** CZ: add a `Kind`, or compile it as `(1 ⊗ H) CNOT (1 ⊗ H)`.

**Fit only if the preparations fit.** The Knill EC gadget (Fig. `error_correction`) is non-adaptive given its `|0̄⟩` preparations, because its correction is a Pauli and goes to the frame.

**Do not fit:**

1. **Preparation with verification and one rerun** (initial, Clifford and magic states). It is adaptive: which register carries the output depends on the verification outcome. `Frag` is a fixed list of locations with no branching. A redesign to decode-and-track (as `CSS.Checks.ruleZero` does for Steane) is not YK's gadget, and for growing `r` its fault tolerance is unproved: an error on the verifier copy would be misattributed to the data.
2. **Two-register Clifford abbreviation with on-demand `U_C`.** The Clifford is chosen at run time and is not uniform across lanes.
3. **`R_y(±π/4)` abbreviation and magic-state preparation.** These are non-Clifford. The correction `HZ` is a Clifford, not a Pauli, so it is not frame-trackable. The tableau layer (`Tableau/*`) is stabilizer only.
4. **Multiple logical qubits.** The tower has `lx lz : Symp B →ₗ F2`, one logical qubit. `Q_r` has `K_r = 2^r − 1 − 2r` logical qubits, and YK's level-`l` register has `K^{(l)} = ∏ K_{r_j}` lanes interleaved over `N_{r_l}` lower registers.
5. **Space.** `EncQ` gives every rectangle fresh ancillas, and YK's dormant registers are time-shared. Any constant-space statement needs the number of qubits in use at one time.

### Generalization the tower needs, in order

1. **Level-dependent iteration** (units U1–U3). Take a sequence of gadget sets `G : ℕ → Gadgets` with certificates. Define the tower top-down, as YK compile (level `L` first, the physical level last):

   `towerCompile G 0 C₀ = C₀`, `towerCompile G (L+1) C₀ = towerCompile G L ((G (L+1)).compile C₀)`.

   Read off this way, the physical circuit is `(G 1).compile (… ((G L).compile C₀))`. The reduction from the physical level uses `G 1` first, with rate `q_1 = c_1 p²`, where `c_l := C((G l).exRecBound, 2)`. The step needs the same hypotheses as `levelReduces_compile`, since well-formedness is preserved by `IsWellFormed.wellFormed_compile`.
2. **Recursion arithmetic** (U2). `c_l ≤ 2^{αl}` gives `q_L ≤ 2^{−α(L+2)} (2^{2α} p)^{2^L}`. In general, `∑ 2^{−l} log c_l < ∞` gives `p_th > 0` (NP's lemma).
3. **Registers with lanes** (U7). A block carries `K` logical qubits. Kinds act uniformly on lanes: `H^{⊗K}`, `CNOT^{⊗K}`, `measZ^{⊗K}`, `prep0^{⊗K}`. The logical maps become `Symp B →ₗ (Fin K → F2)`. The level-`l` lane set is `Λ_l = Fin K_{r_l} × Λ_{l−1}`, interleaved as in YK eq. `k_Q_l`. The `1`-filter is "weight ≤ 1 in every lane".

   Lane uniformity is exactly what transversal gadgets of a self-dual CSS code with a dot-orthonormal logical basis provide (U5). It makes the frame and tableau layers lane-wise, so the existing single-fault reduction (`Frag.isFTEC_of_single`) applies per lane, with one fault touching at most one position of every lane's block.
4. **Width** (U8). Define the width of a `Frag` (qubits in use at a step) and a compile with ancilla reuse.
5. **Adaptive and non-Clifford gadgets** (U17). These require a fault model on adaptive circuits (QICLean's `Circuit` already has `step L next`), non-Pauli frames, and post-selection. This is the remaining distance to YK Props 1–2 in full.

### Precise theorems to target

**Target A** (U3). This is the YK threshold for `t = 1`, for non-adaptive stabilizer gadgets with one logical qubit per block.

Hypotheses:

- `G : ℕ → Gadgets` with `Γ : ∀ l, (G l).Certificate`;
- `c l := ((G l).exRecBound.choose 2 : ℝ)`, and some `α ≥ 0` with `∀ l ≥ 1, c l ≤ 2 ^ (α * l)`;
- `C₀` a well-formed circuit;
- `0 ≤ p < 2 ^ (−2α)`.

Conclusion: for every `L` and every adversarial Pauli noise `ν` on `pauliModel (towerCompile G L C₀)` with rates at most `p`,

`totalVariationDistance ν.out (pauliModel C₀).ideal ≤ |C₀| · 2^{−α(L+2)} (2^{2α} p)^{2^L}`.

This is YK Thm `general_logical_error_rate` for `t = 1`, restricted to non-adaptive stabilizer gadgets with one logical qubit per block, and with Pauli rather than arbitrary-channel faults.

**Target B** (after U5, U6). Target A instantiated with `G l` the CSS gadgets of `Q_{l+2}`, with the exRec bound computed uniformly in `r`. This gives a growing-code instance with threshold `2^{−2α}`, but still no constant overhead, because only one logical qubit per block is used. Status: the register form of Target A is done (`totalVariationDistance_out_ideal_le_reg_of_le_two_rpow`, with lane hypotheses; from certificates for one qubit per block); the Hamming gadgets (U6) exist only for `Q_4`, with the single-fault checks proved by kernel sweeps (`Hamming.Q15.singleFault`, `Hamming.Q15.levelReduces`); iterated at every level with the fixed code `Q_4` they give the threshold `1/2299440` with no hypothesis (`Hamming.Q15.exists_level_regLevelCompile`, `FT/Tower/LevelTower/Q15Register.lean`), which is the fixed-code case, not Target B. What a proof uniform in `r` needs is assessed in `docs/paper-gaps/yamasaki_koashi_registers.tex` (§ Uniformity in `r`).

**Target C** (after U7–U9). This is the stabilizer part of YK Prop 2. Lane-uniform register gadgets for `Q_{r_l}`, `r_l = l + 2`, simulate any circuit of lane-uniform Clifford layers (`H`, CNOT, measurements, waits) on `W` qubits within TV `ε`, with:

- width at most `c · W` for an absolute constant `c`;
- `L = O(log log (W D / ε))`.

Universal gates, the edge-coloured scheduling of non-uniform Cliffords, and `R_y` remain outside Target C.

## Units of work

Ordered by value over cost. Sizes: S (one file, under 300 lines), M (300–1000), L (over 1000 or several files). "Builds on" lists existing declarations.

| Unit | Source | Content | Target file | Builds on | Size | Deps | Status |
|---|---|---|---|---|---|---|---|
| U1 CO-LVL | YK §V (eq. `bound`); Gottesman Thm 10.4 | For a finite chain `N 0, …, N L` of noisy circuits with `LevelReduces (N (j+1)) (N j) q (c_j q²)` for all `q ≤ r_j`, where `r_L = p` and `r_j = c_{j+1} r_{j+1}²`: TV of level `L` from ideal is at most `|Loc 0| · r_0` | `FT/Threshold/LevelDependent.lean` | `exists_advNoise_zero_of_levelReduces`, `AdvNoise.totalVariationDistance_out_ideal_le_card_mul`, `LevelReduces` | S | — | done: `LevelReduces.trans`, `LevelReduces.chain`, `levelRate`, `totalVariationDistance_out_ideal_le_levelRate` (hypothesis at the rate `r_m` itself, which the `∀ q ≤ r_m` form implies) |
| U2 CO-REC | YK eqs. `bound`–`p_L`, poly variant (eq. `poly_overhead_threshold`); NP Lemma `concat-threshold` | (a) `q_l ≤ c_l q_{l−1}²`, `c_l ≤ 2^{αl}` ⇒ `q_L ≤ 2^{−α(L+2)}(2^{2α}q_0)^{2^L}`. (b) the `2^{α l²}` variant with `g = α(l²+4l+6)`. (c) `∑ 2^{−l} log c_l < ∞` ⇒ some `p_th > 0` with `q_L ≤ (q_0/p_th)^{2^L} p_th` | `FT/Threshold/LevelDependent.lean` | `iterate_sq_eq`, `thresholdRate` | S | — | done: (a) `le_div_two_rpow_of_rec_le_two_rpow_mul`, `le_threshold_of_rec_le_two_rpow_mul`; (b) `le_div_two_rpow_of_rec_le_two_rpow_sq`, `le_threshold_of_rec_le_two_rpow_sq`; (c) `exists_threshold_of_summable_log` (squaring only); general step `two_rpow_mul_le_of_rec`; combined with U1: `totalVariationDistance_out_ideal_le_of_le_two_rpow_mul`. Local fix `docs/paper-gaps/yamasaki_koashi_general_threshold.tex` |
| U3 CO-TOW | YK Thm `general_logical_error_rate` (`t = 1`) | `levelCompile` (the `towerCompile` above: `G L` applied first, `G 1` on the physical qubits, `G 0` unused; block types may differ between levels); Target A above | `FT/Tower/LevelTower.lean`, `FT/Tower/LevelTower/Steane.lean` | `Gadgets.levelReduces_compile`, `Gadgets.Certificate.isFT`, `IsWellFormed.wellFormed_compile` | M | U1, U2 | done (Target A, scope `t = 1`, non-adaptive stabilizer gadgets, one logical qubit per block, Pauli faults): `levelCompile`, `levelCompile_succ`, `levelCompile_const`, `levelReduces_levelCompile` (from any one-level reductions), `totalVariationDistance_out_ideal_le_levelRate_of_certificate` (`\|C₀\| · levelRate c p L` from `Γ : ∀ l, (G (l+1)).Certificate`, `C(exRecBound, 2) ≤ c`), `totalVariationDistance_out_ideal_le_of_certificate_of_le_two_rpow` and `toleratesRate_levelCompile_of_le_two_rpow` (`c_l ≤ 2^{αl}`, threshold `2^{−2α}`), `exists_threshold_levelCompile_of_summable_log`, bounded constants `toleratesRate_levelCompile_of_le_const`, size `card_levelCompile_loc_le` (`∏ rectBound (G l)`); constant Steane family `Steane.levelCompile_toleratesRate` recovers `1/183921` |
| U4 CO-RATE | YK Thm `general_rate` | parameters `[[∏n_l, ∏k_l, ≥ d^L]]` of a concatenation; `∑(n_l−k_l)/n_l < ∞` ⇒ `∏_{l≤L} k_l/n_l ≥ ∏_{l≥1} k_l/n_l > 0`; instances `r_l = l+2` and `r_l = ⌈β log₂ l⌉`, `β > 1` | `Stabilizer/ConcatenationRate.lean` | `StabCode.DistGE.concat`, Mathlib `Multipliable` / `tprod` lemmas | S | — | restricted: rate part done (`ConcatRate.tprod_pos`, `tprod_le_rate`, `tprod_lt_rate`, `exists_pos_le_rate`; instance `r_l = l + 2`: `hamming_tprod_pos`, `hamming_tprod_le_rate`); parameters `[[∏n_l, ∏k_l, ≥ ∏d_l]]` of the interleaved concatenation of CSS codes done in `Stabilizer/InterleavedConcatenation.lean` (`CSSCode.interleave`, `numLogical_interleave`, `distGE_interleave`, `ConcatData.iterate`, `card_iterate`, `numLogical_iterate`, `distGE_iterate`; κ = 1 case `toStabCode_interleave_unit` equals `StabCode.concat`); Hamming family `BinaryHamming.exists_pos_le_rate_ykCode`; non-CSS codes and the instance `r_l = ⌈β log₂ l⌉` are open. Notes `docs/paper-gaps/yamasaki_koashi_general_rate.tex` |
| U11 CO-WAIT | YK threshold section, eq. `growing_runtime` | The windowed model (exactly one fault per qubit per window of `⌈1/p⌉` steps, uniform in the window, windows independent) is local stochastic with rate `p`. A wait of `T ≥ ⌈1/p⌉` steps puts a fault on every qubit with probability one | `FT/Noise/WindowedNoise.lean` | `IsLocalStochastic`, `faultWeight` | S | — | done: `WindowedNoise.isLocalStochastic_weight`, `isLocalStochastic_weight_natCeil`, `sum_weight_faulty_window`, `sum_weight_faulty_wait_of_window_le`, `sum_weight_faulty_wait` (`T ≥ 2m − 1` for unaligned waits). Local fix `docs/paper-gaps/yamasaki_koashi_windowed_noise.tex` |
| U9 CO-SPACE | YK §VII, eqs. `level_L_space`–`space_overhead_conclusion`; Thm `general_overhead` | `11⌈W/K^{(L)}⌉ N_{r_1} ∏_{l≥2}(N_{r_l}+10) ≤ c W` uniformly in `L` once `K^{(L)} ≤ W`. Lemma: distance ≥ 3 and `∑(n_l−k_l)/n_l < ∞` ⇒ `∑ c/k_l < ∞` (via quantum Singleton) | `FT/Overhead/ConcatenatedOverhead.lean` | U4, `Quantum/Code/Singleton.lean` | S | U4 | done (arithmetic): `ConcatOverhead.summable_add_sub_div_of_add_four_le`, `summable_add_sub_div_of_distGE` (via `StabCode.singleton_bound`), `spaceFT_le`, `exists_spaceFT_le`. Register compilation and width not formalized. Local fix `docs/paper-gaps/yamasaki_koashi_general_overhead.tex` |
| U10 CO-TIME | YK eqs. `L`, `D_FT`, `improved_time_overhead` | Choice `L = ⌈log₂(log(C W D/ε)/log(p_th/p)) + O(log L)⌉`; depth factor `K^{(L)} log N^{(L)} ∏ poly(N_{r_l}) = exp(O(L²))` for `r_l = l+2`, and `exp(O(L log L))` for `r_l = ⌈β log₂ l⌉` | `FT/Overhead/ConcatenatedOverhead.lean` | `exists_level_tvDist_le_and_card_le` (pattern) | S | U2 | done (explicit inequalities): `ConcatOverhead.rate_le_of_two_pow_mul_log_ge`, `log_add_le_two_pow_mul`, `exists_eight_mul_le_two_pow_mul`, `hamming_depthFactor_le` (`s a^L 2^{(1+b)s}`, `2s = L(L+5)`, `two_mul_sum_Ico_add_two`), `prod_hammingN_le_of_le_logb` (`(2L^β)^L`); the composition into one `D_FT/D` bound in `M/ε` is not stated |
| U5 CO-QHAM | YK §IV (lines 636–916) | Binary quantum Hamming codes `Q_r = CSS(C_r, C_r)`: self-orthogonality of the simplex code (weights `2^{r−1}`), parameters `[[2^r−1, 2^r−1−2r, 3]]`, `r ≥ 3`; existence of a dot-orthonormal basis of `C_r/C_r^⊥` (the all-ones word has odd weight); transversal `H` and CNOT act as `H^{⊗K}`, `CNOT^{⊗K}` in that basis | `Codes/Quantum/BinaryHamming.lean` | `IsHammingMatrix`, `hammingNorm_vecMul`, `minDist_ofCheck`, `CSSCode`, `CSSCode.IsSelfDual` | M | — | done: `BinaryHamming.css`, `isWeaklySelfDual_simplex`, `card_qubit`, `numLogical_css`, `distance_css`, `LinearMap.BilinForm.exists_orthonormal_of_not_isAlt`, `CSSCode.exists_orthonormal_of_isWeaklySelfDual`, `BinaryHamming.basis` (`lx = lz`), `transversalH_xbar`/`_zbar`, `CSSCode.LogicalBasis.transversalCNOT`, `reindex_css_three` (`Q_3` = Steane). Notes `docs/paper-gaps/yamasaki_koashi_general_rate.tex` |
| U8 CO-WIDTH | YK §II (allocation, eq. `space_overhead`) | Width of a `Frag` (maximum number of qubits in use at one step); a compile that reuses gadget ancillas; `width (compile C) ≤ (|B| + a) · width C` with `a` the ancillas of one rectangle and two ECs | `FT/Tower/Width.lean` | `Gadgets.compile`, `EncQ`, `rectOrder` | M | — | open: `Frag` has no time-step structure and every rectangle uses fresh ancillas; only the data-qubit bound `card_data_le_mul_card_lanes_hamming` is proved |
| U16 CO-DELTA | TKY Defs `incomplete circuits`, `delta-reducibility`; Lemmas transitive, extension, condition for reducibility | `δ`-reducibility with failure flag; transitive rule (`δ + δ'`); extension rule; reduction of `LevelReduces` as the `δ = 0` case | `FT/Threshold/DeltaReduction.lean` | `LevelReduces`, `LevelReduction`, `IsLocalStochastic.sum_le_prod_of_disjoint_witness` | M | — | open |
| U12 CO-RESID | Gottesman Thm 4 (residual clause); FGL18 Thm 6 | For a cluster-halving decoder on a code-capacity problem, a witness bound `P(S ⊆ E_res ∧ no logical failure) ≤ (c' p^{1/2})^{|S|}` for every set `S` of qubits, with explicit `c'` depending on the degree. The bound is stated jointly, not conditionally on success | `FT/Counting/PeierlsResidual.lean` | `IsClusterCover`, `card_clusterCover_le`, `IsClusterHalving.exists_halfFaulty_cluster_of_fail` | M | U16 (for use downstream) | open |
| U14 CO-PERC | FGL17 Def 9, Thm 12; FGL18 Def 13, Lemma 20 | α-subsets; the number of connected α-subsets of size `s` through a vertex; `P(MaxConn_α ≥ t) ≤ n (p/p_ls)^{αt}` for local stochastic noise | `FT/Counting/AlphaPercolation.lean` | `card_connectedFinset_le`, `IsLocalStochastic.sum_card_inter_le` | M | — | done, with the threshold constant of E4: `IsAlphaSubset`, `SimpleGraph.maxConnAlpha`, `le_maxConnAlpha_iff`, `sum_powerset_alphaSubset_le` (Chernoff bound on the `α`-subsets of one cluster), `prob_maxConnAlpha_ge_le`, `prob_maxConnAlpha_ge_le_threshold` (FGL17 Thm 12 with `p_α`), `exists_alphaPercolation_threshold` (FGL18 Lemma 20). Scope restriction `docs/paper-gaps/fgl17_alpha_percolation.tex` |
| U6 CO-QHAMCERT | YK Fig. `preparation_0`, `error_correction`; Target B | `CSS.Checks` for `Q_r` uniformly in `r` (no `decide`), with one logical qubit used, and `exRecBound ≤ poly(2^r)` | `FT/Tower/CSS/Hamming.lean` | `CSS.certificate`, `CSS.Data`, U5 | L | U3, U5 | restricted: the register gadgets of any self-dual CSS code with several logical qubits are defined (`CSS.rgadgets`), and every frame field of their tableau certificate is proved generically (`CSS.rcertificate` in `FT/Tower/Register/CSS.lean`) from code-specific checks `CSS.RChecks` and a fault-free certificate `RGadgets.RTableauCert0`; the exRec bound is proved from fragment sizes (`CSS.exRecBound_le`, `CSS.exRecBound_le_mul_two_pow`, `Hamming.exRecBound_le_of_css`: `a = 4 + 6 c`). Partial instance for `Q_4` (`FT/Tower/Hamming/Q15{Code,Decoders}.lean`): the code on `Fin 15`, a logical basis of weight `1 mod 4` (`Q15.lvec`, `Q15.hammingNorm_lvec`), its register encoder (`CSS.renc`, `Q15.add_lword_mem_iff`, `Q15.renc_isometry`), and the decoders of the seven logical qubits with their `RChecks` properties (`Q15.ruleDec`, `Q15.dec_add_mem`, `Q15.dec_logical`, `Q15.dec_add_of_le_one`, `Q15.distGE_code`). Instruction lists of the preparations and Steane EC for every `r` with sizes `≤ 10 · 4^r` and `≤ 24 · 4^r` (`Hamming.Gadgets.length_prepZero_le_four_pow`, `length_ecList_le_four_pow`). These lists are assembled into `CSS.Data` uniformly in `r` with rules and decoders as parameters (`Hamming.cssData`, `FT/Tower/Hamming/CSSData.lean`), with fragment sizes `≤ 10 · 4^r`, `≤ 24 · 4^r` (`Hamming.card_prepZero_loc_le`, `card_prepPlus_loc_le`, `card_ec_loc_le`), discharging the size hypotheses of the threshold with `b = 2`, `c = 24` (`Hamming.exists_level_of_cssData`). The fault-free certificate `RTableauCert0` of register CSS gadgets is reduced to Boolean checks on a wide numbering (`CSS.WNumbering.tableauCert0R`, `FT/Tower/Register/{LaneRef,RNumData,RNumCert}.lean`). Instance for `Q_4` with `K = 7` (`FT/Tower/Hamming/Q15{Rules,Num,Lists,Parities,ECRun,ECInput,ECCheck,Checks,WellFormed,Classes,SweepSplit,SweepOps,PrepSweep,PrepZero,PrepPlus,ECSweep,ECBasis,ECSingle,Register}.lean`): rules and decoders `Q15.rules : Hamming.Rules 4` with `sPow = 1` (`Q15.ruleZero`, `Q15.rulePlus`, `Q15.ruleEC` read through the classes of the check blocks and the syndromes; `Q15.data = Hamming.cssData 4 _ Q15.rules`), the wide numbering of all kinds `Q15.wnum`, the Boolean checks evaluated by the kernel (`Q15.kindOKR_q15`, about 190 s and 9.5 GB; `Q15.ecOKR_q15`, about 5 min in three modules: the run cut at literal intermediate tableaus about 155 s, the encoded input against a literal echelon form about 65 s, the detectors and the factorization about 90 s; well-formedness about 75 s), hence `RTableauCert0` (`Q15.cert0`), the `RChecks` (`Q15.rchecks`) with the logical operators, decoders, rules, distance and syndrome representatives proved, the register certificate `Q15.rcert : RTableauCertT 1`, `Q15.isLaneFT : IsLaneFT 1`, the exRec bound `Q15.exRecBound_le : exRecBound ≤ 2145`, and the one-level register statement `Q15.levelReduces` (rate `q` to `2299440 q²`). The single-fault checks of the preparation and error-correction fragments of `Q_4` (the fields of `Q15.SingleFault`) are proved, `Q15.singleFault`: by linearity of the propagated flips each reduces to the signatures of the single-qubit Paulis at every location, swept by `decide +kernel` in segments cut at literal operator lists (`Q15{ECSeg1..6,PrepZeroSeg1..3,PrepPlusSeg1..3}.lean`, each below 5 GB) and, for the fault-free action on the inputs, on a basis of input Paulis (`Q15ECBasis1..5.lean`, about 6.3 GB each); their well-formedness is checked by the kernel (`Q15.prepWF_zero`, `Q15.prepWF_plus`, `Q15.ecWF`). The fixed-code tower of `Q_4` at every level (`FT/Tower/LevelTower/Q15Register.lean`): accuracy `\|C₀\| (2299440 p)^{2^L} / 2299440` and threshold `1/2299440` with no hypothesis (`Hamming.Q15.levelReduces_regLevelCompile`, `Hamming.Q15.regLevelCompile_totalVariationDistance_out_ideal_le`, `Hamming.Q15.exists_level_regLevelCompile`, `Hamming.Q15.regLevelCompile_toleratesRate`), rectangle bound `891` (`CSS.rectBound_le`, `Hamming.Q15.rectBound_le`). Open: the single-fault checks generically in `r`, the rules and checks of `Q_r` for `r ≠ 4`, a logical basis of common weight mod 4 for `r ≡ 0, 3 (mod 4)`: for `r ≡ 1, 2 (mod 4)` none exists (`BinaryHamming.hammingNorm_mod_four_of_forall_eq`, `not_forall_hammingNorm_mod_four_eq`, `Codes/Quantum/BinaryHammingPhase.lean`), while a non-uniform pattern of `S` and `S†` acts as logical `S` on every lane for every `r ≥ 3` (`exists_I_pow_hammingNorm_mul_neg_one_pow_eq`) (Scope restriction in the note; the fields uniform in `r` and those that are finite checks are listed in its § Uniformity in `r`) |
| U7 CO-REG | YK §IV (registers, eq. `k_Q_l`), FT conditions (gadget section) | Register gadgets with `K` lanes: `Gadgets`/`Certificate` with `Fin K`-valued logical maps, lane-uniform kinds, interleaved compile, per-lane single-fault reduction; Target C | `FT/Tower/Register/*.lean` | `Gadgets`, `Frag.isFTEC_of_single`, `Tableau/*`, U3 | L | U3, U5, U8 | restricted: register layer done in `FT/Tower/Register/{Circuit,Compile,Tower}.lean`. Register circuits `RCirc κ Out` (lanes `κ`, product lane semantics `RCirc.out`, model `regModel`, frame reduction `RCirc.levelReduces_of_frame`); register gadgets `RGadgets μ` with lane readout, `compile` (lanes `μ × κ`), `RGadgets.IsLaneFT t` (the three lane hypotheses) and `IsLaneFT.levelReduces`; interleaved lanes `Lanes μ` (`card_lanes = ∏ K_l`), tower `regLevelCompile`, `levelReduces_regLevelCompile`, accuracy `totalVariationDistance_out_ideal_le_reg_of_le_two_rpow`, threshold `exists_level_reg_of_le_two_rpow` (`2^{−2α}`), polynomial exRecs `choose_two_le_two_rpow_of_le_mul_two_rpow` (`α = 6(log₂ a + b)`); data qubits `DataIdx`, `dataEmb` (injective), `card_dataIdx`, Hamming space bound `card_data_le_mul_card_lanes_hamming`. One qubit per block recovered: `Gadgets.toReg`, `CertificateT.isLaneFT_toReg`, `totalVariationDistance_out_ideal_le_reg_of_certificate`, `RCirc.ofCirc`, `levelReduces_regModel_ofCirc`. Noiseless half for `K > 1`: `RGadgets.IsLogical.law` (noiseless register law from per-gadget logical data on an encoder of `μ` logical qubits), `IsLogical.SupportedIn.recordsIdeal`, `RLogicalCertT.toRCertificateT`, `RLogicalCertT.exists_level` (`FT/Tower/Register/Noiseless*.lean`). Per-gadget logical data from tableaus: `RGadgets.RTableauCert0.isLogical`, `RTableauCert0.supportedIn_of`, `RGadgets.RTableauCertT.exists_level` (`FT/Tower/Register/{NoiselessTableau,TableauCertificate}.lean`). Bounded constants: `totalVariationDistance_out_ideal_le_reg_of_le_const`, `exists_level_reg_of_le_const`, `toleratesRate_regLevelCompile_of_le_const` (and the `IsLaneFT` forms; `FT/Tower/LevelTower/Register.lean`). Open: the only gadget set for `K > 1` is the `Q_4` instance of U6 (`Hamming.Q15.rcert`, `Hamming.Q15.isLaneFT`, with the single-fault checks proved, `Hamming.Q15.singleFault`; iterated at every level in `Hamming.Q15.exists_level_regLevelCompile`), the product semantics is not proved equal to the quantum circuit on `Q × κ`, lanes are uniform (no single-lane addressing). Note `docs/paper-gaps/yamasaki_koashi_registers.tex` |
| U15 CO-UNENC | Gottesman §6; FGL18 `lem:concat`; NP Lemma `ab-unencode`; TKY open-circuit Thm | Unencoding a level-`L` block of the Steane tower: EC and then a logical unencoder at each level; bad fault paths of weight enumerator `≤ c x` uniformly in `L`; output state with local stochastic Pauli error | `FT/Tower/Unencode.lean` | `Steane.steaneCertificate`, `Gadgets.compile`, `LevelReduction.enumerator` | L | U16 | open |
| U13 CO-SSF | FGL17 Def 6, Props 7–8; FGL18 Algorithm 2, Thms 5–6 | Small-set-flip decoder on hypergraph products of `(γ, δ)` vertex expanders: adversarial correction radius, locality, and (with U14) the random-error and single-shot statements | `Stabilizer/SmallSetFlip.lean` | `Stabilizer/HGPTannerGraph.lean`, `Stabilizer/QuantumExpander.lean`, `Classical/TannerDecoding.lean` | L | U14 | restricted: LTZ's decoder (`β = 0`) on `hgp H₁ H₂`, `Z`- and `X`-errors: adversarial radius (`add_ssfDecoder_hgp_both`), sparse fault sets at density `1/(1 + MΔ)` (`add_decoder_mem_of_sparse`), local stochastic threshold `(2eD)^{−k}` (`sum_ssfDecoder_hgp_fail_le`), noisy syndrome (`exists_residual_hgp`, `exists_add_decoder_noisy_of_sparse`), single shot with crude rates (`residual_rounds_isLocalStochastic`), in `Stabilizer/SmallSetFlip*.lean`; the parallel decoder (Algorithm 3, Thm 22) and FGL's constants are open |
| U18 CO-FACT | Gottesman §6; YK compilation | Discharge `hfact` and `hN` of `constant_overhead_with_factories` from the Steane tower and U15, and remove the product-measure (independence) hypothesis by a joint local stochastic bound | `FT/ConstantOverheadFactories.lean` | `constant_overhead_with_factories`, `prob_exists_servesBadly_le`, U15 | L | U8, U15, U16 | open |
| U17 CO-ADAPT | YK Figs. `preparation_0`, `preparation_clifford`, `preparation_magic`, `interblock_T` | Adaptive gadgets in the tower: one rerun after failed verification, classically controlled Clifford corrections, non-Pauli frames; the path to YK Props 1–2 | `FT/Tower/Adaptive/*.lean` | QICLean `Circuit` (`step L next`), U3, U7 | L | U3, U7 | open |
