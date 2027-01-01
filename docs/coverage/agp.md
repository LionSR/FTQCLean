# Coverage of Aliferis–Gottesman–Preskill by FTQCLean, and a plan for general `t`

## 1. Source and revision

**Source.** P. Aliferis, D. Gottesman, J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218v3 (source tarball of 21 October 2005; Quantum Inf.
Comput. 6, 97–165 (2006)). The LaTeX source is mirrored locally at
`References/arXiv/quant-ph-0504218/threshold_v3.tex` (2677 lines). That directory is git-ignored
and also holds the figures and agp.pdf. Line numbers below refer to this file and are written
l.NNN.

**Secondary sources** for the general-`t` statements. The first is D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (`References/Gottesman/QECCbook-2026.pdf`, draft of
31 March 2026), Chapters 10 and 14, cited as "Book". The second is AGP's own Sections 9 and 10.
Aliferis's thesis (quant-ph/0703230) and the postselection paper (quant-ph/0703264) were not
read for this audit; where they are mentioned, they are only pointed to.

**Revision audited.** FTQCLean working tree at caf6e73 (commit of 8 December 2026). Other
agents were editing `FTQCLean/FT/Tower/CSS/**` and `FTQCLean/FT/Tower/Codes/Steane/**` during the
audit, so statements in those directories were read but may since have moved.

**Method.** All of AGP was read, plus Book Chapters 10 and 14. For each AGP item the library was
searched by citation (`0504218`, `Aliferis`, Book theorem numbers) and by content, and the main
Lean statement was opened. Items marked *not opened* were accepted from module docstrings only.

**Status vocabulary.**

* **done**: a Lean statement whose hypotheses are those of the source or weaker.
* **restricted (R)**: done only under the named restriction R. Typical restrictions are `t = 1`,
  one-block circuits, the Pauli-frame model, bit circuits, or a per-level hypothesis.
* **open**: no Lean statement.
* **excluded**: heuristic or non-rigorous in the source.

AGP is a distance-3 paper (`t = 1`) except in §9, which sketches general `t`, and §10, which
gives an alternative proof for distance ≥ 5. Every place where AGP restricts to `t = 1` is marked
"AGP: t = 1".

## 2. Ledger

### §2 Level-1 simulation (l.154–l.330), AGP: t = 1

| AGP item | Status | Lean |
|---|---|---|
| Properties 0–4 of gadgets (l.224–230) | **done**, general `t`, in the Book's form (Defs 10.10–10.18) | `PassesFilter`, `Decodes`, `DistGE` in `FT/Gadget/FrameGadgets.lean`; `IsBlockGPP g V t`, `IsBlockGCP g V t w` in `FT/Tower/Gadgets/FrameGadget.lean`; `IsECRP`/`IsECCP`/`IsFTEC V t` in the same frame layer |
| Lemma 1, exRec-Cor at level 1 (l.295; proved only for `t = 1`) | **done**, general `t`, one exRec in Hilbert space | `IsFTGate.rec_correct`, `IsFTPrep.rec_correct`, `IsFTMeas.rec_correct` (`FT/Gadget/ExRec.lean`, implicit `{t}`); `exRec_correct_on_avoiding` (`FT/Gadget/ThresholdTheorem.lean`, takes the hypothesis `#(Φ ∩ R) ≤ t`) |
| `P_fail ≤ L A ε²` (l.320) | **done**, general `t` | `exRec_t_bound`, `exRec_pair_bound` (`FT/Gadget/ThresholdTheorem.lean`); `levelReduces_ofExRec E t` (`FT/Gadget/ExRec.lean`) |

### §3 Concatenation (l.397–l.610), AGP: t = 1

| AGP item | Status | Lean |
|---|---|---|
| Good/bad k-exRec, and independence of bad (k−1)-exRecs (l.397; nested opening exRecs excluded, l.400, l.807) | **done** in the Book's per-level form (Procedure 14.1), general `t`. AGP's definition is recursive over all levels at once. The library reduces one level at a time, and truncation plays the role of "independent". The two definitions are not literally the same, but give the same recursion | `FT.truncBad E t` (later bad exRecs removed), `exists_disjoint_witness_truncBad`, `LevelReduction.ofExRec E t` |
| Lemma 2: `ε^(k) ≤ ε₀ (ε/ε₀)^{2^k}`, with `ε₀⁻¹` the number of pairs | **done** (abstract tower) | `totalVariationDistance_out_ideal_le_of_levelReduces_sq`† gives `|C₀|·(cp)^{2^l}/c`; `toleratesRate_of_levelReduces_sq`† (`FT/Threshold/AccuracyTheorem.lean`) |
| Definition of correctness (l.431) | **done** (frame model and Hilbert space) | Hilbert: `Gadget.IdealDecodeCorrect`, `HilbertStrip.CorrectOn`; frame tower: the frame correction `corrU … = 0` of `FT/Tower/Gadgets/FrameReduction.lean` |
| exRec-Cor (l.504), Lemma 3 (good ⇒ correct, l.587) | **done**, general `t`, for one-block circuits and for the multi-block Pauli-frame tower given `IsFT t` (gadget certificates producing `IsFT t` exist only for `t = 1`) | one-block: `FT/ExRec/Generic`, `LocatedProtocol.goodCorrect_mal`; multi-block frame: `MBProtocol.goodCorrect_mal` (general `t`, *not opened*); tower: `Gadgets.corrU_eq_zero` (`IsFT t`, `DistGE V (2t+1)`) |
| Lemma 4: a good circuit gives the ideal answer (l.594) | **restricted**: Book Lemma 14.5 / Theorem 14.2 form | tower: `sim_of_frame` (`FT/Tower/Gadgets/Reduction.lean`, generic in the bad set) together with `Gadgets.hframe_of_isFT` (general `t`, from `IsFT t`); bit circuits, any `t`: `BitTower.exists_sim`; CSS circuits: `CSSTower.exists_run_x` (`t = 1`); Hilbert one-block: `HilbertStrip.StripSim.Realization.simReal` (correctness assumed) |
| Property 0′, ancilla preparation (l.603), and the remark that it extends to `t` (l.607) | **done** as PPP/PCP with target `T` (general `t` in the definitions) | `IsPPP`, `IsPCP`; tower field `Gadgets.IsFT.prep` (`IsFT t`) |

### §4 Theorem 1 (l.642), AGP: t = 1

| AGP item | Status | Lean |
|---|---|---|
| `δ ≤ 2 P_fail` | **done**. AGP's `δ` is an L1 distance, which is twice the total variation distance (TV); Lean bounds TV directly | `Gadgets.statDist_out_ideal_le_iterate` (`FT/Tower/BitCircuit/Threshold.lean`, general `t`, bound `|C₀| p (c p^t)^{Σ_{j<l}(t+1)^j}`, `c = C(A,t+1)`); `_one` form `|C₀| p (c p)^{2^l − 1}`, `c = C(A,2)`; `Steane.totalVariationDistance_out_ideal_le` |
| Overhead `L* = O(L (log L)^{log₂ ℓ})` | **done** for the tower, general `t` (location count; growth `B = rectBound`) | `Gadgets.exists_level_totalVariationDistance_le_and_card_le` (`FT/Tower/Gadgets/Overhead.lean`, exponent `log_{t+1} B`, on `exists_level_tvDist_le_and_card_le`† of `FT/Gadget/GenericThreshold.lean`); abstract `t = 1`: `exists_level_totalVariationDistance_le_and_card_le` (`FT/Threshold/AccuracyTheorem.lean`); CSS tower size `CSSTower.card_tower_le` (`≤ 450^l`) |

### §5 The threshold dance (l.660–l.1070)

| AGP item | Status | Lean |
|---|---|---|
| Truncation and nonindependent pairs (l.803) | **done**, general `t` | `FT.truncBad` |
| *-decoder; `D M D⁻¹ = M_ideal ⊗ M_syn` (l.846–882) | **done** for one exRec; Book Proposition 14.3 / Corollary 14.4 | `HilbertExRec.exists_starIsometry_of_partialTraceRight_eq`, `Gadget.exRec_exists_starIsometry_of_good` (`FT/ExRec/StarPurification.lean`) |
| A bad exRec acts as a faulty 0-Ga, `F = D N D⁻¹` (l.928) | **restricted**. Frame model: multi-block, `t = 1` (tower) and any `t` (bit circuits). Hilbert space: one block with correctness of good exRecs as a hypothesis; several blocks with that correctness proved, for a code with a unitary \*-decoder and unitary locations (general `t`), and for the Steane code (`t = 1`) with Clifford+`T` locations or with preparations, measurements and Pauli feed-forward controlled by a noiseless classical memory | `LevelReduction.sim`; `HilbertStrip.StripSim.Realization.simReal`; `HilbertMB.BlockCode.mbSimP_simReal_out` with `mbSimP_correct'` (`FT/ExRec/Hilbert/PerBlockCode.lean`); `HilbertMB.Stab.steaneMBP_universal` (`FT/ExRec/Hilbert/PerBlockProtocol.lean`); `HilbertMB.CMLevelV.sim`, discharged by `HilbertMB.MemTower.QSpec.levelReduces_compile` (`FT/ExRec/Hilbert/Memory/Threshold.lean`) |
| Remark that the argument works at distance `2t+1` with "≤ t independent bad exRecs" (l.1069) | **restricted**: as in §9 below | — |

### §6 Benign and malignant sets (l.1077–l.1135)

| AGP item | Status | Lean |
|---|---|---|
| Benign/malignant (l.1077); revised goodness (l.1082) | **done** in the Pauli-frame model, one-block and multi-block; Hilbert benign for one exRec | `LocatedProtocol.Mal`, `MBProtocol.Mal`, `HilbertExRec.IsBenign` (`FT/ExRec/Malignant*.lean`, `FT/Gadget/PersistentEnvironment.lean`) |
| Recursion `ε^(k) ≤ A ε² + B ε³`, threshold `A' = ½A(1+√(1+4B/A²))` | **restricted**. Lean has the fixed point of the general malignant enumerator `∑ M_r p^r` and the truncated count `M_{t+1}p^{t+1} + C(A,t+2)p^{t+2}`. The closed form `A'` itself is not stated | `MalignantEnumerator.fixedThreshold`, `exists_fixedPoint` (`FT/Threshold/EnumeratorFixedPoint.lean`); `FT/Threshold/ThresholdValue.lean` (eq. 14.32, *not opened*) |
| Theorem 2, threshold from malignant pairs (l.1123) | **restricted**: abstract tower, and one-block or multi-block Pauli frame; **not** for the tower `FT/Tower` | `toleratesRate_of_enumerator_le`, `LocatedProtocol.malLevelReduces_of_enumerator_le`, `MBProtocol.malLevelReduction` |
| Nondeterministic ancillas, Bayes' rule (l.1130) | **done**, in the Book's corrected form (eq. 14.33 plus the all-rejected term) | `PostSelect.Layout.sum_bad_le`, `sum_bad_le_div`, `sum_bad_le_choose` (`FT/Gadget/MalignantCounts.lean`) |

### §7 Gadgets (l.1140–l.1420)

| AGP item | Status | Lean |
|---|---|---|
| Steane EC from encoded ancillas | **restricted** (`t = 1`, Steane code, frame model) | `FT/Tower/Codes/Steane/EC.lean`, `ECProof.lean` |
| Cat-state preparation and verification | **done**, *not opened* | `FT/Gadget/Cat/CatState.lean`, `FT/Gadget/Cat/VerifiedCatProtocol.lean`, `FT/Gadget/Hilbert/CatPreparation.lean` |
| Knill EC | *not opened* | `FT/Gadget/Hilbert/KnillCircuit.lean`, `FT/Knill/Postselection.lean` |
| Argument for property 0′ ("s faults ⇒ weight s", any `t`, l.1302–1318) | **done** for transversal gates and any `t` | `Frag.IsTransversal.weight_blockFrame_le_nFaults`, `isBlockGPP_GCP_of_transversal … t` (`FT/Tower/Gadgets/Transversal.lean`) |
| T-gadget / `|A_{π/4}⟩` | **restricted** (Hilbert space, Steane code, `t = 1`, arbitrary CP faults; the encoded magic ancilla ideal, followed by a fault location per qubit, its fault-tolerant preparation not constructed). The gadget satisfies GPP and GCP, its exRec (truncated or not) is correct, and it is a location of the multi-block simulation | `PauliFrame.TInjection.steaneT_isGa`, `tExRec_rectCorrect`, `truncTExRec_rectCorrect` (`FT/ExRec/Hilbert/Steane/TInjection.lean`); `HilbertMB.Stab.steaneT_isGaMB` (`FT/ExRec/Hilbert/Steane/MB.lean`); frame model `FT/Magic/Distillation/MagicM.lean`, `FT/ExRec/Magic.lean`, `FT/Gadget/Teleportation/GateTeleportation.lean` |
| CSS preparation | *not opened* | `FT/Gadget/VerifiedCSSPrep.lean` |

### §8 The [[7,1,3]] numbers (l.1430–l.1680), AGP: t = 1

All the arithmetic below was re-checked by hand during the audit: 142, 575, `C(575,3) = 31,519,775`, `A = 35,235`, `A' ≈ 36,108`, `A'' ≈ 36,511`, `ε₀ ≥ 2.739·10⁻⁵`; without storage 487 and 22,701; the `|A⟩` exRec 521, 2,330, 6,144, 6,713.

| AGP item | Status | Lean |
|---|---|---|
| Location counts of AGP's layout (1-EC 142, CNOT exRec 575, …) | **done** (for CSS / CNOT exRecs); **open** for `|A⟩` (`2330`). `FT/Tower/AGP/` formalizes AGP's layout for Steane CSS circuits alongside the Book's layout (`Steane7Counts`, `FT/Gadget/MalignantCounts.lean`) and the generic tower (`steane.exRecBound`) | `FT/Tower/AGP/`, `FT/Gadget/MalignantCounts.lean`, `FT/Tower/Codes/Steane/Threshold.lean` |
| Malignant-pair matrix α, `A = 35,235` | **done** | `AGP.cnt_listFig`, `AGP.support_mem_figPairs` (`FT/Tower/AGP/`) |
| **Theorem 3**: `ε₀ ≥ 2.73·10⁻⁵` | **restricted**: `1/38923 ≈ 2.569·10⁻⁵` (`AGP.statDist_le`, CSS circuits, Pauli faults; Born rule with classical control in `AGP.born_toleratesRate`, `AGP.born_statDist_le_of_static`). The printed `2.73·10⁻⁵` does not follow from the single measurement order (`docs/paper-gaps/agp_cnot_exrec_order.tex`). Universal gates (`H`, `S`, `T`) at this constant remain open | `FT/Tower/AGP/Threshold.lean`, `FT/Tower/AGP/BornThreshold.lean` |
| Depolarizing estimate `9.376·10⁻⁵` | **excluded** (AGP calls it non-rigorous) | — |

### §9 Higher distance (l.1686–l.1960)

| AGP item | Status | Lean |
|---|---|---|
| s-filters; syntactic properties 0–3 with `r, s ≤ t` | **done**, general `t` (definitions) | as §2 |
| Lemma 5: exRec-Cor at level 1, general `t` (AGP proves it for a one-qubit gate) | **done** for one exRec in Hilbert space, for one-block frame protocols, and in the tower from `IsFT t` (multi-block, block-wise filters) | `IsFTGate.rec_correct`, `FT/ExRec/Generic`, `BitTower.inv_step` (bits); tower: `Gadgets.corrU_eq_zero`, `Gadgets.hframe_of_isFT` |
| Badness: `t+1` independent bad exRecs | **done**, general `t` | `FT.truncBad E t` |
| `ε^(k) ≤ A (ε^(k−1))^{t+1}`, `A = C(|exRec|, t+1)`, `ε₀ = A^{-1/t}` | **done** (abstract) | `levelReduces_ofExRec`, `LevelReduction.levelReduces_choose`, `toleratesRate_of_choose`, `statDist_out_ideal_le_of_levelReduces`; `levelErr_succ_eq_self_iff` (`ThresholdValue`) |
| **Theorem 4** (general-`t` threshold, overhead exponents `log ℓ / log(t+1)`, `log d / log(t+1)`) | **restricted**. For the Pauli-frame tower it is proved for every `t` from gadget hypotheses with no per-level hypothesis (`IsFT t`, `DistGE V (2t+1)`, …), threshold `C(A,t+1) p^t < 1`, and with the location overhead `log B / log(t+1)`; the depth overhead is not stated. Unconditional `t = 2` instances are now proved for `[[17,1,5]]` (`FTQCLean.Tower.D5.toleratesRate_selLevel`, postselected ancillas at every level) and `[[25,1,5]]` (`BS5Tower.tower_statDist_le`), plus the `[[15,7,3]]` register tower (`FTQCLean.Tower.Hamming.Q15.regLevelCompile_toleratesRate`). Bit circuits: `BitTower`, every `t`. One-block quantum protocols: per-level hypothesis (`toleratesRate_of_lt_thresholdRate`) | `Gadgets.toleratesRate_iterate`, `Gadgets.statDist_out_ideal_le_iterate` (`FT/Tower/BitCircuit/Threshold.lean`); `Gadgets.totalVariationDistance_out_ideal_le_thresholdRate_pow`, `Gadgets.exists_level_totalVariationDistance_le_and_card_le` (`FT/Tower/Gadgets/Overhead.lean`); `FT/Tower/Codes/D5/Threshold.lean` |
| Malignant sets of size `t+1` (mentioned only) | **done** (frame) | `MBProtocol.Mal.lt_card` |

### §10 Alternative proof (Rec-Cor, Rec-Val, Rec-SemiCor, Lemma 6, Theorem 5)

**open.** No Lean declaration mentions Rec-validity or semicorrectness. The Aharonov–Ben-Or development (`FT/AharonovBenOr/`) formalizes AB-O's own rectangle argument (published Lemma 11, Definitions 23–24). It is related in spirit but is not AGP's Theorem 5.

### §11 Non-Markovian noise (l.2330–l.2660)

| AGP item | Status | Lean |
|---|---|---|
| Hamiltonian model `H = H_S + H_B + Σ H_SB,a` (l.2330) and the Local Noise definition `‖E(I_r)‖ ≤ η^r` (l.2377) | **done** in discrete form: the superset sums of fault-path operators are bounded by products of rates. The continuous-time discretization is not formalized | `IsLocallyBounded` (`FT/Noise/Models/Amplitude.lean`); `CoherentTower.CoherentNoise`; `FT/Hamiltonian/NonMarkovian/Model.lean` (*not opened*) |
| Lemma 7, inclusion–exclusion | **done** | `IsLocallyBounded.norm_sum_inter_eq_le`; `AmplitudeRep.hasRep_indicator` |
| Lemmas 8–9, the level map `η ↦ C·C(A,s)η^s` | **restricted** to one-block circuits with truncated exRecs (`StripCoherent`), where the level map carries an extra factor `ρ(1+2ρ)`. For multi-block bit circuits the exponent drops to `⌊(t+1)/2⌋`, so `t ≥ 3` is needed | `FT/Hamiltonian/NonMarkovian/LevelReduction.lean`; `CoherentTower.norm_sum_superset_ubad_le`, `mul_card_le_of_subset_ubad` (`FT/Tower/Coherent.lean`) |
| §11.3 overlapping rectangles | **restricted**. AGP's argument is incomplete (see §3 below). It is repaired for one-block circuits; multi-block circuits get only the halved exponent | as above |
| Accuracy `δ ≤ 2‖B‖ ≤ 2eLη^(k)` | **restricted** (bit circuits, `t = 3`) | `CoherentTower.wrongProb_tower_le`, `statDist_tower_le` |
| **Theorem 6** (`t = 1`, quantum circuits, threshold `η₀⁻¹/e` pairs) | **restricted**. Multi-block coherent Clifford towers and Gottesman's Theorem 15.5 for adaptive circuits of instruments under regular Hamiltonian noise on arbitrary stabilizer codes are now on `main`; AGP's specific `η₀⁻¹/e` malignant-pair constant and continuum discretization remain open | `FT/Tower/Coherent/Truncated.lean`, `FT/Tower/Coherent/Clifford/`, `HilbertMB.Kit.ACircuit.StabKit.threshold_hamiltonian_instrument` |
| Lemma 10 (malignant pairs, `η^(1) = Bη² + (C+1)C(A,3)η³`) | **restricted** (bit circuits) | `CoherentTower.norm_sum_superset_mbad_le` |
| §11.7, decoherence of the syndrome, `η₀⁻¹ = eM√N` | **excluded** (heuristic, no theorem) | — |

### What main proves, theorem by theorem, for general `t` and general noise

* **Abstract layer** (`FT/Threshold/Reduction/LevelReduction.lean`, `Threshold.lean`). General `t`. Inputs are a level reduction `q ↦ c q^{t+1}` at every level and threshold `c p^t < 1`. Outputs:
  * `ToleratesRate`;
  * the bound `|C₀| p (c p^t)^{Σ_{j<l}(t+1)^j}`;
  * the overhead form (`exists_level_tvDist_le_and_card_le`†, `FT/Gadget/GenericThreshold.lean`, any `t ≥ 1`; `exists_level_totalVariationDistance_le_and_card_le`, `t = 1`).
* **Hilbert exRec layer** (`FT/Gadget/ExRec.lean`, `FT/Gadget/ThresholdTheorem.lean`). General `t`, one exRec. Good (≤ `t` faults) implies correct (`IsFTGate.rec_correct`), and `truncBad`/`levelReduces_ofExRec` supply the counting `C(A,t+1)q^{t+1}`. There is no circuit-level tower here.
* **Pauli-frame tower `FT/Tower`.** For every `t`, gadgets with `IsFT t` for a code of distance `≥ 2t+1` (plus `IsFrameLogical`, `IsTracked`, `IsLogical`, `SupportedIn`, `IsWellFormed`) tolerate adversarial local stochastic Pauli noise below `C(A,t+1) p^t < 1` on every well-formed circuit (`Gadgets.toleratesRate_iterate`), with the AGP Theorem 4 overhead (`FT/Tower/Gadgets/Overhead.lean`). For `t = 1`, every gadget family with a `Gadgets.Certificate` satisfies these hypotheses, and the threshold is `1/C(A,2)` (`Certificate.toleratesRate`; Steane instance `steane_toleratesRate`, `p < 1/183921`). The model is Pauli faults in the frame semantics only.
* **CSS quantum tower** (`QuantumThreshold.lean`, `QuantumTower.lean`). Steane, `t = 1`. CSS circuits without H and S, with Born-rule outcomes and Pauli faults: `CSSTower.towerQ_born_statDist_le`, threshold `1/327645`.
* **Bit tower** (`BitThreshold.lean`). Repetition code, every `t`, classical bit circuits: `BitTower.levelReduction`, unconditional tower.
* **Coherent non-Markovian tower** (`Coherent.lean`). Bit circuits with arbitrary contractions on the support of a faulty location, plus a bath. Proves Book Theorem 15.5 with exponent `⌊(t+1)/2⌋`; instance `t = 3`, amplitude threshold `1/30000`.
* **One-block non-Markovian with truncation** (`FT/Hamiltonian/NonMarkovian/LevelReduction.lean`). Book Lemma 15.7 for `FT(C)` of a one-block circuit; Theorem 15.5 for a tower of such level reductions given as a hypothesis.
* **Hilbert level reduction** (`FT/ExRec/Hilbert/LevelReduction.lean`). One-block circuits with arbitrary isometries (Clifford and T), CP faults and a persistent environment. Lemma 14.5 and Theorem 14.6 hold given the correctness of good exRecs as a hypothesis.
* **Theorem 10.3** (`PersistentEnvironment.lean`). Pauli expansion of interactions with a persistent environment, per gadget property.
* **Malignant sets** (`ExRec/Malignant*.lean`). Theorem 14.6 and Theorem 14.7 with minimal malignant sets, one-block and multi-block, frame model.

## 3. Errors and imprecisions in the sources

### AGP

1. **Independence of bad exRecs (§3, l.397–l.420; Lemma 2).** "Independent" is defined informally, via truncation of the shared EC and exclusion of nested opening exRecs. Lemma 2's induction tacitly needs two facts: badness is monotone under the truncation, and the probability that two independent bad exRecs both occur factors into a product. Under adversarial local stochastic noise the second fact is not a product of probabilities; it is a bound on the sum over fault sets containing a disjoint union of witnesses. The Book's Procedure 14.1, and `FT.exists_disjoint_witness_truncBad`, supply exactly this. §9 measures independence "on the earlier k-ECGa", which agrees with §3 for `t = 1` but is not spelled out for overlapping chains of `t+1` exRecs.
2. **Postselection (§6, l.1130).** The Bayes-rule recursion conditions on acceptance and then treats the conditional bad events as independent. Conditioning on acceptance correlates them. AGP's later paper on postselection (quant-ph/0703264) addresses this. The Book's eq. 14.33 has a related gap, the case where every attempt is rejected (`FT/Gadget/MalignantCounts.lean`). The tower's postselected layer (`FT/Tower/Post/Threshold.lean`) uses the Book's repeat-until-success form with the exhaustion term `r b^{m+1}` and bounds sums over fault sets, so no conditional independence is used; the conditional form is derived only as a corollary (`statDist_condAccept_le_div`).
3. **Theorem 3 (§8).**
   * It assumes the CNOT exRec dominates. Only the CNOT and `|A⟩` exRecs are counted; the H, measurement and preparation exRecs are argued to be smaller, not counted.
   * "2.73·10⁻⁵" truncates the computed 2.739·10⁻⁵. This is conservative, hence harmless.
   * The overhead is random (repeated postselection), which Theorem 1 as stated does not allow for.
   * The bound `ε₀⁻¹ = C(A,2)` of §3 treats every pair as malignant. §6 refines this, but the refinement silently uses the truncated malignancy of overlapping exRecs (item 7 below).
4. **Lemma 5 (§9)** is proved for a one-qubit gate only. The two-block case needs the block-wise filters of Book Definitions 10.10–10.11, which AGP does not state.
5. **§11.3, overlapping rectangles, is incomplete.** Truncation is decided by the badness of *later* exRecs, so the event "exRec `j` is bad" is not local to the exRec of `j`. The product structure `E(I_r)` with `‖E(I_r)‖ ≤ η^r` therefore does not apply to it, and an operator sum over a larger set cannot be bounded by monotonicity. The library has a two-location counterexample for `t = 1` (`NonMarkovianLevel.badness_not_local`). It is repaired for one-block circuits by truncation chains; for multi-block circuits it is replaced by untruncated badness with exponent `⌊(t+1)/2⌋`.
6. **§11, other steps.**
   * The discretization of the Hamiltonian neglects `O(Δ²)` terms without a bound.
   * "The good part is correct" is applied to operators that are not trace preserving (the terms `E(I_r)`). This needs the linear extension of correctness, which is not stated.
   * Lemma 9 asks `C ≥ e^{(A−s)η}` while the level-`k` step uses `η^(k)`. This is harmless because `η^(k) ≤ η`, but it is unstated.
   * Theorem 6 is stated for `t = 1` only.
7. **Malignancy of truncated exRecs (§6, l.1082).** A pair malignant for a *truncated* exRec is taken to be counted among the malignant pairs of the full exRec. In the Book this is eq. 14.15, which does not follow from ECRP and ECCP for inputs outside the correction radius (`PauliFrame.twistedEC_not_ideal`). AGP's α-matrix count (§8) inherits this assumption; it is valid for codes whose covering radius is ≤ `t`, such as the perfect [[7,1,3]] code (`hasIdealFaultFreeEC_of_passesFilter`).

### Gottesman (Chapters 10 and 14)

* Procedure 14.1: "If t = 0, end" should read "If s = 0, end".
* Theorem 10.4 is proved only for distance 3 (`p_T = 1/C(A,2)`, recursion in `2^l`).
* Theorem 14.7's monotonicity step needs both truncated and untruncated malignant sets ("Book erratum" in `toleratesRate_of_enumerator_le`, `FT/ExRec/Malignant.lean`).
* Eqs. 10.28 and 10.31 drop the phases of Pauli products (`PersistentEnv.eq_10_31_counterexample`).
* Eq. 15.85 double-counts faults in shared EC gadgets (`FT/Tower/Coherent.lean`).
* Eq. 14.41: the factor should be `(1 − 280p)`, not `(1 − 282p)`.

## 4. Design: `FT/Tower` from `t = 1` to general `t`

**Status.** Units 1–13 of §6 are implemented (units 9–13: fault sets, additive gadgets at any `t`,
error correction and preparations from fault sets, syndrome-linear error correction with the
signature reduction, and `Gadgets.CertificateT t`; see §6). Units 1–8: §4.1 items 1 and 2 and the parametric lemmas of
§4.3 are now stated for general `t` (with `t = 1` forms `…_one` where a `t = 1` statement is used),
and the essentially single-fault items of §4.3 (`Certificate`, `CSS.Checks`, the `_of_single`
reductions, the Steane instance) remain `t = 1` and feed the general theorem at `t = 1`.

### 4.1 Where `t = 1` enters

The abstract layer (`LevelReduction`, `truncBad`, `levelReduces_ofExRec`, `toleratesRate_of_levelReduces`) and the gadget predicates (`IsBlockGPP/GCP`, `IsFTEC`, `IsPPP/PCP`) are already parametric in `t`. The constant `1` enters the tower at four kinds of place:

1. **Fixed parameters.**
   * The fields of `Gadgets.IsFT`;
   * `IsFrameLogical.dist : DistGE V 3`;
   * `lfr` (`Decodes V 1`);
   * `truncBad … 1` in every frame-reduction statement;
   * `q ^ 2` and `choose 2` in `Tower.lean`, `Reduction.lean`, `Compile.lean`, `GadgetTower.lean`, `Threshold.lean`, `Tableau/Threshold.lean`.
2. **Arithmetic closed by `omega`** on `… ≤ 1`: `count_le_one`, `cnt_ecOn_le_one`, `corrU_eq_zero_of_mid`, `corrU_eq_zero`.
3. **Genuine single-fault reductions:** `eq_zero_or_single_of_nFaults_le_one`, `induction_single`, `isECRP_of_single`, `isECCP_of_single`, `isPPP_PCP_of_single`. These remain true only because a branch with ≤ 1 fault is either fault-free or a single `Pi.single l p`.
4. **Code-specific certificates:** `Certificate`, `CSS.Checks` (`dist : DistGE 3`, `prepZero_single`, `ec_rp*`, `ec_cp*`), the Steane instance.

### 4.2 The `t`-independent lemmas (unchanged)

* `Circuit.lean`, `Propagation.lean`: `outFrame`, `flipIn`, `nFaults`, `Adm`.
* `Locality.lean`, `BlockFrames.lean` (`distGE_blockHat` is already in `d`), `Rectangles.lean`.
* `EffectiveFrame.lean`: `decFrames_add`, `decode_add_flip`, `IsTracked`.
* `Tracking.lean`, `Noiseless/*`, and `Tableau/*` except `Tableau/Threshold.lean`.
* `Compile.lean`: `exRec`, `exRecBound`, `card_exRec_le`, `ecOn`, `lead`.
* `Reduction.lean`: `out_eq_of_frame`, `sim_of_frame` (generic in the bad set).
* `TruncExRec.lean`: `pre`, `prev`, `mem_truncBad_cons`, `mem_truncBad_append`, `cnt`, `NextGood`.
* `SingleFault.lean`: `symp_add_self`, `outFrame_split`, `flipIn_split`, `outHom`, `flipHom`, `outFrame_of_basis`, `flipIn_of_basis`, `nFaults_single`, `isBlockGPP_GCP_of_out` (already takes `t`), `gateGadget_out`, `faultOut`, `passesFilter_blockHat_one`, `decodes_blockHat_one` (the `1` there is one block, not `t`).
* `ErrorCorrection.lean`: `ecOut`, `ecGadget`, `ecOut_add_of_mem_dual`.
* `Measurement.lean`: `readout_frame_of_decoder`.
* `Transversal.lean`: everything, including `isBlockGPP_GCP_of_transversal … t`.
* `FrameReduction.lean`: the constructions `corrU`, `corr`, `lam`, `effOut_eq_ecGadget`, the `comap_*` lemmas, `corrU_inl_of_nextGood`, `corrU_inr_of_nextGood`.

### 4.3 The `t = 1`-essential lemmas, by name

* **Parametric only** (the proof goes through with `t`, adding `+`/`≤ t` bookkeeping):
  * `Gadgets.IsFT`;
  * `IsFrameLogical.dist`, `lfr`, `IsFrameLogical.lfr_spec`;
  * `count_le_one`, `cnt_ecOn_le_one`;
  * `invariant`, `corrU_eq_zero_of_mid`, `input_decodes`, `input_gather`, `corrU_eq_zero`, `hframe_of_isFT`, `IsWellFormed.toleratesRate_iterate_of_isFT`;
  * `levelReduces_of_frame`, `levelReduces_compile_of_frame`, `levelReduces_compile`;
  * `toleratesRate_of_levelReduces_tower(_of_mem)` and `Tower.toleratesRate_iterate`;
  * `toleratesRate_iterate_of_frame`, `IsWellFormed.toleratesRate_iterate_of_frame`;
  * `Gadgets.toleratesRate_iterate`, `statDist_out_ideal_le_iterate`, `toleratesRate_iterate_of_tableauCert0`, `statDist_out_ideal_le_iterate_of_tableauCert0`†;
  * `meas_of_decoder`;
  * `isBlockGPP_GCP_of_single` (parametric when the tracked rule of the gate is additive);
  * abstract: `exists_level_totalVariationDistance_le_and_card_le`.
* **Essentially single-fault** (each now has a general-`t` counterpart, units 9–13; the names below
  are the `t = 1` front ends):
  * `eq_zero_or_single_of_nFaults_le_one`, `induction_single`;
  * `isECRP_of_single`, `isECCP_of_single`, `isFTEC_of_single`, `isPPP_PCP_of_single`;
  * `Certificate` (fields `ec_rp1`, `ec_cp0`, `ec_cp1`, `dec_dual`, `meas_single`) with `Certificate.isFT`, `Certificate.toleratesRate`, `Certificate.totalVariationDistance_out_ideal_le`;
  * `CSS.Checks`, `CSS.certificate`, `CSS.isFrameLogical (hd : DistGE 3)`, `CSS.meas_single`, `NumCert`;
  * the `Steane/*` instance.

  The tracked rules (the decoder applied to the syndrome record) are nonlinear functions of the record. So a check on single faults does not imply the check on fault sets of size `s ≥ 2`, as it does for the additive parts.

### 4.4 General-`t` statements (Lean sketches)

```lean
-- FrameGadget.lean
structure Gadgets.IsFT (t : ℕ) (V : Submodule F2 (Symp G.B F2)) (w T ideal) : Prop where
  ec : G.ecGadget.IsFTEC V t
  gate : ∀ k, ¬k.IsMeas → ¬k.IsPrep →
    IsBlockGPP (G.gateGadget k) V t ∧ IsBlockGCP (G.gateGadget k) V t (w k)
  prep : ∀ k, k.IsPrep →
    (G.prepGadget k).IsPPP (blockHat k.arity V) t ∧ (G.prepGadget k).IsPCP (T k) t
  meas : ∀ k, k.IsMeas → ∀ r e l φ, l ∈ Symp.dual (blockHat k.arity V) →
    Decodes (blockHat k.arity V) r e l → r + (G.measGadget k).faults φ ≤ t →
      (G.measGadget k).outcome 0 e φ = ideal k 0 l

-- FrameReduction.lean: `dist` leaves `IsFrameLogical`; it becomes a hypothesis
noncomputable def lfr (t : ℕ) (e : Symp G.B F2) : Symp G.B F2 :=
  if h : ∃ l ∈ Symp.dual V, Decodes V t e l then h.choose else 0
theorem lfr_spec (hd : DistGE V (2 * t + 1)) (hr : r ≤ t) (hl : l ∈ Symp.dual V)
    (h : Decodes V r e l) : lfr V t e + l ∈ V      -- uniqueness modulo V at radius t

-- TruncExRec.lean
theorem count_le (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L} (hL : L ∉ FT.truncBad (G.exRec C) t C.frag.order Φ) :
    ∑ i, cnt F₁ (G.lead C L _) + cnt F₁ (gateSet L) +
      ∑ j ∈ univ.filter (NextGood (FT.truncBad (G.exRec C) t C.frag.order Φ) L),
        cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t
theorem cnt_ecOn_le (hj : NextGood (FT.truncBad (G.exRec C) t C.frag.order Φ) L j) :
    cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t

-- FrameReduction.lean
theorem hframe_of_isFT (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec) (hC : C.frag.WellFormed)
    (hR : …) (Φ F₁) (hF : (G.compile C).frag.Adm Φ F₁) :
    ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧ …

-- Reduction.lean / Compile.lean
theorem levelReduces_of_frame (t : ℕ) … (hframe : … FT.truncBad E t …) (hA : ∀ L, #(E L) ≤ A)
    (hq : 0 ≤ q) :
    LevelReduces I (pauliModel C₁) (pauliModel C₀) q (A.choose (t + 1) * q ^ (t + 1))

-- FT/Tower/BitCircuit/Threshold.lean
theorem toleratesRate_iterate (hG : G.IsWellFormed) (hFT : G.IsFT t V w T ideal)
    (hd : DistGE V (2 * t + 1)) (hlog …) (hT …) … (C₀) (hC₀) (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p
theorem statDist_out_ideal_le_iterate … (hθ : (c : ℝ) * p ^ t ≤ 1) (l) (ν) (hν) :
    totalVariationDistance ν.out (pauliModel C₀).ideal
      ≤ #C₀.Loc * (p * ((c : ℝ) * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j)
  -- c = G.exRecBound.choose (t + 1)
```

**Proof of the invariant for general `t`.** This is Book Theorem 14.1. For a good truncated exRec at `L`:

1. `count_le` gives `Σ_i r_i + s_gate + Σ_{j next good} s_j ≤ t`, where `r_i` counts the leading EC of input block `i`.
2. The invariant gives that block `i` passes the `r_i`-filter (ECRP of that EC, `s ≤ t`), using `cnt_ecOn_le`.
3. Block-wise GPP/GCP with `Σ r_i + s_gate ≤ t` gives every output block decoding with radius `r := Σ r_i + s_gate` (the "exact count" lemma after `IsBlockGCP`).
4. ECCP with `r + s_j ≤ t` on each trailing EC of a next-good block gives `Decodes V t`.
5. `lfr_spec` with `DistGE V (2t+1)` identifies the logical frame.

The changes from the `t = 1` proof are the `omega` steps, which become linear arithmetic over the three sums, and `hfa.trans hc`, which becomes `≤ t`. Nothing in the frame-covariance argument (`decode_add_flip`, `IsTracked`) depends on `t`.

### 4.5 Replacing the single-fault reductions

A fault set of size ≤ `t` is a finite object: `F` with `nFaults F ≤ t` is `∑_{l ∈ S} Pi.single l (p l)` with `#S ≤ t` and `p l ≠ 0` supported on `op l`. Provide:

```lean
theorem Frag.forall_nFaults_le_iff {Pr} :
    (∀ F, P.Adm univ F → P.nFaults F ≤ t → Pr F) ↔
    ∀ S ∈ (univ : Finset P.Loc).powersetCard' (≤ t),
      ∀ p : S → nonzero Paulis on the support, Pr (∑ l ∈ S, Pi.single l (p l))
```

The count is `Σ_{s ≤ t} C(N, s) · 15^s` for two-qubit locations, where `N` is the number of locations of the gadget. Then:

* **Additive parts reduce to singles for every `t`.** `PassesFilter V r a → PassesFilter V s b → PassesFilter V (r+s) (a+b)`, and likewise for `Decodes`, since `weight` is subadditive. So these keep their single-fault certificates unchanged at any `t`:
  * transversal gates (already: `isBlockGPP_GCP_of_transversal … t`);
  * `meas_of_decoder` with `str` additive (`hammingNorm (str (flipIn 0 F)) ≤ nFaults F` from the singles, together with a decoder correcting `t` errors in place of `dec_dual`);
  * `isBlockGPP_GCP_of_single` with additive tracked rules.
* **Error correction (nonlinear).** Two routes:
  1. **Brute force** (`isECRP_of_faultSets`, `isECCP_of_faultSets`). Same hypotheses as `isECRP_of_single`/`isECCP_of_single`, with `h1` quantified over fault sets of size `s ≤ t` and ECCP over input errors of weight `r` with `r + s ≤ t`. The cost is `|S| · Σ_{s≤t} C(N,s)15^s` for ECRP and `Σ_{r+s≤t} C(n,r)3^r C(N,s)15^s` for ECCP.
  2. **Syndrome-linear EC** (`IsSynLinear`). Suppose `ecOut T e F = e + ρ F + corr (syn e + σ F)` with `ρ, σ` additive and `syn (corr u) = u`. This holds for Steane- and Knill-type EC that decode one syndrome. Then `e + corr (syn e) ∈ N(S)` and `corr u + corr (u + σ) ≡ corr σ (mod N(S))`, so ECRP reduces to the input-free check `∀ F, nFaults F ≤ t → PassesFilter V (nFaults F) (ρ F + corr (σ F))`. ECCP becomes the same check with the input error treated as faults at virtual input locations, radius `t`, target `0`. The pairs `(σ F, [ρ F])` form the **signature set**, which is contained in the `s`-fold Minkowski sums of the single-fault signatures. Checking the radius-`s` property on the `s`-fold sums is sufficient, because two singles at one location sum to a single, and filters are monotone in the radius. Signatures are deduplicated, and the filter test is a lookup in a table of coset-leader weights of `Symp/N(S)` (size `2^{n−k}`) and of `Symp/V` (size `2^{n+k}`).
  * **Preparations** (PPP/PCP with nonlinear verification rules): the same two routes.
* **Feasibility.**
  * `t = 1` (Steane): unchanged, a few thousand single checks.
  * `t = 2` (the [[17,1,5]] color code, `N` a few hundred): `C(N,2)·225 ≈ 10⁷` raw pairs. This is out of reach of `decide` on library definitions. It is feasible for a bit-packed kernel checker in the style of `FTQCLean/Cert/Checker.lean` (GMP `Nat.xor`, `decide +kernel`, tied to the library by an entrywise bridge). For CSS codes with CSS-type EC it is feasible after splitting into `X` and `Z` parts (3 labels per qubit instead of 15, and two independent half checks).
  * `t = 3` (Golay [[23,1,7]], `N ≈ 500`): `C(N,3) ≈ 2·10⁷` locations times `27` labels after the CSS split. This is borderline and needs the signature deduplication.

### 4.6 Bound, threshold, accuracy

* Level reduction: `q ↦ C(A, t+1) q^{t+1}`, with `A = exRecBound` (the largest rectangle plus two leading EC gadgets).
* Threshold: `p_th = C(A,t+1)^{−1/t}`. The hypothesis is `C(A,t+1) p^t < 1`, which is `toleratesRate_of_levelReduces` verbatim.
* Accuracy at level `l`: `|C₀| p (c p^t)^{((t+1)^l − 1)/t} = |C₀| p_th (p/p_th)^{(t+1)^l}`.
* Overhead: blow-up `B` per level and `l = ⌈log_{t+1}(log(|C₀|p_th/ε)/log(p_th/p))⌉` give size `O(|C₀| (log(|C₀|/ε))^{log B / log(t+1)})`. This is AGP Theorem 4, and needs a general-`t` `exists_level_totalVariationDistance_le_and_card_le`.

### 4.7 The `t = 1` results as corollaries

**User-facing theorems keep their statements verbatim.** These are `Certificate.toleratesRate`, `Certificate.totalVariationDistance_out_ideal_le`, `steane_toleratesRate`, `Steane.totalVariationDistance_out_ideal_le` and `toleratesRate_iterate_of_tableauCert0`, with hypotheses `C(A,2) p < 1` and bound `|C₀| p (C(A,2) p)^{2^l − 1}`. Each is proved from the general theorem at `t := 1`; `1 + 1 = 2`, `p ^ 1 = p` and `Σ_{j<l} 2^j = 2^l − 1` are discharged by `norm_num` and `Nat.geomSum_eq`†.

**Intermediate structures change shape.**
* `Gadgets.IsFT` gains an explicit `t`, written `IsFT 1` at the `t = 1` call sites.
* `IsFrameLogical` loses `dist`, and `DistGE V 3` becomes a separate hypothesis `DistGE V (2*1+1)`.
* `Gadgets.Certificate` stays as the `t = 1` single-fault front end and produces `IsFT 1`.
* `CSS.Checks.dist` stays `DistGE 3`.

No deprecated aliases are needed.

## 5. Non-Pauli and non-Markovian extensions

**What main has** (§2, last list):
* Theorem 10.3 per gadget;
* Hilbert level reduction for one-block circuits (correctness assumed);
* a coherent non-Markovian tower for bit circuits (exponent `⌊(t+1)/2⌋`);
* one-block truncated non-Markovian level reduction;
* the Born-rule CSS tower with Pauli faults;
* `HadamardNoGo`: the two-bit sampling semantics cannot carry `H`.

**Missing for AGP's Theorems 1 and 6 on the full Clifford tower:** a Hilbert semantics for `FT/Tower` circuits that includes `H` and `S`, and a lift from Pauli frames to arbitrary faults.

1. **Clifford semantics of `Circ`.** A Born-rule state-vector semantics of tower circuits, with a Gottesman–Knill bridge: for Pauli faults, the Born law of a Clifford circuit equals the frame law `pauliModel` pushed through the tableau, using `Tableau/Sound.lean`. This generalizes `BornBridge`, which covers CSS circuits only, and removes the `HadamardNoGo` obstruction because the bridge goes through the tableau, not the two-bit model.
2. **Non-Pauli, Markovian (CPTP faults on `Φ`).**
   * Expand each faulty location's Kraus operators in the Pauli basis, as in Book eq. 10.25 and `PersistentEnv.eq_sum_envCoeff`. The noisy channel of `FT(C)` on fault path `Φ` is then a sum, over pairs of Pauli fault configurations supported on `Φ`, of the corresponding two-sided operators.
   * `hframe_of_isFT` gives, *for each* Pauli configuration, logical faults supported on `truncBad … Φ`. That set depends only on `Φ`, not on the Pauli labels. So the decoded channel is a linear combination of channels of `C` faulty on `bad Φ`.
   * The frame correction (`corrU`) depends on the syndrome, so the decoding must keep the syndrome. This is the *-decoder of Proposition 14.3 (`StarPurification`), applied multi-block.
   * The new theorem is the Hilbert form of `hframe`: "`D ∘ N_Φ = (N₀ on bad Φ) ⊗ (syndrome map)`".
   * This is AGP Theorem 1 for arbitrary local stochastic channels, and Book Theorem 10.4 in full generality.
3. **Non-Markovian (`IsLocallyBounded`).** Combine (1) and (2) with the operator-valued level map.
   * The truncation chains of `FT/Hamiltonian/NonMarkovian/LevelReduction.lean` are stated on the line order of one-block circuits. Multi-block wiring has up to two successors per exRec, so a chain becomes a tree.
   * The geometric series picks up a branching factor of 2 per step, so the level map is roughly `C(A,t+1)(4eq)^{t+1}ρ(1+2ρ)`.
   * Whether truncation chains close for DAG wiring is not settled in the sources. AGP §11.3 hand-waves it, and the Book's eq. 15.85 is wrong.
   * Fallback, already in main: untruncated badness, which needs `t ≥ 3` and so a distance-7 code (Golay) — hence the general-`t` tower first.

## 6. Units of work (ordered)

Each unit is self-contained and leaves the build green. Sizes: **S** < 300 changed lines, **M** 300–1000, **L** > 1000 or a research step.

1. **Abstract general-`t` tower lemmas** (S). **Done**: the main names take `t`; `t = 1` forms `…_one`.
   * Statement: `toleratesRate_of_levelReduces_tower_of_mem`, `toleratesRate_of_levelReduces_tower`, `Tower.toleratesRate_iterate` with `c * q ^ (t+1)` and `c * p ^ t < 1`, plus the `t = 1` forms as corollaries.
   * Files: `FT/Tower/Gadgets/Tower.lean`. Deps: none.
2. **Level reduction of one compile step for any `t`** (S). **Done**; `NoiselessSimulation.lean` generalized likewise.
   * Statement: `levelReduces_of_frame t …` giving `A.choose (t+1) * q^(t+1)`; `levelReduces_compile_of_frame t`; `toleratesRate_iterate_of_frame t` and its `IsWellFormed` form.
   * Files: `Reduction.lean`, `Compile.lean`, `GadgetTower.lean`. Deps: 1.
3. **Fault count of a good truncated exRec** (S). **Done**.
   * Statement: `count_le` and `cnt_ecOn_le` (`≤ t`); `count_le_one` and `cnt_ecOn_le_one` become one-line specializations.
   * Files: `TruncExRec.lean`, `FrameReduction.lean`. Deps: none.
4. **Logical frame at radius `t`** (S). **Done**; `Gadgets.Certificate` gained the field `dist : DistGE V 3`, `CSS.isFrameLogical` lost its distance argument.
   * Statement: `lfr V t`, `lfr_spec (hd : DistGE V (2t+1)) (hr : r ≤ t)`; move `dist` out of `IsFrameLogical`.
   * Files: `FrameReduction.lean`, `CSS/Logical.lean` (`isFrameLogical`), `CSS/Certificate.lean`, `Certificate.lean`. Coordinate with the CSS editors. Deps: none.
5. **`Gadgets.IsFT t`** (S). **Done**.
   * Statement: the structure of §4.4; `IsFT 1` at existing uses.
   * Files: `FrameGadget.lean`, `Certificate.lean`, `Tableau/Threshold.lean`, `CSS/Certificate.lean`. Deps: none.
6. **Frame covariance for general `t`** (M). **Done** (`hd : DistGE V (2 * t + 1)` is a hypothesis of `corrU_eq_zero_of_mid`, `input_decodes`, `input_gather`, `corrU_eq_zero`, `hframe_of_isFT`; `invariant` needs none).
   * Statement: `invariant`, `corrU_eq_zero_of_mid` (`r + cnt ≤ t`), `input_decodes`, `input_gather`, `corrU_eq_zero`, `hframe_of_isFT`, `IsWellFormed.toleratesRate_iterate_of_isFT`, all with `truncBad … t`, `IsFT t` and `DistGE V (2t+1)`.
   * Files: `FrameReduction.lean`. Deps: 2–5.
7. **Tower threshold and accuracy for general `t`** (S). **Done**; `t = 1` forms `…_one`, used by `Certificate`.
   * Statement: `levelReduces_compile`, `Gadgets.toleratesRate_iterate`, `statDist_out_ideal_le_iterate` and the two `_of_tableauCert0` forms, with `C(A,t+1)` and the bound of §4.6; all `t = 1` statements unchanged as corollaries.
   * Files: `FT/Tower/BitCircuit/Threshold.lean`, `Tableau/Threshold.lean`. Deps: 6.
8. **General-`t` overhead (AGP Theorem 4 form)** (S). **Done** for the tower in `FT/Tower/Gadgets/Overhead.lean`, on top of `exists_level_tvDist_le_and_card_le`† (`FT/Gadget/GenericThreshold.lean`, already general `t`); growth `B = Gadgets.rectBound` (`Gadgets.card_compile_loc_le`).
   * Statement: `exists_level_totalVariationDistance_le_and_card_le` with `c * q^(t+1)` and exponent `log B / log(t+1)`.
   * Files: `FT/Threshold/AccuracyTheorem.lean`. Deps: none.
9. **Additive filters and fault-set enumeration** (M). **Done** (`FT/Tower/Certificates/FaultSets.lean`): `PassesFilter.add`, `Decodes.add`, `hammingNorm_add_le`, `Frag.faultSet`, `Frag.IsFaultSet`, `Frag.faultSet_eq_sum`, `Frag.forall_nFaults_le_iff`, `Frag.faultSets_le_one`, `Frag.induction_faults`, `Frag.additive_of_single`, `sumPow`, `Frag.mem_sumPow_singleSigs`, `Symp.mem_sumPow_weightOne`; `induction_single` is now the case `t = 1`. Decidability comes from `Fintype` of the quantified data; no dedicated instance.
   * Statement: `PassesFilter.add`, `Decodes.add`; `Frag.forall_nFaults_le_iff` (fault sets of size ≤ `t` as sums of singles over `powersetCard`); decidability instances.
   * Files: new `FT/Tower/Certificates/FaultSets.lean`; `SingleFault.lean` (`induction_single` as the `t = 1` case). Deps: none.
10. **Additive gadgets at any `t`** (S). **Done**: `Gadgets.isBlockGPP_GCP_of_additive` (`SingleFault.lean`), `Gadgets.meas_of_decoder V t …` (`Measurement.lean`, the old statement is `t := 1`).
    * Statement: `isBlockGPP_GCP_of_additive t` (additive tracked rule, single-fault certificate); `meas_of_decoder t` (decoder corrects `t`, singles flip ≤ 1 outcome).
    * Files: `SingleFault.lean`, `Measurement.lean`. Deps: 9.
11. **Nonlinear EC and preparation from fault sets** (M). **Done**: `Frag.isECRP_of_faultSets`, `Frag.isECCP_of_faultSets`, `Frag.isFTEC_of_faultSets` (`ErrorCorrection.lean`), `Gadgets.isPPP_PCP_of_faultSets` (`SingleFault.lean`); the `_of_single` versions are proved from them at `t = 1`, statements unchanged.
    * Statement: `isECRP_of_faultSets`, `isECCP_of_faultSets`, `isPPP_PCP_of_faultSets` (hypotheses over fault sets of size ≤ `t`); the `_of_single` versions as `t = 1` corollaries.
    * Files: `ErrorCorrection.lean`, `SingleFault.lean`. Deps: 9.
12. **Syndrome-linear EC and signature reduction** (M). **Done** (`FT/Tower/Certificates/SynLinear.lean`): `Frag.IsSynLinear`, `Frag.isSynLinear_of_rule`, `IsSynLinear.ecOut_eq_add`, `IsSynLinear.isECRP/isECCP/isFTEC` (input-free checks), `Frag.sigs`, `Frag.inSigs`, `Frag.isECRP_of_sigs`, `Frag.isECCP_of_sigs`, `Frag.isFTEC_of_sigs` (checks on Minkowski sums of signatures).
    * Statement: `IsSynLinear`; `isFTEC_of_synLinear`† (ECRP/ECCP equivalent to the signature checks of §4.5, with no input enumeration); Minkowski-closure soundness.
    * Files: new `FT/Tower/Certificates/SynLinear.lean`. Deps: 9, 11.
13. **General certificate** (M). **Done** (`FT/Tower/Certificates/CertificateT.lean`): `Gadgets.CertificateT t` (error correction and preparations as the properties `IsFTEC … t`, `IsPPP/IsPCP … t`, proved by an instance through units 11–12; transversal gates and measurements generic in `t`), `CertificateT.isFT`, `CertificateT.toleratesRate`, `CertificateT.totalVariationDistance_out_ideal_le`; `Certificate.toCertificateT : G.CertificateT 1`, and `Certificate.isFT`, `Certificate.toleratesRate` are proved through it (statements unchanged). CSS: `CSS.ChecksCore` (the `t`-independent checks, extended by `CSS.Checks`), `CSS.ChecksT D C t` and `CSS.certificateT hC X : (gadgets D).CertificateT t` (`FT/Tower/CSS/CertificateT.lean`), with the transversal gate and measurement fields generic in `t`; an instance supplies `DistGE (2t+1)`, decoders correcting `t` errors, `IsFTEC … t` of error correction, and the fault-set checks of the two preparations.
    * Statement: `Gadgets.CertificateT t` with fault-set (or signature) fields; `CertificateT.isFT : G.IsFT t …`; `toleratesRate` under `C(A,t+1) p^t < 1`. `Certificate` (the `t = 1` front end) builds a `CertificateT 1`, and its statements are unchanged.
    * Files: `Certificate.lean`. Deps: 7, 10–12.
14. **Bit-packed signature checker** (L). **Done** (`FT/Tower/Certificates/SigCheck.lean`, `FT/Tower/Certificates/SigSweep.lean`, `FT/Tower/Certificates/CosetTable.lean`; Steane instances in `FT/Tower/Codes/Steane/SigCheck.lean`, `SweepCheck.lean`, `PrepSweep.lean`). Generic: Minkowski sums of encoded signatures as `XorSum` over a list of naturals (`xorSum_of_mem_sumPow`), the enumerator `checkSums` with `checkSums_sound`, bit fields `pk`/`pk_xor`; `Frag.IsSynShift`, a form of syndrome-linear EC that drops the requirement that `σ F` be a syndrome (needed when the rule reads verification flags), with `IsSynLinear.isSynShift`, `isSynShift_of_rule`, `IsSynShift.isECRP_of_sigs`, `isECCP_of_sigs`, `isECRP_of_check`, `isECCP_of_check`, `isFTEC_of_check`; preparations `Frag.faultSets_of_sigs`, `Frag.faultSets_of_check`; the forward bridge `Reflect.sigList` and `Reflect.Num.mem_sigList` (one simulation per fault, `O(N²)`). **Backward sweep** (`SigSweep.lean`): the signature is read through a list of functionals, each a Pauli mask paired symplectically with the final frame plus a parity of the record; since every Clifford instruction acts by a symplectic involution on masks, one backward pass (`Reflect.sweep`, `O(N)` mask updates per functional) gives, at every location, the operators whose pairings with a fault there are the signature bits (`specRec_sweep`, `specVal_single`). `Reflect.Num.mem_sweepSigs` is `mem_sigList` with `Reflect.sweepSigs` in place of `sigList`: if the encoding `c` of an additive signature map `D` equals the encoding of the functionals (`Num.absEnc`), every encoded single-fault signature lies in `sweepSigs`. **Coset-leader tables** (`CosetTable.lean`): syndromes through generators given as mask pairs (`Num.synA`, `synNat`, `synA_dec`, `synA_add`), and two tables of masks indexed by the two halves of the syndrome (the `X` and `Z` corrections of a CSS code), each lookup carrying its own test (`lookOK`: syndrome and qubit-support weight), so no table needs a correctness proof; soundness `Num.passesFilter_of_lookOK`, `Num.decodes_of_lookOK`, with `Num.mem_dual_span_iff_pairA` for the characterization of `dual V` by generators. Instances: `Steane.ec_isFTEC_sigCheck` (forward, six `decide +kernel` chunks, about 4 minutes) and `Steane.ec_isFTEC_sweep` (backward sweep, `26` functionals, `cE_sigE` identifies the encodings; the whole module elaborates in about 13 s), both `(ecFrag.ecGadget (ecTrack 0)).IsFTEC V 1`; the preparation instance `Steane.prepZero_faultSets_sweep` (the field `prepZero_faultSets` of `CSS.ChecksT` for the Steane code at `t = 1`, through `Frag.faultSets_of_check` and the sweep with `16` functionals; about 6 s). The existing proofs are unchanged. The Steane instances use the hand-written Steane tests; the generic tables are for new codes.
    * Statement: a kernel-sound checker for the signature conditions of unit 12, with an entrywise bridge to the library's `ecOut`, in the style of `FTQCLean/Cert/Checker.lean`; the CSS `X`/`Z` split.
    * Files: new `FT/Tower/Certificates/SigCheck.lean`. Deps: 12.
15. **A `t = 2` instance** (L). **Done, under scope restrictions**: the threshold theorem for the `[[17, 1, 5]]` color code (`ColorCode2D.tri17`, distance 5) with Steane error correction by verified ancillas and three attempts of every verified ancilla, for the noisy models with selection at every level `Gadgets.selLevel` (`FT/Tower/Codes/D5/Threshold.lean`: `D5.toleratesRate_selLevel`, threshold `2490851156556^{-1/2} > 1/1580000`, for every well-formed circuit). Restrictions, recorded in `docs/paper-gaps/agp05_postselected_preparation.tex`: (a) each selected site has a bounded number `m + 1 = 3` of ordered attempts, the first accepted (else the last) used and exhaustion counted as malignant, as in Gottesman 14.5.2; AGP (§7, §8.3) instead assume unboundedly many parallel attempts and bound the failure probability conditioned on acceptance by Bayes' rule, and their proof of the threshold (§10) ignores rejection; (b) acceptance is a function of the record of the attempt (parity detectors vanishing on fault-free records, true of AGP's and Gottesman's verification); (c) discarded attempts act on fresh qubits and not on the rest of the circuit, and the used one is read on the qubits of attempt `0`; (d) structural properties of the gadgets, checked for `[[17, 1, 5]]`: the selected locations of error correction act on ancillas only and come first, and error correction acts on every data qubit of its block. Selection at every level is what the sources do: AGP verify the level-`k` ancillas with level-`(k − 1)` gadgets and decoded outcomes at every level (§8.3, `P^{(k)}_{accept}`), and Gottesman's 14.5.2 analysis is applied at every level of the concatenated scheme.
    * **Done, code** (`FT/Tower/Codes/D5/Code.lean`): `D5.distGE_five : tri17.toCSSCode.toStabCode.DistGE (2 * 2 + 1)`; the coset-leader table `D5.leadTbl` (a least-weight word for each of the 256 syndromes, from `tools/d5_design/lead_table.py`); the decoder `D5.dec` with `D5.dec_V`, `D5.dec_logical`, `D5.dec_dual` (the fields `decZ_V`, `decZ_logical`, `decZ_dual` at `t = 2`, with `L = 1̄`; the `X` fields are the same by self-duality); and `D5.isWordDecoder_synDec : IsWordDecoder H 2 synDec` with `D5.ofCheck_H`. The finite checks run over the 154 words of weight at most 2 and the 256 syndromes; the module builds in about 30 s.
    * **Done, wide checks** (`FT/Tower/CSS/NumCertW.lean`, `FT/Tower/CSS/CertificateW.lean`): `Reflect.vecMW w` packs `x`, `z` and the signs at the offsets `0`, `w` and `2 w`. `Reflect.searchW` and `Reflect.detSearchW` pick `w` above every qubit number of their input, so the 64-qubit bound of `Reflect.vecM` is gone. `CSS.WNumbering D` (a `CSS.Numbering` whose checks `kindOK` and `ecOK` run these searches) has the soundness theorems of `NumCert.lean` re-derived with the same proofs (`WNumbering.tableauCert0`). `CSS.ChecksCoreW`, `CSS.ChecksTW` and `CSS.certificateTW : (gadgets D).CertificateT t` are `ChecksCore`, `ChecksT` and `certificateT` over it. The 64-bit structures are unchanged. Sanity check: the wide checks also pass on the Steane numbering, by `decide +kernel` in a scratch file, in about 30 s.
    * **Done, composition** (`FT/Tower/Codes/D5/SteaneEC.lean`): the abstract composition theorem is Gottesman Theorem 12.5, already in the library as `PauliFrame.steaneEC_isFTEC` (any CSS code, any `t`, ancilla preparations with PPP and PCP, through `PrepGadget.decodes_of_isPPP_of_isPCP`). The new file connects it to the tower:
        * `prepOneBlock`, `isPPP_prepOneBlock`, `isPCP_prepOneBlock` read a one-block preparation gadget on `B`;
        * `CSS.steaneEC_prepGadgets_isFTEC`, `CSS.ChecksT.steaneEC_isFTEC` and `CSS.ChecksTW.steaneEC_isFTEC` show that Steane EC whose ancillas are the preparation gadgets of `CSS.gadgets D` is FTEC at `t` once those gadgets have PPP and PCP at `t` (which `ChecksT.prep` derives from the preparation fault-set checks);
        * `D5.steaneEC_isFTEC` is the `[[17,1,5]]` instance at `t = 2` with the decoder `D5.synDec`;
        * `PauliFrame.ECGadget.IsFTEC.of_simulation` transfers FTEC to any gadget whose branches are simulated by branches with at most as many faults and the same output.

      So error correction needs no finite check of its own beyond the preparation checks.
    * **Design** (checked outside Lean by an exact simulation of the fault model of `Frag`, every set of at most two faults grouped by record; scripts and reproduction in `tools/d5_design/`):
        * the verified `|0̄⟩` preparation `A, X, X, Z(X, X), Z(X, X)` has 153 qubits and about 730–790 operations, and 0 bad groups among 1.5–1.8 million;
        * its Hadamard dual `|+̄⟩` (153 qubits, 733 operations) has 0 bad among 1,748,235 groups;
        * Steane EC from one round of each (323 qubits, 1554 operations, 8,074,363 groups) has 0 bad for ECRP and ECCP at `t = 2`.

      Negative evidence: an unverified encoder (255 of 447 single-fault outputs bad); one `X` and one `Z` check (4,429–5,886 bad groups); XXZZ (about 14,000); ZZXX (about 4,300); `Z`-checkers with one pre-verifier (385–2,084); multi-round EC with unverified ancillas (116–15,000); all ancilla blocks from the same fan-out encoder (300).
    * **Done, structural verification, generic layer** (`FT/Tower/Codes/D5/Verification.lean`, any code, any budgets): `D5.InCosetBall C s x` (the classical `s`-filter), `InCosetBall.add` (budgets add), `D5.inCosetBall_correct` (a check by transversal `CNOT` and transversal readout, used with **decoding** since the tower's fragments never reject: after correcting by the readout's coset, the ancilla's class is the verifier's plus the check faults, so the output is in the `s₂ + f` ball whatever the input was), `D5.inCosetBall_leak` (the copied component adds its budget, `s₁ + s₂ + f`), and `D5.inCosetBall_tree` (composition along `A, X, X, Z(X, X), Z(X, X)`, one component). Gottesman §13.1 verifies with rejection; this is the decoding form.
    * **Why the tree does not close the preparation at `t = 2` from encoder properties** (measured with `tools/d5_design/design.py` and an encoder class-set scan): the composition needs every unverified encoder block to satisfy the filter with budget equal to its own fault count. It fails at one fault: of the deterministic `|0̄⟩` encoders, the fan-out encoder (61 operations) has 251 distinct single-fault classes `(x mod C, z mod C⊥)` with `X` coset weight up to 4 and `Z` weight up to 3; the dual encoder (53 operations) has 204 classes with `X` weight up to 4 and `Z` weight up to 2. The design's rule therefore compares the two `X` readouts instead of trusting the last one, and is correct only because the high-weight single-fault classes of distinct encoders rarely coincide: of the 20 `X` classes common to both encoders, 1 has weight above 2, and within the fan-out encoder alone 6 classes have weight above 2 (which is why all blocks from that encoder give 300 bad groups). A structural proof therefore needs, besides the generic lemmas, (a) the finite class sets of the two encoders as kernel checks (about 450 single faults per block, feasible), (b) a stated coincidence condition between them, and (c) a decoder rule on the 70 detector bits that uses it, with a proof that combines (a), (b) and the transfer lemmas for both components including leakage. Items (a)–(c) are not done; no closed-form rule (c) has been found.
    * **Done, postselected layer, generic** (`FT/Tower/Post/*`; model choice and deviation in `docs/paper-gaps/agp05_postselected_preparation.tex`). The form proved is Gottesman §14.5.2 (eq. 14.33): `m + 1 ≥ t + 1` attempts, the first accepted one is used, the last if all are rejected, and the exhaustion case is added to the bound. AGP §8.3's factor `P_accept^{-8}` is the `(1 − b p)^{-r}` below.
        * `Post/Prep.lean`: `PrepGadget.IsPPPPost`, `IsPCPPost` (PPP and PCP on accepted branches only), `PrepGadget.select`, `PrepGadget.attempts`; `isPPP_attempts`, `isPCP_attempts` (hypotheses: every rejected branch has at least one fault, the postselected property, `t ≤ m`); `PauliFrame.steaneEC_attempts_isFTEC` (Steane EC with repeat-until-success ancillas is FTEC at `t ≤ m`).
        * `Post/Attempts.lean`, `Post/Threshold.lean`: the fault-set family `postFamily` of a selection (a malignant set of the accepted attempts plus a rejecting set in each earlier attempt, or a rejecting set in every attempt of one preparation) and `sum_prod_postFamily_le`; `PostShape` and `postConst r m t a b p = C(a, t+1) (1 − b p)^{-r} + r b^{m+1}`; `levelReduces_of_postFamily` (`LevelReduces … q (postConst … p · q^{t+1})` for `0 ≤ q ≤ p ≤ 1`, `b p < 1`, malignant sets contained in `postFamily`, `t ≤ m`), `toleratesRate_of_postFamily`, `statDist_out_ideal_le_of_postFamily`, and `levelReduces_choose_of_postFamily` (`r = 0`, the constant `C(a, t+1)` of the non-postselected theorem). Conditional form (a): `statDist_condAccept_le_div` (acceptance probability at least `1 − ε`, conditional distance at most `ε / (1 − ε)`).
        * `Post/Certificate.lean`: `Gadgets.CertificateP t` (`CertificateT` with the field `prep` replaced by an acceptance predicate `acc`, `acc_zero` and the postselected preparation property); `CertificateP.isPPP_attempts`, `isPCP_attempts`; `CertificateP.toCertificateT` and `toleratesRate_of_forall_acc` when every branch with at most `t` faults accepts; `CertificateT.toCertificateP` with `toCertificateP_toCertificateT = Γ`.
        * `Post/Verified.lean`: verification with rejection (Gottesman §13.1) for any CSS code, classical components: `inCosetBall_of_accept` (`k` verifiers, accepted on trivial readout, total budget at most `k`, by pigeonhole, no encoder condition), `inCosetBall_of_accept_coincidence` (one verifier, under a coincidence condition on the encoders' error maps), `verifiedZero_inCosetBall` (both components of `|0̄⟩`, with the `X` components of the `|+̄⟩` verifiers in their balls as a hypothesis).
        * `FT/Tower/Gadgets/FrameReduction.lean`: `Gadgets.IsFTPost` (the fields of `IsFT` with PPP and PCP on the branches accepted by a rule `acc`) and `Gadgets.hframe_of_isFTPost`, the frame covariance for a fault whose preparation branches at the good truncated exRecs are accepted; the truncated-exRec argument is proved once in this form, and `hframe_of_isFT` (statement unchanged) is its case with every branch accepted (`IsFT.isFTPost`).
        * `Post/Select.lean`, **one level of encoding with selection**: `Gadgets.selModel C m acc`, the compiled circuit `G.compile C` with `m` spare attempts of the preparation fragment at every preparation of `C` (locations `Gadgets.SelLoc`); a realization is a Pauli fault on all locations and its output is that of `G.compile C` with the effective fault (`Gadgets.effFault`: the faults of the used attempt, first accepted or last, on the preparation fragment). `CertificateP.levelReduces_selModel`: for `Γ : CertificateP t`, `t ≤ m`, every preparation fragment with at least `t + 1` locations and `C` well formed, `LevelReduces I (selModel C m Γ.acc) (pauliModel C) q (C(exRecBound + m * gateBound, t + 1) q^{t+1})`, with `gateBound` the size of the largest gate fragment; the malignant sets are the `(t+1)`-subsets of `selExRec L` (the exRec and the spare attempts of `L`), of size at most `exRecBound + m * gateBound` (`card_selExRec_le`). `CertificateP.totalVariationDistance_selModel_le`: accuracy `|C| C(exRecBound + m * gateBound, t + 1) p^{t+1}` after one level. Scope restrictions: acceptance read from the flip of the record (deterministic on ideal records), discarded attempts do not act on the circuit, and one level only.
        * **Not proved:** (i) a tower of fragments with selection at every level (`compile` on circuits with selection; the one-level theorem reduces to `pauliModel C` of an ordinary circuit and does not iterate); the tower of noisy models with selection at every level is done, see the end of this item. The design (level `k` locations: rectangles with spare attempts of all level `k − 1` locations, spare attempts included; acceptance at level `j` read from records decoded through the levels below) and the obstruction are in the module docstring of `Post/SelTower.lean`: the one-level theorem is not usable as a black box, since a rejected preparation of its simulating fault needs faults on all `m + 1` attempts, which costs the exponent `t + 1` (with three attempts, rate `r ≥ q'^{1/3}`); the missing ingredients were a frame simulation of each compiled attempt by itself (discarded attempts included) and acceptance of decoded records; both are now proved for the attempts of preparations (`Post/AttemptFrame.lean`): `CertificatePE.frame_selModelE` (frame covariance of `selModelE` for every well-formed circuit), `CertificatePE.frame_attempt` (the preparation fragment `G.gate k` as a circuit `Frag.circ`, well formed by `IsWellFormed.wellFormed_gate`, compiled with its own spare attempts: a fault `F₀` on its bad truncated exRecs and an input error of `Z` type with `decode (s₁ + flip) = decode s₁ + flipIn v F₀` on the fault-free records), `CertificatePE.accRec_decode_attempt` (for a record rule `accRec` with `accRec (s + f) = acc k f` on fault-free records `s`, the decoded record is accepted iff `acc k (flipIn 0 F₀)`), `accRec_decode_attempt_of_good` (a good attempt is accepted after decoding) and `select_decode_attempts` (first accepted attempt after decoding = first attempt with accepted simulated fault); error-correction sites (`Post/AttemptFrameEC.lean`): the two data missing from `CertificatePE` are the extension `Gadgets.ECSelRec` (`ecSel` in time order as a well-formed fragment `Frag.restrict`, from `Frag.restrict_wellFormed` when the selected locations come first; `ecAcc` as a rule `accFlip` on its record flip), over which `CertificatePE.frame_ecAttempt`, `accRec_decode_ecAttempt`, `accRec_decode_ecAttempt_of_good` hold (via `CertificatePE.accRec_decode_of_wellFormed` for any well-formed circuit); instance `D5.ecSelRec` (`D5/ECSelAttempt.lean`, no kernel decision, built with about 3 GB of memory in use); the rule on records with `accRec (s + f) = acc f` stays a hypothesis of (b) and is not discharged for `[[17, 1, 5]]`; the level `k` model is `Gadgets.selLevel` (`Post/SelLevel.lean`: a location is a location of `compile^[k] C` with an attempt index per level, nonzero only below selected sites; the effective fault places each fault on the used attempt level by level; acceptance at depth `j` is required of the record decoded through `j` levels for every fault-free record), and at level `1` it is `selModelE` up to an equivalence of locations (`Gadgets.effT_one_toSelE`, `levelReduces_selLevel_one_selModelE`, `levelReduces_selModelE_selLevel_one`); attempts are blocks on fresh qubits (`Frag.Block`; `Gadgets.prepBlock`, and `Gadgets.ecBlock` under the scope restriction that selected error-correction locations act on ancillas only and come first), whose fault-free records, flips and decoded records restrict to those of the standalone attempt circuit encoded any number of times (`Frag.Block.recLaw_ne_zero`, `Frag.Block.flip_loc`, `Gadgets.Block.decode_loc`, `Gadgets.Block.compile`, `Gadgets.Block.decN_loc`, `Gadgets.prepBlock_decN`, `Gadgets.prepBlock_restrict`), so acceptance in place is deterministic standalone acceptance (`Gadgets.siteAcc_prep_iff`, `Gadgets.siteAcc_ec_iff`); acceptance at every depth is the acceptance at depth `0` of the simulated fault (`Post/SelLevelAcc.lean`: `CertificatePE.decN_add_flip`, the record through `n` levels of any fault is the decoded fault-free record plus the flip of a fault of the circuit; `CertificatePE.exists_siteAcc_succ_iff`, one simulated fault `F₀` with `SiteAcc (d+1) s X ↔ SiteAcc 0 s F₀` at every site, from the base hypotheses `accRec (s + f) = acc k f` and `ecAccRec (s + flip φ) = ecAcc φ` on fault-free records, the latter from `ECSelRec` by `Gadgets.ecAccRec_add_flip`); the level `0` model is the ordinary circuit and `CertificatePE.levelReduces_selLevel_one_zero` is the step from level `1` to level `0` at rate `C((m + 1) exRecBound, t + 1) q^{t+1}`; for `[[17, 1, 5]]`, `D5.ecSel_anc`, `D5.ecSel_first`, `D5.ecAccRec_add_flip` (`D5/SelAncEC.lean`), and the base hypotheses are discharged: the verification parities are detectors of the tableau run of the fresh preparation fragments (`D5/PrepDetectors.lean`: `D5.detOK_zero`, `D5.detOK_plus`, one kernel decision each, about 6.4 GB to build; `D5.detVal_eq_zero_of_recLaw_ne_zero_zero`, `D5.acc_add_of_recLaw_ne_zero`), the two verified preparations are blocks of the verified ancillas (`D5/SelAncDetectors.lean`: `D5.zeroBlock`, `D5.plusBlock`, `D5.ecAccFlip_add_of_recLaw_ne_zero`), so `D5.exists_siteAcc_succ_iff` holds without hypotheses for the selection data `D5.selRules` and `D5.levelReduces_selLevel_one_zero` is the step from level `1` to level `0` at rate `92231275465 q^3`; frame covariance with any bad set satisfying the count of a good truncated exRec (`Post/FrameBad.lean`: `Gadgets.CountGood`, `Gadgets.countGood_truncBad`, `Gadgets.hframe_of_isFTPostE_bad`), for bad sets computed on a circuit with copies of locations; for `k ≥ 1`, the bad set of copies and the reduction from their simulation (`Post/SelLevelCount.lean`: `Gadgets.SelCompat`, indices agreeing below common selected slots; `Gadgets.selCopyExRec`, `Gadgets.selCopyBad`, a truncation that depends on the fault path only; `Gadgets.exists_disjoint_witness_selCopyBad`; `Gadgets.card_selCopyExRec_le`, size at most `(m + 1)^{k+1} exRecBound`; `Gadgets.SimSelBad` as a hypothesis of `Gadgets.levelReduces_selLevel_succ_of_simSel`, rate `C((m + 1)^{k+1} exRecBound, t + 1) q^{t+1}`, not uniform in `k`), the count for the used attempts (`Gadgets.effT_eq_usedCopy`, `Gadgets.countGood_usedBad`; the generic count `Gadgets.count_le_of_later` in `Post/CountLater.lean`), its hypothesis on predecessors derived from the blocks of the gadgets (`Post/SelLevelPrev.lean`: `Gadgets.selBelow_of_prev`, `Gadgets.countGood_usedBad_of_wellFormed`, under the scope restriction that selected error-correction locations act on ancillas only and come first), the transport of the level `k + 1` model to the level `1` model over the `k`-fold encoding (`Post/SelLevelPlace.lean`: `Gadgets.placeK`, `Gadgets.out_effT_placeK`, `Gadgets.exists_selLevelOne_real_of_succ`), and acceptance of the used innermost attempts at sites whose used copy is not bad (`Post/SelLevelGoodAcc.lean`: `Gadgets.mem_usedBad_of_siteEx`, `Gadgets.slotAcc_used_of_notMem_usedBad`, `Gadgets.ecSlotAcc_used_of_nextGood`); confinement of the simulated fault of every placement of copies (`Post/SelLevelCopyBad.lean`: `Gadgets.IsCopyAssign`, `Gadgets.mem_selCopyBad_of_siteEx`, `Gadgets.exists_recLaw_add_flip_of_flipIn`) and acceptance from a frame identity of the decoded record (`Post/SelLevelAccAgree.lean`: `CertificatePE.siteAcc_succ_iff_of_flipIn`, `CertificatePE.siteAcc_iff_of_flipIn`); the innermost frame identity decoded through the outer levels without decoding input frames (`Post/SelLevelInner.lean`: `Gadgets.decN_succ_eq`, `CertificatePE.exists_decN_succ_eq_add_flip`, `CertificatePE.siteAcc_succ_iff_of_inner`); the selection consistency for every `k` (`Post/SelLevelSiteLocal.lean`: `Gadgets.siteAcc_congr`, acceptance at a site reads only the selected slots below it; `Post/SelLevelEffLocal.lean`: `Gadgets.effT_congr`, the effective fault below a set of top locations reads only the faults placed there; `Post/SelLevelSimHyp.lean`: `Gadgets.SimHyp`, the hypotheses (P1) and (P2), and their pullback along the outermost index choice `Gadgets.SimHyp.pullback`; `Post/SelLevelSim.lean`: `Gadgets.CertificatePE.innerSim`, the induction on `k`; `Post/SelLevelSimBad.lean`: `Gadgets.CertificatePE.simSelBad` and `Gadgets.CertificatePE.levelReduces_selLevel_succ`, `LevelReduces I M_{k+1} M_k` for every `k` at the rate `C((m + 1)^{k+1} exRecBound, t + 1) q^{t+1}`, under a postselected certificate with the record identities; for `[[17, 1, 5]]`, `D5.levelReduces_selLevel_succ` in `D5/SelLevelTower.lean` at the rate `C(3^{k+1} · 2737, 3) q^3`); the uniform size (`Post/SelLevelExRecSize.lean`: `Gadgets.card_selCopyExRec_le_sq`, at most `(m + 1)^2 exRecBound` copies, under the hypothesis `hcov` that every data qubit of a block is acted on by error correction; `Gadgets.prev_topLoc_of_prev`, `Gadgets.not_isSelSlot_slotAt_of_prev`, `Gadgets.exists_injOn_selCompat`), the rate `C((m + 1)^2 exRecBound, t + 1) q^{t+1}` for every `k` (`Post/SelLevelUniform.lean`: `Gadgets.CertificatePE.levelReduces_selLevel_succ_uniform`; `D5.ec_cover`, `D5.levelReduces_selLevel_succ_uniform` at `2490851156556 q^3 = C(24633, 3) q^3`), and the unconditional `[[17, 1, 5]]` threshold theorem for the models with selection at every level (`D5/Threshold.lean`: `D5.one_div_lt_thresholdRate_sel`, threshold `2490851156556^{-1/2} > 1/1580000`; `D5.tvDist_selLevel_le`, accuracy `|C| p (2490851156556 p^2)^{Σ_{j<l} 3^j}`; `D5.tvDist_selLevel_le_thresholdRate`; `D5.toleratesRate_selLevel` for `0 ≤ p ≤ 1/1580000`, every well-formed circuit; the uniform size is load-bearing: with the `k`-dependent rate the largest constant acts on the physical rate and no threshold follows). Historical notes on the obstruction (the simulated fault above is not confined to bad locations; the whole-circuit simulation restricted to an attempt differs from the standalone one at its output qubits and in the truncation of its exRecs, and the bad set must depend on the fault path only, while the used attempts depend on the fault; the extended rectangle of a selected site is to contain all `m + 1` attempts); (ii) the finer constant `postConst` for the compiled circuit (its malignant sets use only the attempts up to the used one, which depends on the fault, while the bad set of a level reduction depends on the fault path); `levelReduces_of_postFamily` keeps it as the hypothesis `hR`; (iii) `Post/Verified.lean` is not connected to fragments; for the `[[17, 1, 5]]` instance its hypotheses (the verifier filters and the coincidence condition) are not discharged but bypassed: the postselected fault-set conditions are checked directly on the fragments (below).
        * **Design, postselected** (`tools/d5_design/post_design.py`, accepted fault sets of at most two faults): `XZ_X` (`A`, `X`, `Z(X)`; 68 qubits, 306 operations, 26 detector bits) has 0 bad among 62,171 groups (seeds 0–7, all 0); ZERO 0 among 247,999; unverified, `X`, `XZ` and XXZZ fail. The Lean instance (fragments of `XZ_X`, wide tableau checks, acceptance rule, postselected fault-set check, `CertificateP 2`) is not started; no kernel cost has been measured for it. Estimate only, from the benchmark of item 3 below (about 160 coset-table tests per second under `decide +kernel`): the 62,171 accepted sets would take about 6–7 minutes per preparation, plus the acceptance test of each set, against about 6 hours for the unconditional check. The Lean data are generated by `tools/d5_design/post_lean.py` (seed 0).
        * **Done, postselected preparations of `[[17, 1, 5]]`** (`FT/Tower/Post/PairCheck.lean`, `FT/Tower/Codes/D5/PostData.lean`, `PostSigs.lean`, `PostPrep.lean`, `PostCheck.lean`). The fragments `D5.zeroFrag` (`XZ_X`, 68 qubits, 306 instructions) and `D5.plusFrag` (its Hadamard dual), the acceptance rule `D5.accRule` (all 26 detectors of the verification trivial), and `D5.zero_faultSetsPost`, `D5.plus_faultSetsPost`: every set `S` of at most 2 faulty locations whose record flip is accepted leaves a residual error on the block that passes the `#S`-filter of `tri17` and decodes with 2 errors to the stabilizer space of `|0̄⟩` (resp. `|+̄⟩`). Generic, proved once: `Frag.faultSetsPost_of_check2` (accepted fault sets from a check on encoded signatures, detector values above bit `R`), `Post.postCheck2` with `Post.postCheck2_sound` (accepted single faults, then the pairs with equal detector values inside the runs of a sorted list), `Gadgets.isPPPPost_PCPPost_of_faultSets` (gadget-level postselected PPP and PCP from accepted fault sets, any `t`), `Reflect.lookAny` (candidate lists per syndrome, with soundness), and `Reflect.lookW` with `Reflect.tableOK`, `Reflect.lookAny_of_lookW` (tables whose syndromes are checked once, so each lookup tests only the weight). Kernel checks (`decide +kernel`, measured with the profiler on a 4-core machine shared with other builds): the three table checks `D5.tableD_ok`, `D5.tableCZ_ok`, `D5.tableCP_ok` about 14 s each (module `D5.PostPrep` builds in about 45 s); the backward sweeps with sorting, `D5.zero_sigs`, `D5.plus_sigs` (3,468 signatures each, 963 distinct, the lists `D5.zeroSigs`, `D5.plusSigs`), 22.9 s and 23.3 s; the pair checks `D5.zero_check`, `D5.plus_check` (52 accepted single faults, 1,538 pairs) 5.9 s and 6.2 s; module `D5.PostCheck` builds in about 57 s with a peak of about 7.4 GB. The hypotheses `hPX` and the coincidence condition of `Post/Verified.lean` are not used.
        * **Done, generic postselected certificate from wide checks** (`FT/Tower/Post/CertificatePW.lean`): `CSS.ChecksPW D C t` (`CSS.ChecksCoreW` plus distance, decoders, `ec`, an acceptance rule with `acc_zero`, and the postselected fault-set conditions of the two preparations) and `CSS.certificatePW hC X : (gadgets D).CertificateP t`.
        * **Partial, `[[17, 1, 5]]` certificate and one level** (`FT/Tower/Codes/D5/Certificate.lean`): `D5.data ec ecTrack` (the preparations above, rule = propagated frame, decoder `D5.dec`, any error-correction fragment `ec` with rule `ecTrack`), `D5.acc`, `D5.checksPW`, `D5.certificateP ec ecTrack core hec : (gadgets (D5.data ec ecTrack)).CertificateP 2`, and `D5.levelReduces` (`LevelReduces I (selModel C m (D5.acc ec ecTrack)) (pauliModel C) q (C(exRecBound + m · gateBound, 3) q^3)` for `2 ≤ m`, `C` well formed, `0 ≤ q`). **Hypotheses**, recorded as a scope restriction in `docs/paper-gaps/agp05_postselected_preparation.tex`: `core : CSS.ChecksCoreW (D5.data ec ecTrack) tri17.toCSSCode` (well-formedness, rules through syndromes, the wide tableau certificates of all fragments, including the two preparations) and `hec : ecGadget.IsFTEC … 2`. No error-correction fragment is written down, so the constant is symbolic: `gateBound` is at least 306 (the preparation fragments), `exRecBound` depends on the error-correction fragment.
    * **Done, postselected error correction, generic** (`FT/Tower/Post/FrameEC.lean`, `Post/CertificatePE.lean`, `Post/SelectEC.lean`). A fragment that prepares verified ancillas inside error correction and does not branch cannot satisfy `IsFTEC` on all branches (a rejected ancilla with one fault may leave an error of high weight), so the hypothesis `hec` of `D5.certificateP` is not expected to hold for Steane error correction with verified ancillas. The new layer requires ECRP and ECCP only on accepted branches:
        * `ECGadget.restrict`, `IsFTEC.restrict`; `Gadgets.IsFTPostE t V w T ideal acc accE` (the fields of `IsFTPost` with `ec : (G.ecGadget.restrict accE).IsFTEC V t`) and `Gadgets.hframe_of_isFTPostE`, the frame covariance under the extra hypothesis that every error correction followed by a good location (`NextGood`) is accepted.
        * `Gadgets.CertificatePE t` (`CertificateP` with `ec` replaced by `ecSel : G.ec.Loc → Prop`, `ecAcc`, `ecAcc_zero` and the postselected `ec`), `CertificatePE.isFTPostE`, `CSS.ChecksPWE`, `CSS.certificatePWE`.
        * `Gadgets.selModelE C m sel acc ecAcc`: spare attempts at every selected slot (preparation fragments and the locations `sel e` of every error correction; locations `Gadgets.SelLocE`), the first accepted attempt of each site used. Exhausted sites are owned by one location (`Gadgets.Owns`: the preparation, or the next location on the block of the error correction), which is bad (`mem_truncBad_of_siteEx`, via the new `FT.mem_truncBad_of_later`); the witnesses use `FT.exists_disjoint_witness_truncBad_later` (witnesses disjoint from the exRecs of later bad locations). `CertificatePE.levelReduces_selModelE`: for `Γ : CertificatePE t` with `[DecidablePred Γ.ecSel]`, `t ≤ m`, preparation fragments with at least `t + 1` locations, at least `t + 1` selected locations in error correction and `C` well formed, `LevelReduces I (selModelE C m Γ.ecSel Γ.acc Γ.ecAcc) (pauliModel C) q (C((m + 1) exRecBound, t + 1) q^{t+1})`; `totalVariationDistance_selModelE_le` after one level. Same scope restrictions as `Post/Select.lean`.
        * `[[17, 1, 5]]` (`FT/Tower/Codes/D5/CertificateE.lean`): `D5.checksPWE`, `D5.certificatePE`, `D5.levelReducesE` (rate `C((m + 1) exRecBound, 3) q^3`, `2 ≤ m`), with hypotheses `core : CSS.ChecksCoreW (D5.data ec ecTrack) tri17.toCSSCode`, `hacc0 : ecAcc 0 = true`, the postselected `hec`, and `3 ≤ #{e // ecSel e}`.
        * **Done, the `[[17, 1, 5]]` error-correction fragment and its postselected fault tolerance** (`FT/Tower/Codes/D5/ECFrag.lean`, `D5/ECSim.lean`, `D5/ECFT.lean`, `D5/CertificateEC.lean`). `D5.ecFrag : Frag (Fin 17 ⊕ Fin 136)` (680 locations): the preparations `zeroFrag` and `plusFrag` embedded on qubits `17–67` and `85–135`, then 17 columns (data qubit `i`, ancilla qubits `i` and `68 + i`) of `CNOT` from the `|0̄⟩` ancilla, `X` measurement, `CNOT` to the `|+̄⟩` ancilla, `Z` measurement (Gottesman, Table 12.1, phase correction first). Rule `D5.ruleEC` (no additive part, `D5.synDec` of the face syndromes of the two strings of outcomes) and `D5.ecTrack` of the `ChecksCoreW` form (field `ecTrack_eq` holds by `rfl`); selection `D5.ecSel` (the 306 + 306 preparation locations), acceptance `D5.ecAcc` (both verifications pass), `D5.ecAcc_zero`, `D5.three_le_card_ecSel`. Propagation (`ECSim.lean`): closed forms of one column (`colOut_inl`, `colOut_inr`, `colFlipX`, `colFlipZ`), locality of the preparations and of the columns (`comap_zEmb_prepFold`, `comap_pEmb_prepFold`, `comap_colE_outFrame`, `flipIn_tl`). Simulation (`ECFT.lean`): the accepted ancillas as preparation gadgets `D5.ancZ`, `D5.ancP` with PPP and PCP at `t = 2` from `D5.zero_faultSetsPost`, `D5.plus_faultSetsPost`; the simulating branch `D5.simFaults` of `PauliFrame.steaneEC`, same output (`D5.out_simFaults`) and at most as many faults (`D5.count_simFaults_le`); `D5.ec_isFTEC`, the hypothesis `hec` of `D5.levelReducesE` for `D5.ecFrag`, proved. `D5.exRecBound_ecFrag : (gadgets (D5.data ecFrag ecTrack)).exRecBound = 2737` (`decide +kernel`, about 4 s); `D5.levelReducesEC` (only hypothesis `core`), `D5.levelReducesEC_three` (three attempts, rate `92231275465 q^3 = C(8211, 3) q^3`), `D5.oneLevelRate_lt` (`92231275465 q^3 < q` for `0 < q ≤ 1/350000`). `ECFT.lean` elaborates in about 76 s with a peak resident memory of about 8.2 GB (about 4.4 GB of it the imports); the kernel spends about 15–26 s on each of the three record and output equalities. **Done, the wide checks** (`FT/Tower/Codes/D5/WNum.lean`, `WData.lean`, `WSplit.lean`, `WRun.lean`, `WCheckE.lean`, `WCheckG.lean`, `WellFormed.lean`, `Core.lean`): `D5.core : CSS.ChecksCoreW (D5.data D5.ecFrag D5.ecTrack) tri17.toCSSCode`, the first `ChecksCoreW` value. Numbering `D5.wNum` (gate fragments: block `p` qubit `i` at `17 p + i`, ancillas after; error correction: data `0–16`, ancillas `17–152`; isomorphisms `Frag.Iso.ofCodes` by kernel decision), well-formedness (`D5.prepWF_zero`, `D5.prepWF_plus`, `D5.ecWF`), `L = 1̄`, decoder `D5.dec` as the rule `D5.decRule`, parity checks the eight faces (`D5.enc_checks`), the preparations with the zero rule and no parity read (`dZero = dPlus = []`), error correction reading the face syndromes of its two strings of outcomes (`D5.dEC`, `D5.ec_syn`). The checks `chk` (`D5.kindOK_wNum`, one kernel decision per kind) and `chk_ec` (`D5.ecOK_wNum`: the mirrored run against the literal final tableau `D5.ecRun`, the initial tableau, the detectors, the search against the literal certificate `D5.ecCert` and its check) are decided by `decide +kernel`; the literals of `WData.lean` are generated by `tools/d5_design/wide_lean.lean` and are checked, not trusted. Initial-tableau checks go through `D5.indOK_eq_all` (parities against operators without `X` part skipped). Build times by module (wall, peak resident memory of one process, about 3.7–4.3 GB of it imports): `WNum` 25 s / 9.3 GB, `WRun` (the run of error correction, 680 instructions on 153 qubits, one decision) 76–81 s / 9.7 GB, `WCheckE` 114–119 s / 8.1 GB, `WCheckG` 150 s / 8.2 GB, `WellFormed` 167 s / 8.3 GB, `Core` 4 s. `D5.levelReduces_three` is `D5.levelReducesEC_three core`: one level with no hypothesis on the gadgets, at the rate `92231275465 q^3`; `D5.levelReduces_three_lt` adds `92231275465 q^3 < q` for `0 < q ≤ 1/350000`. Scope restrictions (deterministic acceptance, one level) recorded in `docs/paper-gaps/agp05_postselected_preparation.tex`.
    * **Missing for `CSS.ChecksTW D tri17.toCSSCode 2`:**
        1. The fragments of the design in Lean. Done: the error-correction fragment `D5.ecFrag`, the simulation of its accepted branches by `PauliFrame.steaneEC` branches (`D5.ec_isFTEC`), and the wide checks `D5.core` (numbering, well-formedness, rules, `chk`, `chk_ec` on fragments of up to 153 qubits; above). Done: the tower with selection at every level and its threshold theorem (`FT/Tower/Codes/D5/Threshold.lean`: every level reduces at `2490851156556 q^3 = C(24633, 3) q^3`, threshold `2490851156556^{-1/2} > 1/1580000`, `D5.tvDist_selLevel_le`, `D5.toleratesRate_selLevel`); the step from level `1` to level `0` alone has the smaller rate `92231275465 q^3` (`D5.levelReduces_selLevel_one_zero`). Done generically (`Post/SelTower.lean`), AGP §8.3 conditioning without independence: `condModel`, `AdvNoise.cond` (rates divided by `P(accept)`, `cond_out`, `cond_pathWeight_le`), `one_sub_sum_rate_le_acceptMass` (`P(accept) ≥ 1 − ∑_{l∈S} rate l`), `levelReduces_cond` (rate `q'/(1 − |S| q')`), `condAccept_condAccept` (stages = conjunction).
        2. A compact decoder rule for the preparation, from its 70 detector bits to a correction, as a `SynRule` with its tracking fields. The simulation only shows that a valid choice exists for every group; no closed-form rule has been found.
        3. The fault-set checks `prepZero_faultSets` and `prepPlus_faultSets` at `t = 2` through `Frag.faultSets_of_check`, which tests every sum of at most two single-fault signatures. With seed 0 there are 2,610 distinct signatures, so about 3.4 million sums per preparation. A kernel benchmark (`decide +kernel`) runs each sum through a coset-table test of the `x` and `z` residuals (syndrome by a fold over 17 bits, a lookup in the 256-entry table, a weight count). It checked 11,325 sums in about 70 s, about 160 sums per second, so about 6 hours per preparation unless the test is restructured. This benchmark does not include the missing decoder rule.
    * Statement: gadgets for the self-dual [[17,1,5]] color code (Steane EC with verified ancillas), its `CertificateT 2`, and a threshold `C(A,3)^{−1/2}`.
    * Files: `FT/Tower/Codes/D5/*`, `FT/Tower/CSS/NumCertW.lean`, `FT/Tower/CSS/CertificateW.lean`; design scripts in `tools/d5_design/`. Deps: 13, 14.
16. **Malignant-set level reduction for the tower** (M).
    * Statement: `LevelReduction` of `pauliModel (G.compile C)` to `pauliModel C` with the minimal malignant sets of truncated and untruncated exRecs; `toleratesRate_of_enumerator_le` for the tower (AGP Theorem 2 in the tower).
    * Files: new `FT/Tower/Malignant.lean`. Deps: 6.
17. **AGP §8 counts** (M).
    * Statement: AGP's [[7,1,3]] layout (1-EC 142, CNOT exRec 575, …), the α matrix sum `A = 35,235`, and Theorem 3 (`ε₀ ≥ 2.73·10⁻⁵`) relative to that layout.
    * Files: new `FT/Threshold/AGPCounts.lean`. Deps: 16 for a tower statement; the counts alone have none.
18. **Clifford Hilbert semantics of tower circuits** (L).
    * Statement: the Born law of `Circ` with Pauli faults equals the frame law, through the tableau (Gottesman–Knill).
    * Files: new `FT/Tower/Born/*`; `BornBridge.lean` as the CSS special case. Deps: none.
19. **Arbitrary CPTP faults on the tower** (L).
    * Statement: the Hilbert form of `hframe` with the *-decoder; the tower tolerates adversarial local stochastic CP noise (AGP Theorem 1, Book Theorem 10.4 in full).
    * Files: new `FT/Tower/Born/Channel.lean`; uses `PersistentEnvironment.lean`, `StarPurification.lean`. Deps: 7, 18.
20. **Multi-block non-Markovian tower** (L, research).
    * Statement: truncation chains on DAG wiring under `IsLocallyBounded`; AGP Theorem 6 for the Clifford tower at `t = 1`, or with untruncated badness at `t ≥ 3` (needs 15 for a Golay instance).
    * Files: new `FT/Tower/Coherent/*`; extends `FT/Hamiltonian/NonMarkovian/LevelReduction.lean`. Deps: 18, 19.

AGP §10 (Rec-validity proof, Theorem 5) and §11.7 are not scheduled. The first is an alternative proof of results covered by units 6–13; the second has no theorem.
