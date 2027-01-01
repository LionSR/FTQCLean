# Coverage ledger: the threshold theorem for concatenated codes

Tracking issues: LionSR/FTQCLean#166, #2, #17. The ledger reflects `main` after merging the AGP, tower, and coherent-noise branches (including the work previously tracked on `claude/funny-goodall-ih2cwq` and `claude/affectionate-franklin-3fzvmv`). Statuses: **done**, **restricted** (a narrower Lean statement exists; the restriction is named), **open**.

## Aliferis, Gottesman, Preskill, arXiv:quant-ph/0504218v3 (#166)

| Item | Status | Lean |
|---|---|---|
| Lemma 1, exRec-Cor at level 1 | **done** | `FT/ExRec/Generic.lean` (Pauli frames, any stabilizer code, any `t`), `FT/ExRec/Hilbert/Correct.lean` (operators and CP maps) |
| Lemmas 2–4 and Theorem 1, `t = 1` | **restricted** | Pauli faults, CSS circuits: `CSSTower.towerQ_born_statDist_le`. Clifford and universal circuits: `STower.towerS_born_statDist_le`, `CTower.distill_statDist_le`. CP faults local to a block: `HilbertMB.MemTower.toleratesRate_towerSpec` (preparations, `H`, `CNOT`, measurements, classically controlled Paulis; no `T`). Universal adaptive circuits of instruments under adversarial CP noise for every stabilizer code (`k ≥ 1`, `d ≥ 2t + 1`, `t ≥ 1`) with `O(T polylog(T/ε))` overhead: `HilbertMB.StabKit.threshold_stabCode_instrument` (`FT/Generic/Stabilizer/Adaptive.lean`); the restriction here is only that AGP's specific `t = 1` 7-qubit exRec circuits are proved separately on Pauli frames |
| Theorem 2, malignant sets | **done** for the reduction | `LevelReduction.levelReduces`, `toleratesRate_of_enumerator_le`: any enumerator of malignant sets |
| Section 8.2, the count `35235` | **done** | `AGP.cnt_listFig`, `AGP.support_mem_figPairs` |
| Theorem 3, `2.73 × 10⁻⁵` | **restricted** | `AGP.statDist_le`: `1/38923 ≈ 2.569 × 10⁻⁵`, for CSS circuits and Pauli faults. Only the listed locations count: an idle qubit is a location only at a listed rest, and, as in the paper, a verified ancilla is ready when it is needed. The printed constant does not follow from the count, see `docs/paper-gaps/agp_cnot_exrec_order.tex`. With classical control and the Born rule on every level: `AGP.born_toleratesRate`, `AGP.born_statDist_le_of_static`, `AGP.noisyA_tower_out_eq_bornLaw`, if every qubit is prepared before it is used. Faults other than Pauli faults (CP maps) are not covered: that needs statements on operators, in the Heisenberg picture |
| Section 8.3, the count `2330` for the preparation of `A_{π/4}` | **open** | No theorem. The scripts of `tools/agp_counts` reproduce the count (2403 pairs by enumeration, 2330 after the first rule of the paper, the matrix `β` of (39) in every entry); a theorem needs a semantics of the pessimistic rule for `T`, soundness of the model, and the argument for the 73 pairs of the first half. See `docs/paper-gaps/agp_aprep_count.tex` |
| Lemma 5, exRec-Cor for `t` errors | **done** | As for Lemma 1; exRecs of several blocks: `FT/ExRec/Hilbert/BlockCode.lean` |
| Theorem 4, codes that correct `t` errors | **restricted** | Reduction for any `t`: `statDist_le_thresholdRate_pow_of_exRecs`, `toleratesRate_of_lt_thresholdRate`. One level for every located protocol: `PauliFrame.FTProtocol.levelReduces`. Unconditional towers for `t = 2`: `BS5Tower.tower_statDist_le` (`[[25,1,5]]` Bacon–Shor code, CSS circuits, Pauli faults, rate `1/179584`) and `FTQCLean.Tower.D5.toleratesRate_selLevel` (`[[17,1,5]]` color code with postselected Steane EC at every level, threshold `> 1/1580000`). Multi-qubit register tower: `FTQCLean.Tower.Hamming.Q15.regLevelCompile_toleratesRate` (`[[15,7,3]]` quantum Hamming code) |
| Lemma 6 and Theorem 5, alternative version | **open**, not planned | Theorem 5 has the conclusion of Theorem 1 (the overhead `L* = O(L (log L)^{log₂ ℓ})`, depth likewise) under other hypotheses on the gadgets: Rec-Cor, Rec-Val and Rec-SemiCor on rectangles that do not overlap, in place of exRec-Cor. The paper calls it a reformulation of the proof of Aharonov and Ben-Or, and says that Theorem 4 typically gives the better threshold, since two faults can break Rec-Cor. It adds no conclusion that the library lacks, so it is not planned |
| Lemmas 7–9 and Theorem 6, non-Markovian noise | **restricted** | `FT/Hamiltonian/NonMarkovian/LevelReduction.lean` (strips of one-block gadgets), `FT/Tower/Coherent/Truncated.lean`, `FT/Tower/CoherentClifford*.lean` (including exact-coefficient full statistical-distance + polylogarithmic-overhead Clifford threshold `1 / cohX > 1 / 344292` in `QCoh.exists_level_polylog_statDist_clifford_exact`, `FT/Tower/Coherent/Clifford/ExactStatDist.lean`, and pruned malignant-pair Clifford threshold `1 / 236200` in `QCoh.Pruned.exists_level_wrongProbQ_pruned`, `FT/Tower/Coherent/Clifford/Pruned.lean`), exact-coefficient Hilbert-space & continuous-time Hamiltonian `Kit` threshold `> 1 / 515685` (`HilbertMB.Kit.exists_level_statDist_exact`, `HilbertMB.SteaneKit.steane_exactThreshold_gt`, `HilbertMB.SteaneKit.steane_exists_level_statDist_of_hamModel_exact` in `FT/Generic/CoherentNoise/SharpRate.lean`, `> 29.2×` above Gottesman's eq. (15.66) `FT/Generic/CoherentNoise/BookRate.lean`), and Gottesman's Theorem 15.5 for adaptive circuits of instruments under regular Hamiltonian noise on arbitrary stabilizer codes (`HilbertMB.StabKit.threshold_hamiltonian_instrument`, `FT/Generic/Stabilizer/AdaptInstr.lean`) |
| Lemma 10, malignant pairs for non-Markovian noise | **restricted** | Single-level disjoint Recs (AGP §11.5 eqs. (78)–(79), `η^(1) = B η² + (K + 1) C(A, 3) η³`): `AGPLemma10.coeff_eq`, `AGPLemma10.abs_coeff_le`, `AGPLemma10.hasRep_malBad`, `AGPLemma10.rate_le`, `AGPLemma10.norm_sum_allBad_le` (`FT/ExRec/MalignantPairsAmplitude.lean`). Overlapping truncated multi-block exRecs + multi-level recursive threshold (`FT/ExRec/MalignantPairsOverlapping.lean`): `DagExRec.Wiring.isLocallyBounded_badCrit_of_witness`, `AGPLemma10.norm_sum_superset_badMal_le`, `AGPLemma10.isLocallyBounded_badMal`, `AGPLemma10.isLocallyBounded_push_malSet`, `AGPLemma10.exists_level_norm_le_of_malSet`, and concrete AGP 7-qubit exRec parameters (`A = 490`, `B = 35235`) achieving multi-level non-Markovian threshold `> 1 / 38400 ≈ 2.604 × 10⁻⁵` (`AGPLemma10.steane_agp_overlapConst_lt`, `AGPLemma10.exists_level_norm_le_agp35235`). Wired end-to-end into concrete Steane coherent towers with arbitrary shared Hilbert-space baths: CSS semantic malignant pairs `B = 206985` up to `1 / 211600` (`QCoh.SemMal.exists_level_wrongProbQ_sem`, `QCoh.SemMal.exists_level_polylog_sem`, `QCoh.SemMal.exists_level_wrongProbQ_sem_rot`, `FT/Tower/Coherent/CSSSemantic.lean`) and Clifford pruned malignant pairs `B = 231681` up to `1 / 236200` (`QCoh.Pruned.exists_level_wrongProbQ_pruned`, `QCoh.Pruned.exists_level_polylog_statDist_det_pruned`, `FT/Tower/Coherent/Clifford/Pruned.lean`). Remaining restriction: AGP's `35235` CNOT-exRec malignant-pair count has not been wired into a full Hilbert-space universal/adaptive Steane decoder |

The twenty units listed in #166:

* **Closed on main:** 1–8, 9–13 (`Gadgets.CertificateT t`), 14 (signature sweep checker `FT/Tower/Certificates/SigSweep.lean` and Steane exRec `AGP.sigX`, `AGP.cnt`), 15 (`FTQCLean.Tower.D5.toleratesRate_selLevel` for `[[17,1,5]]` with postselected ancillas at every level, alongside `BS5Tower.tower_statDist_le` for `[[25,1,5]]`), 16 (malignant-set level reduction on the tower), 17 (the `CNOT` count `35235` and `1/38923`), 18 (Born rule: `Circuit.bornLaw`, `STower.towerS_born_statDist_le`, `AGP.born_toleratesRate`).
* **Partly done:** 19 (CP faults, for the gate sets above and arbitrary stabilizer codes via `HilbertMB.StabKit.threshold_stabCode_instrument` and `HilbertMB.StabKit.threshold_hamiltonian_instrument`), 20 (one-block strips, exact-coefficient Clifford & CSS towers with overlapping malignant pairs up to `1 / 211600` / `1 / 236200` and full `statDist`+polylog Clifford up to `1 / 344292`, exact-coefficient Hilbert-space & Hamiltonian `Kit` Lemma 15.7 up to `> 1 / 515685`, regular Hamiltonian instrument threshold, and overlapping multi-level AGP Lemma 10 reaching `> 1 / 38400` for `A = 490, B = 35235` in `MalignantPairsOverlapping.lean`).
* **Open:** the `A_{π/4}` count `2330` (§8.3) and `2.73 × 10⁻⁵` for universal gates; wiring AGP's `35235` CNOT-exRec malignant-pair count into a full Hilbert-space universal/adaptive Steane decoder.

## Gottesman, Chapters 12–14 (#2)

| Acceptance criterion | Status | Lean |
|---|---|---|
| A concrete distance-three protocol, with its ancillas, noise locations and gate set | **done** | `FT/Tower/CSS/Circuits/Steane.lean`, `FT/Tower/CSS/Circuits/SteaneGadgets.lean`; with verification and rejection: `FT/Tower/AGP/Step.lean` |
| One concrete error correction with zero- and one-fault correctness on the logical map | **done** | `FT/ExRec/Hilbert/Steane/FTEC.lean` (arbitrary CP faults), `FT/Threshold/Steane/Syndrome/ScheduledEC.lean` |
| Replacement rules for bad and truncated rectangles, `LevelReduction`, joint witnesses | **done** | `CSSTower.levelReduction`, `BS5Tower.levelReduction`, `HilbertMB.MemTower.levelReduces`, `AGP.levelReduces` |
| Threshold and overhead for a concrete tower | **done** | `CSSTower.SemMal.towerQ_born_exists_level_card_le_pow_nine_sem`, `AGP.exists_level_length_le`; universal: `CTower.distill_lt` |
| Commit, build and axiom audit | **done** | Merged onto `main`; builds with `-DwarningAsError=true` and standard axioms only |

## Gadget conditions, Shor and Steane error correction (#17)

| Item | Status | Lean |
|---|---|---|
| Conditions on the gadgets | **done** | `FT/Gadget/ECGadgets.lean`, `FT/Gadget/FrameGadgets.lean`, arbitrary codes: `FT/Gadget/StabilizerCode/Gadgets.lean` |
| A good extended rectangle is correct | **done** | `FT/ExRec/Generic.lean`, `FT/ExRec/Hilbert/Correct.lean`, `FT/ExRec/Hilbert/BlockCode.lean` |
| Simulation of whole circuits, beyond linear chains | **done** | `FT/ExRec/MultiBlockSimulation.lean`, `FT/ExRec/Hilbert/MultiBlock.lean` |
| Iteration over the levels | **done** | The towers above |
| Shor and Steane error correction | **done** | `FT/Gadget/FTErrorCorrection.lean`; as circuits with CP faults: `FT/Gadget/Hilbert/ShorEC.lean`, `FT/Gadget/Hilbert/ECCircuits.lean` |
| Preparation by verification | **done** | `FT/Gadget/Hilbert/VerifiedPrep.lean`, `FT/Gadget/VerifiedCSSPrep.lean` |

All items of #17 are on `main`.

## The statements that carry the level reduction

`FT/Tower` and `FT/ExRec` prove many towers, but each is an instance of a short chain.

1. **A good rectangle is correct.** With at most `t` faults, the rectangle followed by the ideal decoder is the ideal decoder followed by the gate. For Pauli faults this is a statement about the parity checks of one block; for CP faults it is Theorem 14.1 in `FT/ExRec/Hilbert/Correct.lean` and `FT/ExRec/Hilbert/BlockCode.lean`.
2. **Bad rectangles have disjoint witnesses** (Procedure 14.1, `DagExRec.Wiring.bad` in `FT/ExRec/MultiBlock.lean`). It uses only the graph of the links, not the code.
3. **The simulation** (Lemma 14.5). A walk along the program keeps one invariant per link: the residual error of the block after the leading error correction is as small as the number of faults in it. Each tower proves one step of this walk for each gate.
4. **`LevelReduction`** (`FT/Threshold/Reduction/LevelReduction.lean`) joins 2 and 3; `LevelReduction.levelReduces` turns it into a bound on the rates by the enumerator of the malignant sets.
5. **The recursion** (`FT/Threshold/AccuracyTheorem.lean`): `toleratesRate_of_levelReduces` and `statDist_out_ideal_le_of_levelReduces_sq`.

`FT/Tower/AGP` does not go through `LevelReduction`: with rejected ancillas the bad locations depend on the faults themselves and not only on the fault path. It proves `LevelReduces` directly, for noise that also records the wiring (`AGP.noisyCtx`).

What repeats:

* **For each code:** the labels of the simulating program are distinct and complete. This is now one lemma, `CSSTower.Blocks` (`FT/Tower/CSS/Circuits/BlockProgram.lean`).
* **For each gate set:** step 3 is proved four times, not six.
  * The four proofs are for the CSS (`CSSTower.inv_step`), Hadamard (`HTower.inv_step_had`), phase (`STower.inv_step_s`) and phase-code (`PhaseTower.inv_step_z`, `PhaseTower.inv_step_x`) towers.
  * The first three build on each other. The phase step calls the Hadamard step, and the Hadamard step calls the CSS step once in each picture, so each adds one gate.
  * The adaptive and magic towers prove no step: they apply `STower.bornLaw_sft` for each record.
  * What repeats is the induction along the circuit: `CSSTower.exists_run_x`, `STower.exists_run_inv` (using `HTower.exists_inv_step`), and two versions of `exists_run_gen` (`FT/Tower/Codes/PhaseCode/Sim.lean`, `BaconShor5Threshold`). One general run lemma would replace them.
  * A common step type such as `AGP.AStep` with `H` and `S` would mean proving the CSS, Hadamard and phase towers again on it. That costs more than it saves.
* **For each picture:** `X` and `Z` are related by an exchange of the bases (`CSSTower.ftBasis_dual`, `AGP.fpic`), so that one proof serves both.

`FT/Threshold/Steane*.lean` is a separate line, with a scheduled three-round error correction and its physical records. Its last statement is a one-level reduction for two blocks (`Steane713.Syndrome.Bare.noise_rate`). The towers above go further, but they use other circuits and do not imply its statements about the fixed schedule.
