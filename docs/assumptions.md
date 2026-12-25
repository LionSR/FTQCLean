# Theorems with declared assumptions

The library has no `sorry` and no axiom of its own. Some theorems still take an unproved
mathematical or physical fact as an explicit hypothesis or as a field of a structure. This file
lists the ones found by a search of the library in December 2026. The search looked at structures
and hypotheses that package a statement of a source; it was not a proof that the list is complete.

A hypothesis that the cited theorem itself has, such as the independence of the noise, is not
listed. Open gaps in the sources are in [open-gaps.md](open-gaps.md).

## Not proved in the library

| Theorem | File in `FTQCLean/` | What is assumed |
| --- | --- | --- |
| `CliffordTExact.isNet_log_of_exactNet`, `CompilingMultiQubit.exists_register_compile_log` and the theorems with `CliffordTExact.NormEquationHyp` | `FT/ExactSynthesis/`, `FT/CompilingMultiQubit.lean` | Words of length O(log 1/ε) (Gottesman, Theorem 15.2), or solutions of the norm equation, which are equivalent. The polylogarithmic versions have no assumption. |
| Theorems with `QuantumTannerExpanders`, `QuantumTannerFamily`, `SingleShotTannerFamily` | `FT/QuantumTanner*.lean` | Expanding Cayley graphs of growing order with two generating sets of size Δ, s⁸ ≤ Δ ≤ 2s⁸, and λ² ≤ 4Δ. Known complexes satisfy this on paper (lz22_expander_hypothesis.tex in paper-gaps). The assumptions on the local codes are proved. |
| `AFT.zhou_si_theorem_10`, `AFT.zhou_si_theorem_11` | `FT/AFT.lean` | The effective distance of the decoding problem of the algorithm: the field `dist_spread` of `AFT.AFTModel`. It is proved for memory with the surface code, not for circuits with transversal gates. |
| `ConstantOverheadCircuit.constant_overhead_with_factories` | `FT/ConstantOverheadCircuit.lean` | Soundness of the teleported gates, the bound on the failure of the LDPC part, and factories of the required size and quality. For gates teleported on one code block, `ConstantOverheadTeleport.teleported_computation_factory` and `ConstantOverheadTeleport.teleported_family_factory` prove soundness and the bound, for factories whose good ancillas have local stochastic errors. `ConstantOverheadTeleport.regRun_eq` extends the soundness to gates on some blocks of a larger register, if every step decodes. `ConstantOverheadProtocol.constant_overhead_teleported` proves the soundness and the bound for a register of many blocks with noisy memory. |
| `ConstantOverheadProtocol.constant_overhead_teleported`, `ConstantOverheadProtocol.constant_overhead_teleported_output`, `ConstantOverheadProtocol.constant_overhead_circuit_output` | `FT/ConstantOverheadReadout.lean`, `FT/ConstantOverheadExtractionRegister.lean` | Factories of the required size, whose ancillas have local stochastic errors up to a complete failure of small probability (`IsNearLS`). In the first two theorems the extraction rounds are given by their Pauli errors and outcomes. The third has the extraction circuits, with Pauli faults, for schedules that measure the checks (`ExtractionSchedule.IsMeasuringCSS`; they exist at depth `2 max r c`). The second and the third include the final readout and concern the output distribution. All have at most two active blocks per step; `constant_overhead_with_factories` allows any number of gates, so they do not replace it completely. For Clifford gates, `ConstantOverheadProtocol.constant_overhead_clifford_output` has no such assumption: its factories are circuits, and the same holds for Clifford + `T` circuits in `ConstantOverheadProtocol.constant_overhead_word_output`, where the waits inside the factories have no faults. `ConstantOverheadProtocol.constant_overhead_word_law` gives the outcome law, if the gates correct the Bell outcomes on every record that the noise can cause (the hypothesis `AdaptiveRun.HasIdealLaw`). `ConstantOverheadProtocol.constant_overhead_universal_law` proves that every circuit of Hadamard, `T`, `T†` and controlled-NOT gates has such a program, and includes the preparation of the first state. `ConstantOverheadProtocol.constant_overhead_universal_timed_law` is the same theorem with faults on all waits inside the factories, and with a bound on the qubits at every time. In all theorems on the outcome law the Pauli errors at the faulty locations can depend on earlier outcomes of the computation. In the first part of the last theorem the factories enter by the errors of their outputs. In its second part they run next to the main computation with one clock, and the errors can depend on the earlier outcomes of all parts. There the probability of a joint record is by definition the product of those of the parts (`ConstantOverheadProtocol.JointRun.law`). `ConstantOverheadProtocol.constant_overhead_universal_circuit_law` has the Born probabilities of one circuit on all qubits instead, on every fault path, if no fault is on a block before the block is there (see [ancilla-factory.md](ancilla-factory.md)). |
| `ConstantOverhead.GoodLDPCFamily.multiBlock_faultTolerant_tv_le`, `ConstantOverheadCircuit.circuit_constant_overhead_threshold`, `ConstantOverheadCSS.CSSLDPCFamily.css_constant_overhead_threshold` | `FT/ConstantOverhead*.lean` | The protocol gives the ideal output whenever every block avoids the bad clusters. `hgp_constant_overhead_main` has no such assumption, for hypergraph product codes and circuits of CNOT gates and resets. |
| `SurfaceComputation.universal_surgery_threshold_grown` | `FT/SurfaceFactoryDelivery.lean` | The law of one distillation round (`Round.Law`) and the bound on its failure. Its implementation by lattice surgery is not built. |
| `Steane7Threshold.toleratesRate`, `Steane7Threshold.threshold_gt` | `FT/Threshold/ThresholdValue.lean` | Each level reduces the rate by the bound for the largest rectangle, 269745 q²/(1 − 63 q)⁸. No tower with this constant is constructed. The best proved value for CSS circuits is 1/38923 (`AGP.statDist_le`). |
| `Steane7Threshold.statDist_le_of_le_maxLength` | same | Each level reduces q to q²/p_T with p_T = 2.7 × 10⁻⁵. |
| `Fowler.threshold_exact`, `Fowler.prob_logicalFail_surfaceMatchingGraph_boundary_le` | `FT/FowlerThreshold.lean` | The error rate 14p/5 of an edge, which is false for the printed circuit. `FowlerCircuit.eightStep_logicalFail_le` derives the rates from the circuit. |
| `WaitingAncillas.diamondNorm_sem_wait_sub_target_le` | `FT/Assumptions/WaitingAncillas.lean` | The circuit with fresh ancillas implements the target within ε in diamond norm. |
| `StabCode.Frame.catRoundsQ_isFTMeas` | `FT/EncodedQuditCat.lean` | The prepared qudit cat states pass the filter. The verification circuit is built for qubits only. |
| Theorems with `PauliFrame.TInjection.RealizesMagic` | `FT/ExRec/HilbertTInjection.lean` | The preparation of the encoded magic state is fault tolerant. Only the ideal preparation is shown to satisfy it. |

## Assumed in one file and proved in another

| Assumption | Proved as |
| --- | --- |
| Fault-tolerant simulation of a compiled word (`CompilingBudget.cliffordT_compiled_statDist_lt`, `CompilingRegisterBudget.cliffordT_register_compiled_statDist_lt`) | `CDist.compiled_distilled_level` for the tower with distilled magic states |
| Purifications within ε, eq. (15.33) (`NonMarkovianModel.isLocallyBounded_purified`) | `StinespringContinuity.exists_isLocallyBounded_purified` |
| Decoder for the errors of the cheaters (`VQSS.map_map_eq_map_of_consistent`) | `QCode.exists_decoder_doubled_binding` |
| Decoder in the Toffoli gadget (`PolynomialSharing.toffoli_decoded_cheaters_of_decoder`) | `PolynomialSharing.toffoli_decoded_cheaters` |
| Layout of Knill's recursive scheme (`KnillConcat.prob_decF_ne_le`) | `KnillConcat.Top.layout_soundD` |
| Correct good rectangles (`HilbertMB.MemTower.QSpec.RectsOK`) | `HilbertMB.MemTower.QSpec.rectsOK` |
| Decoding of the coherent state (`QCoh.DecodesIdeal`) | used through `QCoh.exists_level_polylog_statDist_clifford` |
| Level step for power-law noise (`PowerLawThreshold.akp_tower`) | `QCoh.exists_level_wrongProbQ_akp`, for the Steane tower and Clifford circuits |
| Cluster witnesses of the rough merge and of the split (`SurfaceComputation.Witnessed.ofCluster`) | `SurfaceComputation.witnessed_mergeXX`, `SurfaceComputation.witnessed_split` |
| Encoded distillation (`PauliFrame.DistillGadget.IsEncodedDistill`) | `protocol134Stages_isPPP_isPCP` and `twirlEC_htwirl` |
| Bell weights after the test (`BB84.average_trace_sub_fidelity_le_average`) | `BB84.bellWeight_keyState` |

Not every pair is composed into one theorem. The table says where the missing fact is proved.
