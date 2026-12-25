# Open paper gaps

Written by `tools/gaps.py --write`; do not edit. 147 of the 255 notes in [paper-gaps](paper-gaps/) are open.

A note is open if a statement of the source is neither proved nor refuted in the library.
Theorems that keep a declared hypothesis are listed in [assumptions.md](assumptions.md).
The verdicts on the notes about the paper of Aharonov and Ben-Or are in
[status.tsv](paper-gaps/status.tsv). They come from an audit in December 2026 that compared
each note with the library, mostly without the text of the journal version.

## [abo08_active_forward_fourier](paper-gaps/abo08_active_forward_fourier.tex)

*scope-restriction.* Aharonov--Ben-Or: Forward replacement under joint phase headroom

Proved so far: `FactoryFreshFourierFault.forwardReplacement_recovered`, `RecoveryFaultLocations.PhaseFault.recovered`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`.

## [abo08_active_fourier](paper-gaps/abo08_active_fourier.tex)

*scope-restriction.* Aharonov--Ben-Or: A replaced active data Fourier factor in a fresh correction pair

Proved so far: `FactoryFreshFourierFault.forwardReplacement_recovered`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`.

## [abo08_active_selection_effect](paper-gaps/abo08_active_selection_effect.tex)

*scope-restriction.* Aharonov--Ben-Or: Active selection-gate normalization

Proved so far: `FactorySelectionInstrument.selectionPrefix_branch`, `Thirteen.theorem12_polynomial`.

## [abo08_cat_data_coupling](paper-gaps/abo08_cat_data_coupling.tex)

*scope-restriction.* superseded: Theorems 5 and 6 use other circuits; the printed cat circuit with replicated flags is not itself analysed

Proved so far: `CSSMachine.DoublyEvenCode.gate_procedure`, `CSSMachine.DoublyEvenCode.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_cat_equality_check](paper-gaps/abo08_cat_equality_check.tex)

*scope-restriction.* superseded: Theorems 5 and 6 use other circuits; the printed cat circuit is not itself analysed

Proved so far: `CSSMachine.DoublyEvenCode.gate_procedure`, `CSSMachine.DoublyEvenCode.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_cat_internal_faults](paper-gaps/abo08_cat_internal_faults.tex)

*scope-restriction.* superseded: Theorems 5 and 6 use other circuits; the printed replicated controls and the bound of four qubits are not analysed

Proved so far: `CSSMachine.DoublyEvenCode.gate_procedure`, `CSSMachine.DoublyEvenCode.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_cat_phase_probe](paper-gaps/abo08_cat_phase_probe.tex)

*scope-restriction.* superseded: Theorems 5 and 6 use other circuits

Proved so far: `CSSMachine.DoublyEvenCode.gate_procedure`, `CSSMachine.DoublyEvenCode.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_cat_readout_transcript](paper-gaps/abo08_cat_readout_transcript.tex)

*scope-restriction.* superseded: Theorems 5 and 6 are proved without measurement; the printed feedback circuit is not itself analysed

Proved so far: `CSSMachine.DoublyEvenCode.gate_procedure`, `CSSMachine.DoublyEvenCode.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_clean_ket_recovery](paper-gaps/abo08_clean_ket_recovery.tex)

*scope-restriction.* Aharonov--Ben-Or: Checked statement

Proved so far: `RecoveryFaultSets.cleanWeylKet_stitchedGoodSpan`, `RecoveryFaultSets.stitchedGoodSpan_traceEntry`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_clean_logical_preservation](paper-gaps/abo08_clean_logical_preservation.tex)

*scope-restriction.* Aharonov--Ben-Or: Logical preservation in clean native correction

Proved so far: `CleanWeylPreservation.sum_twoPhysicalHalves_correct_weyl`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_clean_native_report_trace](paper-gaps/abo08_clean_native_report_trace.tex)

*scope-restriction.* Aharonov--Ben-Or: Clean physical report workspace and reserve trace

Proved so far: `CleanNativeReportTrace.native_report_trace`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_clean_native_reserve](paper-gaps/abo08_clean_native_reserve.tex)

*scope-restriction.* Aharonov--Ben-Or: Clean raw reports: the data and reserve ports

Proved so far: `CleanNativeReserve.native_raw_wireAction`, `CleanNativeReportTrace.native_report_trace`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`.

## [abo08_clean_phase_range](paper-gaps/abo08_clean_phase_range.tex)

*scope-restriction.* Aharonov--Ben-Or: Arbitrary-input code range of the clean complementary half

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`, `Network.ComputationCode.PolynomialBase.recovery_range`.

## [abo08_clean_raw_syndrome_instrument](paper-gaps/abo08_clean_raw_syndrome_instrument.tex)

*scope-restriction.* printed recursive clause: see abo43

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`, `TwoBlockSumBoundary.PolynomialFrame.doubleRepair_handoff`.

## [abo08_clean_recovery_isometry](paper-gaps/abo08_clean_recovery_isometry.tex)

*scope-restriction.* Aharonov--Ben-Or: Checked statement

Proved so far: `RecoveryFaultSets.cleanWeylKet_stitched_jointPair`, `RecoveryFaultSets.goodHistory_traceEntry`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_clean_weyl_preservation](paper-gaps/abo08_clean_weyl_preservation.tex)

*scope-restriction.* Aharonov--Ben-Or: Fixed incoming Weyl errors in the native clean recovery

Proved so far: `CleanWeylPreservation.sum_twoPhysicalHalves_correct_weyl`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_coherent_fourth_resource](paper-gaps/abo08_coherent_fourth_resource.tex)

*scope-restriction.* superseded: the verified preparation tolerates one arbitrary fault anywhere, for the library's own preparation

Proved so far: `PolynomialMachine.verified_source`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_coherent_marked_transport](paper-gaps/abo08_coherent_marked_transport.tex)

*scope-restriction.* Aharonov--Ben-Or: Coherent one-site target errors through both correction halves

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialFrame.repair_moves`.

## [abo08_coherent_record_fiber](paper-gaps/abo08_coherent_record_fiber.tex)

*scope-restriction.* Aharonov--Ben-Or: Checked statement

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`.

## [abo08_coherent_rectangle_order](paper-gaps/abo08_coherent_rectangle_order.tex)

*open-gap.* superseded: the regrouping (8.7) is not formalized as printed; Theorem 13 and the bad part of Lemma 12 are proved without it. The printed bound on the good part of Lemma 12 has no separate theorem

Proved so far: `SignedClock.signed_bad_at_depth`, `Network.ComputationCode.Corrects.coherent_error`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem13`, `generalNoise_rate_decreases_iff`.

## [abo08_coherent_two_half_records](paper-gaps/abo08_coherent_two_half_records.tex)

*scope-restriction.* Aharonov--Ben-Or: Checked statement

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`.

## [abo08_compiled_final_dit](paper-gaps/abo08_compiled_final_dit.tex)

*scope-restriction.* Aharonov--Ben-Or: Replacing the extra ideal dit syndrome with a compiled extraction

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.doubleRepair_handoff`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`.

## [abo08_compiled_initializer_correction](paper-gaps/abo08_compiled_initializer_correction.tex)

*scope-restriction.* Aharonov--Ben-Or: A clean compiled correction after a replaced factory initializer

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_complementary_allocations](paper-gaps/abo08_complementary_allocations.tex)

*scope-restriction.* abo08_complementary_allocations

Proved so far: `RecoveryComplementaryActiveCoverage.dit_complete`, `RecoveryComplementaryWaitCoverage.dit_complete`.

## [abo08_complementary_held_waits](paper-gaps/abo08_complementary_held_waits.tex)

*scope-restriction.* abo08_complementary_held_waits

Proved so far: `RecoveryComplementaryActiveCoverage.dit_complete`, `RecoveryComplementaryWaitCoverage.dit_complete`, `PolynomialFrame.repair_procedure`, `Thirteen.theorem12_polynomial`.

## [abo08_computation_code](paper-gaps/abo08_computation_code.tex)

*scope-restriction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. Theorems 12 and 13 themselves are proved, by compilation into another code

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem12`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem13`, `Network.ComputationCode.Definition20.theorem12_13_selected`, `Network.theorem14`.

## [abo08_computation_native](paper-gaps/abo08_computation_native.tex)

*scope-restriction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. The threshold itself is proved; closed sources and spread one are no longer restrictions

Proved so far: `Network.ComputationCode.Definition20.theorem12_13_native`, `Network.ComputationCode.Corrects.replaced_channel`, `Network.ComputationCode.Definition20.theorem12_13_selected`.

## [abo08_computation_radius](paper-gaps/abo08_computation_radius.tex)

*scope-restriction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. The restriction (l+1)l <= q on the threshold is superseded by 2l <= q, and by no numerical condition through another code

Proved so far: `Network.ComputationCode.Definition20.theorem12_13_selected`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem12`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem13`, `published_budget_not_sufficient`.

## [abo08_computation_rectangles](paper-gaps/abo08_computation_rectangles.tex)

*local-correction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. The arithmetic printed for spread above one does not give the first use of Definition 17

Proved so far: `Network.ComputationCode.Definition20.one_pass_state`, `Network.ComputationCode.Definition20.physical_gate`, `Network.ComputationCode.Corrects.replaced_channel`, `published_budget_not_sufficient`.

## [abo08_computation_reserve](paper-gaps/abo08_computation_reserve.tex)

*local-correction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. The threshold is proved with a changed period for 2l <= q

Proved so far: `Network.ComputationCode.Definition20.theorem12_13_selected`, `published_budget_not_sufficient`.

## [abo08_computation_seams](paper-gaps/abo08_computation_seams.tex)

*local-correction.* Lemma 9 (p. 1265) for the printed one-recovery working period of Section 7.2, with the deviation counted in sites; its truth is undecided. The threshold is proved with a changed period for 2l <= q

Proved so far: `Network.ComputationCode.Definition20.theorem12_13_selected`, `Network.ComputationCode.Definition20.theorem12_13_spread`, `published_budget_not_sufficient`.

## [abo08_computation_spread](paper-gaps/abo08_computation_spread.tex)

*scope-restriction.* The printed one-fault-at-a-time clauses of Definition 17 for spread-one codes that correct more than one error; Definition 20 for the q = 1 polynomial codes with p = 11, 13; that the printed procedures have spread one

Proved so far: `Network.ComputationCode.spread_not_stepwise`, `Network.ComputationCode.StepwiseSpread.spread`, `Network.ComputationCode.PolynomialBase.polynomialComputationCode`, `Network.ComputationCode.CSSBase.css_computation_code`, `Network.ComputationCode.PolynomialBase.polynomialUnitCode_stepwise`, `Network.ComputationCode.PolynomialBase.Thirteen.exists_code`.

## [abo08_copy_initializer_effect](paper-gaps/abo08_copy_initializer_effect.tex)

*scope-restriction.* Aharonov--Ben-Or: Resident copy initialization before the first SUM

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_copy_phase_transfer](paper-gaps/abo08_copy_phase_transfer.tex)

*scope-restriction.* Faults at a copying SUM in the preliminary polynomial check

Proved so far: `PreparedFactory.factoryWithCopyFault_mulVec`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_correlated_factory_selection](paper-gaps/abo08_correlated_factory_selection.tex)

*scope-restriction.* First accepted selection with one globally correlated fault law

Proved so far: `FTQCLean.OrderedFactoryWitnesses.failure_mass_le_geometric`, `Network.theorem14`.

## [abo08_dit_sum_complete_instrument](paper-gaps/abo08_dit_sum_complete_instrument.tex)

*scope-restriction.* Aharonov--Ben-Or: Complete instrument at the active dit-extraction SUM

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_elementary_replacement](paper-gaps/abo08_elementary_replacement.tex)

*scope-restriction.* Elementary controlled swaps in the polynomial factory

Proved so far: `ElementarySwap.replace_one_elementary`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_erasure_site_recovery](paper-gaps/abo08_erasure_site_recovery.tex)

*scope-restriction.* Known-site reset and joint erasure recovery

Proved so far: `Register.decode_resetSites_of_retainedMarginal`, `Network.ComputationCode.Corrects.replaced_channel`, `Network.ComputationCode.Corrects.masked`.

## [abo08_exact_marked_target](paper-gaps/abo08_exact_marked_target.tex)

*scope-restriction.* Aharonov--Ben-Or: Exact raw cosets for a Weyl disturbance of one supplied target

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_extraction_fault_sets](paper-gaps/abo08_extraction_fault_sets.tex)

*scope-restriction.* Fault tolerance of the printed recovery for every number of faults when one ancilla factory has two or more faults; proved are many faults with at most one per factory (issued_tier, for the SUM rectangle) and one fault in the own recovery circuit (repair_procedure)

Proved so far: `RecoveryFaultSets.stitched_polynomial_extraction_tails`, `TwoBlockSumBoundary.PolynomialFrame.issued_tier`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_channel`.

## [abo08_extraction_record_coefficients](paper-gaps/abo08_extraction_record_coefficients.tex)

*scope-restriction.* Aharonov--Ben-Or: Checked statement

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`.

## [abo08_factory_pair_selector](paper-gaps/abo08_factory_pair_selector.tex)

*scope-restriction.* no factory implements this selector; not claimed by the source

Proved so far: `FactoryPairSelect.complementary_selectKick`, `FactoryPairSelect.complementary_selectKick_control`, `PolynomialMachine.verified_source`, `Network.ComputationCode.PolynomialBase.polynomialComputationCode`.

## [abo08_feedback_shared_selector](paper-gaps/abo08_feedback_shared_selector.tex)

*scope-restriction.* Ideal coherent feedback and the shared-selector spread obstruction

Proved so far: `PrivateReports.reportAndUse_one_fault`, `CompiledRecoveryAttachment.Fault.recovered`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_fifth_resource](paper-gaps/abo08_fifth_resource.tex)

*scope-restriction.* Native fifth-block preparation and the accepted branch

Proved so far: `FifthAcceptance.accepted_with_prepared_fifth`, `PreparedFactory.nativeSource_selected_supported`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_final_extraction_sum_guard](paper-gaps/abo08_final_extraction_sum_guard.tex)

*scope-restriction.* Aharonov--Ben-Or: Final extraction SUM and the off-code decoder guard

Proved so far: `FactoryActivePhaseExtraction.native_phaseReplacement_referenceOnly`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.doubleRepair_handoff`.

## [abo08_final_predicate_replacement_faults](paper-gaps/abo08_final_predicate_replacement_faults.tex)

*scope-restriction.* Section 4.13.2: the printed recursive factory with several faults is not formalized; Section 4.13.1 is proved for one fault, with ideal correction and decoding after the factory. Theorem 6 itself is proved with other procedures (gate_procedure; polynomialComputationCode for several faults)

Proved so far: `FactoryNativeRecovery.decoded_logicalZero`, `FactoryWireCoverage.native_wait_coverage`, `PreparedFactory.simultaneousPreparation_distance_three`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`.

## [abo08_flagged_phase_coupling](paper-gaps/abo08_flagged_phase_coupling.tex)

*scope-restriction.* Coordinate-local flags in the polynomial phase check

Proved so far: `PreparedFactory.factoryWithCouplingCell_accepted`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_fourier_extraction_weyl](paper-gaps/abo08_fourier_extraction_weyl.tex)

*scope-restriction.* The complementary polynomial-code recovery half with one extraction fault

Proved so far: `RecoveryFaultLocations.PhaseFault.recovered`, `CompiledRecoveryAttachment.Fault.recovered`, `TwoBlockSumBoundary.PolynomialFrame.issued_tier`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_fourier_syndrome_frame](paper-gaps/abo08_fourier_syndrome_frame.tex)

*scope-restriction.* printed recursive clause: see abo43

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`.

## [abo08_global_fault_record_reduction](paper-gaps/abo08_global_fault_record_reduction.tex)

*scope-restriction.* Coarse laws from one physical fault-and-record law

Proved so far: `coarseWeight_localStochastic`, `Thirteen.theorem12_polynomial`, `Network.theorem14`.

## [abo08_initializer_handoff](paper-gaps/abo08_initializer_handoff.tex)

*scope-restriction.* Aharonov--Ben-Or: Recorded handoff for a physical initializer replacement

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_internal_tail_wait](paper-gaps/abo08_internal_tail_wait.tex)

*scope-restriction.* Aharonov--Ben-Or: Internal quantum idles in private feedback and terminal use

Proved so far: `RecoveryInternalTailWait.recovered`, `RecoveryInternalTailWait.transported_supported`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`.

## [abo08_joint_extraction_weyl](paper-gaps/abo08_joint_extraction_weyl.tex)

*scope-restriction.* A joint extraction fault in polynomial-code dit recovery

Proved so far: `JointExtractionFault.replacement_raw_recovered`, `CompiledRecoveryAttachment.Fault.recovered`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`.

## [abo08_joint_syndrome_frame](paper-gaps/abo08_joint_syndrome_frame.tex)

*scope-restriction.* The recursive clause as printed: for an arbitrary density matrix and an (r,k)-sparse fault path the state is (r,d)-deviated from some code word. The library has its one-level form and replaces the induction by replaced_channel, which starts from encoded inputs. The note on this point, abo08_total_syndrome_reset, was deleted from the repository together with its Lean file; the statement is still not proved

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`.

## [abo08_later_factory_faults](paper-gaps/abo08_later_factory_faults.tex)

*scope-restriction.* Single physical faults in the private predicate source

Proved so far: `PreparedFactory.factoryWithPredicateLocation_accepted`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_marked_factory_target](paper-gaps/abo08_marked_factory_target.tex)

*scope-restriction.* Aharonov--Ben-Or: A recorded factory output as a target of another block

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_mixed_block_marginal](paper-gaps/abo08_mixed_block_marginal.tex)

*scope-restriction.* The joint retained marginal in leading block-local correction

Proved so far: `KrausFamily.leadingCorrection_clean_witness`, `Network.ComputationCode.Corrects.replaced_channel`, `Network.ComputationCode.Corrects.masked`, `Network.ComputationCode.Definition20.theorem12_13_selected`.

## [abo08_multicopy_coherence](paper-gaps/abo08_multicopy_coherence.tex)

*scope-restriction.* Aharonov--Ben-Or: Simultaneous target Weyls and interference at fixed raw reports

Proved so far: `RecoveryMultiTargetWeyl.selected_cosets`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_native_decoded_effect](paper-gaps/abo08_native_decoded_effect.tex)

*scope-restriction.* Aharonov--Ben-Or: Preserving each report through the ideal decoder

Proved so far: `terminalFault_zero`, `Thirteen.theorem12_polynomial`, `ComputationCode.Definition20.theorem12_13_selected`.

## [abo08_native_pair_budget](paper-gaps/abo08_native_pair_budget.tex)

*scope-restriction.* Aharonov--Ben-Or: One faulty initializer is not two faulty target words (\S4.10--4.13)

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_native_recovery_ledger](paper-gaps/abo08_native_recovery_ledger.tex)

*scope-restriction.* Aharonov--Ben-Or: Native occurrence ledger for the polynomial-code correction pair

Proved so far: `NativeCleanStack.continuedLiveOperator_decoded_of_subdraw`, `RecoveryFaultSets.nativeHistory_masks_eq`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [abo08_native_target_pair](paper-gaps/abo08_native_target_pair.tex)

*scope-restriction.* Aharonov--Ben-Or: Distinct native factory outputs at the addressed dit input

Proved so far: `RecoveryPairWeylBank.selected_weyl_sum`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_native_terminal_normalization](paper-gaps/abo08_native_terminal_normalization.tex)

*scope-restriction.* Aharonov--Ben-Or: Normalization of the native terminal fault family

Proved so far: `terminalFault_zero`, `Thirteen.theorem12_polynomial`.

## [abo08_occurrence_mask_probability](paper-gaps/abo08_occurrence_mask_probability.tex)

*scope-restriction.* Aharonov--Ben-Or: Probability of the independently sampled recovery footprint

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`.

## [abo08_owned_recovery_output](paper-gaps/abo08_owned_recovery_output.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: owned physical recovery and the unconditional output

Proved so far: `RecoveryFaultSets.OwnedRecoveryInstrument.recovered_traceNorm_le_event`, `RecoveryFaultSets.OwnedRecoveryInstrument.recovered_traceNorm_le_budget`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`.

## [abo08_owned_recovery_reduction](paper-gaps/abo08_owned_recovery_reduction.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: owned recovery occurrences and the promoted stochastic law

Proved so far: `RecoveryFaultSets.OwnedRecovery.localStochastic`, `Network.ComputationCode.Corrects.levelReduces`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`.

## [abo08_paired_draw_budget](paper-gaps/abo08_paired_draw_budget.tex)

*scope-restriction.* Aharonov--Ben-Or: Draw-dependent handoff into the next recovery

Proved so far: `TwoBlockSumBoundary.pipeGood_encodedHandoff`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_paired_noisy_handoff](paper-gaps/abo08_paired_noisy_handoff.tex)

*scope-restriction.* Aharonov--Ben-Or: Paired noisy outgoing recovery (section 7)

Proved so far: `TwoBlockSumBoundary.pipeGood_encodedHandoff`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_paired_occurrence_bound](paper-gaps/abo08_paired_occurrence_bound.tex)

*scope-restriction.* Aharonov--Ben-Or: Microscopic fault order of the paired handoff

Proved so far: `TwoBlockSumBoundary.pipe_earlyColumns_card_le`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_paired_output](paper-gaps/abo08_paired_output.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: sum the complete physical two-block output

Proved so far: `TwoBlockSumBoundary.nativePairedOutput_traceNorm_le_witness`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`.

## [abo08_paired_owned_clock](paper-gaps/abo08_paired_owned_clock.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: one fault clock for two input corrections and SUM

Proved so far: `TwoBlockSumBoundary.pairedBad_iff_witness`, `TwoBlockSumBoundary.nativePairedOutput_traceNorm_le_witness`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_paired_recovery_boundary](paper-gaps/abo08_paired_recovery_boundary.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: two selected input recoveries before a physical SUM

Proved so far: `TwoBlockSumBoundary.history_localResponses_encodedHandoff`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_paired_replacement](paper-gaps/abo08_paired_replacement.tex)

*scope-restriction.* Paired probe test and addressed replacement for the polynomial factory

Proved so far: `PolynomialMachine.verified_source`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_paired_sum_instrument](paper-gaps/abo08_paired_sum_instrument.tex)

*scope-restriction.* Fault tolerance of the printed cat preparation with adjacent equality checks and check bits (arXiv sections 4.6 and 5.1.3): only basis and coherent identities of its parts were found; the final theorems use another verified ancilla

Proved so far: `TwoBlockSumBoundary.nativeSUM_goodTerminalMass`, `PolynomialMachine.verified_source`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [abo08_paired_terminal_recovery](paper-gaps/abo08_paired_terminal_recovery.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: clean terminal recovery of both SUM outputs

Proved so far: `TwoBlockSumBoundary.history_then_cleanTerminals`, `TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_parity_ancilla](paper-gaps/abo08_parity_ancilla.tex)

*scope-restriction.* Native parity ancilla for a polynomial-code check

Proved so far: `PolynomialMachine.verified_source`, `PolynomialFrame.repair_procedure`.

## [abo08_phase_sum_complete_instrument](paper-gaps/abo08_phase_sum_complete_instrument.tex)

*scope-restriction.* Aharonov--Ben-Or: Complete instrument at a replaced phase-extraction SUM

Proved so far: `FactoryPhaseSUMCompleteness.nativePhaseSUM_referenceTP`, `FactoryPhaseSUMCompleteness.nativePhaseSUM_logicalEntry`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_physical_outcome_normalization](paper-gaps/abo08_physical_outcome_normalization.tex)

*scope-restriction.* Aharonov--Ben-Or: The normalization at the two physical recovery halves

Proved so far: `RecoveryFaultSets.twoHalf_report_kraus_jointPair`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `Network.ComputationCode.Corrects.coherent_error`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [abo08_preliminary_initializers](paper-gaps/abo08_preliminary_initializers.tex)

*scope-restriction.* abo08_preliminary_initializers

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_prepared_factory](paper-gaps/abo08_prepared_factory.tex)

*scope-restriction.* Native probe preparation in the five-block polynomial factory

Proved so far: `FactoryNativeRecovery.decoded_logicalZero`, `PolynomialMachine.verified_source`.

## [abo08_private_rejection_flags](paper-gaps/abo08_private_rejection_flags.tex)

*scope-restriction.* Private rejection flags for the preliminary polynomial-state check

Proved so far: `PolynomialMachine.verified_source`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_private_report_compiler](paper-gaps/abo08_private_report_compiler.tex)

*scope-restriction.* Private report computation and the extraction fault boundary

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialFrame.repair_moves`.

## [abo08_private_workspace_initializer](paper-gaps/abo08_private_workspace_initializer.tex)

*scope-restriction.* Aharonov--Ben-Or: The private final-predicate register at its actual birth

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_probe_preparation_faults](paper-gaps/abo08_probe_preparation_faults.tex)

*scope-restriction.* Located faults in the two polynomial probe preparations

Proved so far: `PolynomialMachine.verified_source`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_radius_and_reserve](paper-gaps/abo08_radius_and_reserve.tex)

*scope-restriction.* whether two faults in the native factories really produce the alias is undecided, but the source claims nothing beyond its radius

Proved so far: `RecoveryCosetReserve.accepted_nonzero_residual_bound`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `Network.ComputationCode.PolynomialBase.polynomialComputationCode`.

## [abo08_recorded_continuation](paper-gaps/abo08_recorded_continuation.tex)

*scope-restriction.* Aharonov--Ben-Or: Coherent continuation of one native recovery-target fault

Proved so far: `FTQCLean.CoherentRecordedTail.output_eq_partialTrace`, `FactorySingleTargetBudget.polynomialPrefix_tail`, `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_recorded_factory_instrument](paper-gaps/abo08_recorded_factory_instrument.tex)

*scope-restriction.* Aharonov--Ben-Or: Recorded factory instrument at the terminal boundary

Proved so far: `terminalFault_zero`, `PolynomialFrame.repair_procedure`, `Thirteen.theorem12_polynomial`.

## [abo08_recorded_rectangle_reduction](paper-gaps/abo08_recorded_rectangle_reduction.tex)

*scope-restriction.* Aharonov--Ben-Or: Record-dependent contraction of a shared physical fault law

Proved so far: `FTQCLean.FaultRecordLaw.pushJoint_localStochastic_of_owned`, `Network.ComputationCode.Corrects.levelReduces`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.theorem12`.

## [abo08_recovery_fault_sets](paper-gaps/abo08_recovery_fault_sets.tex)

*scope-restriction.* Simultaneous faults in the polynomial recovery tails

Proved so far: `PolynomialFrame.repair_procedure`.

## [abo08_recovery_locations](paper-gaps/abo08_recovery_locations.tex)

*scope-restriction.* Addressed faults in supplied-resource polynomial recovery

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `FactoryNativeRecovery.decoded_logicalZero`.

## [abo08_recovery_output_error](paper-gaps/abo08_recovery_output_error.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: trace error of unconditional physical recovery

Proved so far: `RecoveryFaultSets.stochasticRecovery_traceNorm_le`, `Network.ComputationCode.Corrects.coherent_error`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [abo08_repeated_extraction_reports](paper-gaps/abo08_repeated_extraction_reports.tex)

*scope-restriction.* Repeated extraction and the scope of independent reports

Proved so far: `PolynomialFrame.repair_procedure`.

## [abo08_resource_initializers](paper-gaps/abo08_resource_initializers.tex)

*scope-restriction.* abo08_resource_initializers

Proved so far: `PolynomialFrame.repair_procedure`, `PolynomialMachine.verified_source`, `Thirteen.theorem12_polynomial`.

## [abo08_scheduled_known_erasure](paper-gaps/abo08_scheduled_known_erasure.tex)

*scope-restriction.* Scheduled leading recovery for a known qubit erasure

Proved so far: `Code422.ErasureCircuit.leadingRecovery`, `ComputationCode.Corrects.replaced_channel`.

## [abo08_scratch_initializer_effect](paper-gaps/abo08_scratch_initializer_effect.tex)

*scope-restriction.* Aharonov--Ben-Or: A faulty birth inside the selection implementation

Proved so far: `FactoryScratchInstrument.scratchPrefix_branch`, `PolynomialFrame.repair_procedure`, `Thirteen.theorem12_polynomial`.

## [abo08_shared_paired_handoff](paper-gaps/abo08_shared_paired_handoff.tex)

*scope-restriction.* Aharonov--Ben-Or: Two consecutive native SUM handoffs with an overlap

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `Network.ComputationCode.Corrects.levelReduces`.

## [abo08_shifted_extraction_banks](paper-gaps/abo08_shifted_extraction_banks.tex)

*scope-restriction.* Aharonov--Ben-Or: What is checked

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`.

## [abo08_simultaneous_probe_preparation](paper-gaps/abo08_simultaneous_probe_preparation.tex)

*scope-restriction.* Whether the printed factory and the procedures using it have spread one for codes correcting two or more errors (Definitions 17 and 20). The theorem gives two preparation faults with a nonzero accepted branch at distance three, evidence against it; no formal contradiction with Definition 17 is derived, and no positive theorem exists.

Proved so far: `PreparedFactory.simultaneousPreparation_distance_three`.

## [abo08_spread_budget](paper-gaps/abo08_spread_budget.tex)

*scope-restriction.* Lemma 9 itself for spread l>1 with the printed condition 2kl<=q and k>1 allowed faults, and with the printed one-pass schedule (Section 7.2). Theorems 12 and 13 do not need it: proved for 2l<=q with one allowed fault per rectangle and another schedule.

Proved so far: `published_budget_not_sufficient`, `ComputationCode.Definition20.theorem12_13_selected`, `Thirteen.theorem12`.

## [abo08_stochastic_pattern_mass](paper-gaps/abo08_stochastic_pattern_mass.tex)

*scope-restriction.* Aharonov--Ben-Or: Conditional mass of an actual stochastic location pattern

Proved so far: `RecoveryFaultSets.physicalPattern_event_jointPair`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.stochastic_threshold`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [abo08_terminal_data_budget](paper-gaps/abo08_terminal_data_budget.tex)

*scope-restriction.* Aharonov--Ben-Or: The asymmetric budget at a final data-only location

Proved so far: `FactoryTerminalWeylBudget.native_terminal_referenceOnly`, `TwoBlockSumBoundary.PolynomialFrame.doubleRepair_handoff`.

## [abo08_two_block_sum_boundary](paper-gaps/abo08_two_block_sum_boundary.tex)

*scope-restriction.* Aharonov--Ben-Or: Section 7: two-block SUM handoff before terminal correction

Proved so far: `TwoBlockSumBoundary.History.mem_handoff`, `TwoBlockSumBoundary.history_localResponses_encodedHandoff`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`.

## [abo08_verified_recovery_targets](paper-gaps/abo08_verified_recovery_targets.tex)

*scope-restriction.* Verified Reed--Solomon targets for polynomial recovery

Proved so far: `RecoveryComplementaryActiveCoverage.dit_complete`, `RecoveryComplementaryWaitCoverage.dit_complete`, `RecoveryVerifiedTarget.fault_support`, `PolynomialMachine.verified_source`.

## [abo08_verified_restart](paper-gaps/abo08_verified_restart.tex)

*scope-restriction.* Conditional restart bounds for verified resource preparation

Proved so far: `VerifiedAttempt.restart_capped_failure`, `PolynomialMachine.verified_source`.

## [abo08_weighted_coupling_cell](paper-gaps/abo08_weighted_coupling_cell.tex)

*scope-restriction.* One faulty weighted coupling cell in the five-block factory

Proved so far: `PreparedFactory.factoryWithCouplingCell_accepted`, `FactoryNativeRecovery.decoded_logicalZero`, `PolynomialMachine.verified_source`.

## [abo08_weighted_good_recovery](paper-gaps/abo08_weighted_good_recovery.tex)

*scope-restriction.* Aharonov--Ben-Or: Physical logical output on the stochastic good event

Proved so far: `RecoveryFaultSets.stochasticGoodRecovery_traceEntry`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [agp05_cnot_exrec_order](paper-gaps/agp05_cnot_exrec_order.tex)

*open-gap.* The order of the syndrome measurements in the threshold of Aliferis, Gottesman and Preskill

## [agp05_postselected_preparation](paper-gaps/agp05_postselected_preparation.tex)

*scope-restriction.* Postselected preparations in the threshold tower

## [be21_errata](paper-gaps/be21_errata.tex)

*scope-restriction.* Errata in Breuckmann--Eberhardt, \emph{Quantum low-density parity-check codes}

## [bh12_cost_lower_bound](paper-gaps/bh12_cost_lower_bound.tex)

*scope-restriction.* The input cost of distillation: the sound part of the $\gamma\ge1$ argument

## [bh12_subroutine_noise](paper-gaps/bh12_subroutine_noise.tex)

*scope-restriction.* The Bravyi--Haah subroutine: the noisy $T$ gate is taken in the form of eq.~(TE)

## [binomial16_corrections](paper-gaps/binomial16_corrections.tex)

*local-correction.* Local corrections to the paper on binomial codes

## [bk05_thresholds_assembly](paper-gaps/bk05_thresholds_assembly.tex)

*scope-restriction.* Bravyi--Kitaev Theorems 1 and 2: what the threshold assembly covers

## [bluvstein24_iqp_scope](paper-gaps/bluvstein24_iqp_scope.tex)

*scope-restriction.* Hypercube IQP circuits on $[[8,3,2]]$ blocks: what is formalized

## [cain25_local_stochastic_cnot](paper-gaps/cain25_local_stochastic_cnot.tex)

*scope-restriction.* Local stochastic errors through one transversal CNOT: the counting argument without the toric block

## [cain25_reduced_rounds](paper-gaps/cain25_reduced_rounds.tex)

*scope-restriction.* Reduced number of syndrome rounds: the merge step without the circuit

## [dklp02_hook_mechanisms](paper-gaps/dklp02_hook_mechanisms.tex)

*scope-restriction.* Hook errors in the counting bound: one rate for all fault mechanisms

## [dklp02_matching_time](paper-gaps/dklp02_matching_time.tex)

*scope-restriction.* The running time of minimum-weight matching (Section 5.1)

## [dklp02_path_counting](paper-gaps/dklp02_path_counting.tex)

*scope-restriction.* Explicit constants in the counting bound for minimum-weight decoding

## [dklp02_surgery_seams](paper-gaps/dklp02_surgery_seams.tex)

*scope-restriction.* Seam gadgets of lattice surgery: merges, splits and the surgery CNOT

## [dklp02_time_boundary](paper-gaps/dklp02_time_boundary.tex)

*scope-restriction.* Relative chains at a time boundary and at the rough boundaries, and a transversal CNOT

## [dklp02_window_recovery](paper-gaps/dklp02_window_recovery.tex)

*scope-restriction.* Overlapping recovery (Section 6.2): what is proved and what is not

## [fgl17_alpha_percolation](paper-gaps/fgl17_alpha_percolation.tex)

*scope-restriction.* The threshold of $\alpha$-percolation under local stochastic noise

## [fgl18_parallel_rounds](paper-gaps/fgl18_parallel_rounds.tex)

*scope-restriction.* The syndrome decrease and the number of rounds of the parallel small-set-flip decoder

## [gkp01_corrections](paper-gaps/gkp01_corrections.tex)

*local-correction.* Local corrections to the paper of Gottesman, Kitaev and Preskill

## [gottesman_bare_ancilla_extraction](paper-gaps/gottesman_bare_ancilla_extraction.tex)

*scope-restriction.* Bare-ancilla syndrome extraction reading the $X$ sector first

## [gottesman_errata](paper-gaps/gottesman_errata.tex)

*false-source.* Errata in Gottesman, \emph{Surviving as a Quantum Computer in a Classical World}

## [gottesman_hilbert_tower_scope](paper-gaps/gottesman_hilbert_tower_scope.tex)

*scope-restriction.* The threshold theorem with polylogarithmic overhead for the Hilbert-space Steane tower

## [gottesman_threshold_universal](paper-gaps/gottesman_threshold_universal.tex)

*scope-restriction.* The threshold theorem for Clifford+T circuits from the constant-overhead simulation

## [gottesman_unencoding](paper-gaps/gottesman_unencoding.tex)

*scope-restriction.* Unencoding a block of the concatenation tower

## [gsj24_transversal_hxy](paper-gaps/gsj24_transversal_hxy.tex)

*scope-restriction.* Transversal $H_{XY}$ on color codes: only the sufficient direction

## [hfdv12_merge_logical_level](paper-gaps/hfdv12_merge_logical_level.tex)

*scope-restriction.* The rough merge and split of lattice surgery at the level of logical blocks

## [koh26_phantom_codes_scope](paper-gaps/koh26_phantom_codes_scope.tex)

*scope-restriction.* Phantom codes: what is formalized

## [litinski19_multicorner_patch](paper-gaps/litinski19_multicorner_patch.tex)

*scope-restriction.* Patches with $2N+2$ corners: boundary operators only

## [lz22_expander_hypothesis](paper-gaps/lz22_expander_hypothesis.tex)

*scope-restriction.* The expander hypothesis of the quantum Tanner families: what it asks for, and which routes could discharge it

## [menon25_tricycle_codes_scope](paper-gaps/menon25_tricycle_codes_scope.tex)

*false-source.* Tricycle codes: what is formalized

## [pattison24_bell_distillation_scope](paper-gaps/pattison24_bell_distillation_scope.tex)

*scope-restriction.* Concatenated Bell-pair distillation: what is formalized

## [template](paper-gaps/template.tex)

*scope-restriction.* Model note: a printed statement and its formalization

## [xu24_hgp_clifford_generation](paper-gaps/xu24_hgp_clifford_generation.tex)

*scope-restriction.* Clifford generation by the hypergraph-product gadgets: what is formalized, and a correction

## [xu24_hgp_homomorphic_gadgets](paper-gaps/xu24_hgp_homomorphic_gadgets.tex)

*scope-restriction.* Homomorphic gadgets, ancilla patches and single-shot conditions for hypergraph product codes: local fixes

## [yk22_edge_coloring](paper-gaps/yk22_edge_coloring.tex)

*scope-restriction.* Scheduling the two-register gates of one layer

## [yk22_general_rate](paper-gaps/yk22_general_rate.tex)

*scope-restriction.* The rate of a concatenation of growing codes

## [yk22_general_threshold](paper-gaps/yk22_general_threshold.tex)

*scope-restriction.* The threshold theorem for growing codes: the case $t = 1$

## [yk22_registers](paper-gaps/yk22_registers.tex)

*scope-restriction.* Registers of several logical qubits in the concatenation tower

## [zhou24_aft_adaptivity](paper-gaps/zhou24_aft_adaptivity.tex)

*scope-restriction.* Algorithmic fault tolerance with feed-forward: what Theorem~10 needs

## [zhou24_aft_boundary_cluster](paper-gaps/zhou24_aft_boundary_cluster.tex)

*scope-restriction.* Clusters at the initialization boundary in transversal circuits

## [zhou24_aft_frame_model](paper-gaps/zhou24_aft_frame_model.tex)

*scope-restriction.* Frame variables of algorithmic fault tolerance: the affine record model

# Resolved with a remark

In these notes the statement that the source needs is proved, or nothing remains to be claimed. *Superseded* means that the proof uses another construction, and the printed one is not itself analysed.

| Note | Remark |
| --- | --- |
| [abo08_computation_coding](paper-gaps/abo08_computation_coding.tex) | goes beyond the source |
| [abo08_computation_digits](paper-gaps/abo08_computation_digits.tex) | superseded: the control hypothesis is removed |
| [abo08_computation_exposure](paper-gaps/abo08_computation_exposure.tex) | superseded: the control hypothesis is removed |
| [abo08_computation_hardware](paper-gaps/abo08_computation_hardware.tex) | superseded: spread one and the control hypothesis are removed |
| [abo08_computation_interface](paper-gaps/abo08_computation_interface.tex) | goes beyond the source |
| [abo08_computation_printer](paper-gaps/abo08_computation_printer.tex) | goes beyond the source |
| [abo08_computation_radius_inputs](paper-gaps/abo08_computation_radius_inputs.tex) | superseded: both extra hypotheses are removed |
| [abo08_computation_recast](paper-gaps/abo08_computation_recast.tex) | the procedures of the paper for its own codes are not shown to be computation codes; the library uses others |
| [abo08_computation_reference](paper-gaps/abo08_computation_reference.tex) | goes beyond the source |
| [abo08_unconditional_readout_cq](paper-gaps/abo08_unconditional_readout_cq.tex) | arbitrary bad child blocks: one-level form doubleRepair_handoff; printed clause see abo43 |
