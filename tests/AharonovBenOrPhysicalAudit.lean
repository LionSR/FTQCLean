/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.RepetitionPhaseObstruction
import FTQCLean.FT.AharonovBenOr.RepetitionQuantumRotations
import FTQCLean.FT.AharonovBenOr.RepetitionRotations
import FTQCLean.FT.AharonovBenOr.SignedRotationWitness
import FTQCLean.FT.AharonovBenOr.TargetDataCost
import FTQCLean.FT.AharonovBenOr.TargetFullClock
import FTQCLean.FT.AharonovBenOr.FactoryChildAccuracy
import FTQCLean.FT.AharonovBenOr.PhysicalClockSharp
import FTQCLean.FT.AharonovBenOr.CatCoherentSupport
import FTQCLean.FT.AharonovBenOr.CatPrivateFlags
import FTQCLean.FT.AharonovBenOr.TargetNativeExamples
import FTQCLean.FT.AharonovBenOr.TargetStockedCost
import FTQCLean.FT.AharonovBenOr.NativeGuardedSUM
import FTQCLean.FT.AharonovBenOr.NativeBoundaryRank
import FTQCLean.FT.AharonovBenOr.NativePolynomialThreshold
import FTQCLean.FT.AharonovBenOr.NativePolynomialAssembly
import FTQCLean.FT.AharonovBenOr.ReductionPhaseTest
import FTQCLean.FT.AharonovBenOr.NativePolynomialRecursion
import FTQCLean.FT.AharonovBenOr.NativePolynomialHighPhase

/-!
# Axiom regression for the integrated physical threshold work

Checks the transitive dependencies of each listed declaration,
including all the intermediate operators used in its proof.
A missing declaration or a new axiom makes the test fail.
-/

open Lean FTQCLean.AharonovBenOr

private def checkPhysicalAxioms (names : Array Name) : Elab.Command.CommandElabM Unit := do
  for n in names do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "{n} depends on unexpected axiom {a}"

run_cmd checkPhysicalAxioms #[
    ``PhysicalClock.coarse_stochastic,
    ``PhysicalClock.partition_stochastic,
    ``PhysicalClock.reuse_sharp,
    ``PhysicalClock.two_flags,
    ``ChildClock.joint_sum,
    ``ChildClock.coarseDraw_eq,
    ``TwoBlockSumBoundary.PolynomialFrame.rectangle_span,
    ``TwoBlockSumBoundary.PolynomialFrame.sequence_span,
    ``TwoBlockSumBoundary.PolynomialFrame.accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.issued_tier,
    ``TwoBlockSumBoundary.PolynomialFrame.execute_tier,
    ``TwoBlockSumBoundary.PolynomialFrame.outputBlocks_good,
    ``TwoBlockSumBoundary.PolynomialFrame.outputBlocks_trace,
    ``TwoBlockSumBoundary.PolynomialFrame.supplied_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.factory_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.factory_quadratic,
    ``TwoBlockSumBoundary.PolynomialFrame.full_clock_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.factory_from_clocks,
    ``TwoBlockSumBoundary.PolynomialFrame.frame_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.ledger_turns,
    ``TwoBlockSumBoundary.PolynomialFrame.Thirteen.live_count,
    ``RecoveryFaultSets.PhysicalFrame.compensate_tp,
    ``RecoveryFaultSets.PhysicalFrame.physical_schedule,
    ``RecoveryFaultSets.PhysicalFrame.physical_ports,
    ``RecoveryFaultSets.PhysicalFrame.physical_slice,
    ``CatLocalCheckCopies.Paper.flags_insufficient,
    ``CatLocalCheckCopies.Paper.private_flags_insufficient,
    ``CatLocalCheckCopies.Paper.private_support,
    ``CatLocalCheckCopies.Paper.coherent_support,
    ``SignedClock.Bounded.coarse,
    ``SignedClock.Bounded.exact_trace,
    ``SignedClock.bounded_of_difference,
    ``SignedClock.signed_bad_at_depth,
    ``SignedClock.quantum_le,
    ``SignedClock.Turn.not_stochastic,
    ``Repetition.simulate_cq,
    ``Repetition.simulation_budget,
    ``Repetition.stochastic_threshold,
    ``Repetition.signed_threshold,
    ``Repetition.rotations_threshold,
    ``Repetition.Quantum.affine_cnot,
    ``Repetition.Quantum.transfer_exact,
    ``Repetition.Quantum.stochastic_threshold,
    ``Repetition.Quantum.signed_threshold,
    ``Repetition.Quantum.rotations_threshold,
    ``Repetition.Quantum.phase_changes_output,
    ``FactoryMass.cut_normal,
    ``FactoryMass.placement_normal,
    ``TwoBlockSumBoundary.PolynomialFrame.activeChannel,
    ``TwoBlockSumBoundary.PolynomialFrame.idleChannel,
    ``TwoBlockSumBoundary.PolynomialFrame.localChannel,
    ``TwoBlockSumBoundary.PolynomialFrame.hardwareTable,
    ``TwoBlockSumBoundary.PolynomialFrame.stocked_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.stocked_quadratic,
    ``TwoBlockSumBoundary.PolynomialFrame.nativeProgram_tp]

run_cmd checkPhysicalAxioms #[
    ``TwoBlockSumBoundary.PolynomialFrame.native_accuracy,
    ``TwoBlockSumBoundary.PolynomialFrame.native_quadratic,
    ``TwoBlockSumBoundary.PolynomialFrame.native_card,
    ``TwoBlockSumBoundary.PolynomialFrame.Thirteen.total_count,
    ``Replacements.count,
    ``NativeReset.clean_entry,
    ``NativeReset.half_inside,
    ``NativeReset.half_invariant,
    ``NativeReset.clean_source,
    ``TwoBlockSumBoundary.PolynomialFrame.encodeWord_gram,
    ``TwoBlockSumBoundary.PolynomialFrame.inverse_encoded,
    ``TwoBlockSumBoundary.PolynomialFrame.reset_supplied,
    ``TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset,
    ``TwoBlockSumBoundary.PolynomialFrame.recovery_sector,
    ``TwoBlockSumBoundary.PolynomialFrame.liveRepair_confines,
    ``TwoBlockSumBoundary.PolynomialFrame.doubleRepair_handoff,
    ``TwoBlockSumBoundary.PolynomialFrame.doubleRepair_tp,
    ``TwoBlockSumBoundary.PolynomialFrame.transversal_factor,
    ``TwoBlockSumBoundary.PolynomialFrame.guardedSUM_handoff,
    ``TwoBlockSumBoundary.PolynomialFrame.guardedSUM_tp,
    ``TwoBlockSumBoundary.PolynomialFrame.keep_control,
    ``TwoBlockSumBoundary.PolynomialFrame.keep_target,
    ``TwoBlockSumBoundary.PolynomialFrame.keep_both,
    ``TwoBlockSumBoundary.PolynomialFrame.protectedSUM_tp,
    ``TwoBlockSumBoundary.PolynomialFrame.protectedSUM_handoff,
    ``TwoBlockSumBoundary.PolynomialFrame.guard_count,
    ``TwoBlockSumBoundary.PolynomialFrame.uncorrected_identity,
    ``TwoBlockSumBoundary.PolynomialFrame.clean_decoder,
    ``TwoBlockSumBoundary.PolynomialFrame.ReadDecoder.pair_tp,
    ``TwoBlockSumBoundary.PolynomialFrame.logicalSUM_gram,
    ``TwoBlockSumBoundary.PolynomialFrame.ReadDecoder.keep_control,
    ``TwoBlockSumBoundary.PolynomialFrame.ReadDecoder.keep_target,
    ``TwoBlockSumBoundary.PolynomialFrame.ReadDecoder.keep_both,
    ``TwoBlockSumBoundary.PolynomialFrame.ReadDecoder.reduce_pair,
    ``TwoBlockSumBoundary.PolynomialFrame.protectedSUM_channel,
    ``TwoBlockSumBoundary.PolynomialFrame.sector_support,
    ``TwoBlockSumBoundary.PolynomialFrame.sumOnWires_tp,
    ``TwoBlockSumBoundary.PolynomialFrame.native_local_rule,
    ``TwoBlockSumBoundary.PolynomialFrame.out_of_sector,
    ``TwoBlockSumBoundary.PolynomialFrame.raw_delay_excluded,
    ``TwoBlockSumBoundary.PolynomialFrame.polynomial_book_threshold,
    ``LevelReduction.Boundary.splice,
    ``LevelReduction.Boundary.broken,
    ``LevelReduction.Fits.remove,
    ``LevelReduction.Fits.join,
    ``LevelReduction.Fits.tensor_mem,
    ``LevelReduction.Fits.route_mem,
    ``LevelReduction.Net.run_tp,
    ``LevelReduction.Net.run_mem,
    ``LevelReduction.Book.LocalRule.reduce,
    ``LevelReduction.Book.LocalRule.recursive,
    ``LevelReduction.Book.execute_tp,
    ``LevelReduction.Book.LocalRule.decoded_mem,
    ``LevelReduction.Book.LocalRule.sparse_path,
    ``LevelReduction.Coding.unpack_support]

run_cmd checkPhysicalAxioms #[
    ``LevelReduction.Coding.born_unpack,
    ``LevelReduction.aligned_tp,
    ``LevelReduction.aligned_read,
    ``LevelReduction.Net.simple_thin,
    ``LevelReduction.line_agreement,
    ``LevelReduction.Book.LocalRule.exact_map,
    ``LevelReduction.Book.LocalRule.actual_born,
    ``LevelReduction.closed_input,
    ``LevelReduction.Book.LocalRule.output_eq,
    ``LevelReduction.Net.expected_dist,
    ``LevelReduction.Book.output_dist,
    ``LevelReduction.Book.Schedule.once_compile,
    ``LevelReduction.Book.Schedule.volume_compile,
    ``LevelReduction.Book.Schedule.ticks_compile,
    ``LevelReduction.Book.Schedule.space_compile,
    ``LevelReduction.Book.Schedule.timed_compile,
    ``LevelReduction.physical_hit,
    ``LevelReduction.Book.LocalRule.accuracy,
    ``LevelReduction.Book.Schedule.overhead,
    ``LevelReduction.Book.LocalRule.stochastic_threshold,
    ``LevelReduction.Net.joint_installation,
    ``LevelReduction.Net.gate_generated,
    ``LevelReduction.Net.path_eq_span_histories,
    ``LevelReduction.Stage.passes_iff,
    ``LevelReduction.Stage.spread_iff,
    ``LevelReduction.Procedure.local_inclusion,
    ``LevelReduction.Procedures.local_rule,
    ``LevelReduction.Procedures.threshold,
    ``LevelReduction.through_kernel,
    ``LevelReduction.through_gram,
    ``LevelReduction.channel_factor,
    ``LevelReduction.marginal_expansion,
    ``LevelReduction.marginal_support,
    ``LevelReduction.codedRange_of_mixed,
    ``LevelReduction.restores_one,
    ``LevelReduction.covers_of_siteErrors,
    ``LevelReduction.Covers.support,
    ``LevelReduction.Probes.reset,
    ``LevelReduction.Probes.confined,
    ``LevelReduction.Repair.of_marginals,
    ``LevelReduction.Stage.encodedRun_tp,
    ``LevelReduction.PhysicalRepair.repair,
    ``LevelReduction.PhysicalProcedure.procedure,
    ``LevelReduction.Repair.via_single,
    ``LevelReduction.Book.occurrence_count,
    ``LevelReduction.Book.flag_eq,
    ``LevelReduction.Book.measured_eq,
    ``LevelReduction.Book.LocalRule.physical_threshold,
    ``LevelReduction.TwoPassCode.reduction,
    ``LevelReduction.TwoPassCode.threshold,
    ``LevelReduction.TwoPassCode.uniform,
    ``LevelReduction.PhaseTest.sign_tp,
    ``LevelReduction.PhaseTest.basis_equal,
    ``LevelReduction.PhaseTest.reference_detects,
    ``TwoBlockSumBoundary.PolynomialFrame.shiftWord_gram]

run_cmd checkPhysicalAxioms #[
    ``TwoBlockSumBoundary.PolynomialFrame.disturbed_gram,
    ``TwoBlockSumBoundary.PolynomialFrame.site_sector,
    ``TwoBlockSumBoundary.PolynomialFrame.polynomialProbes,
    ``TwoBlockSumBoundary.PolynomialFrame.repair_resets,
    ``TwoBlockSumBoundary.PolynomialFrame.repair_confines,
    ``TwoBlockSumBoundary.PolynomialFrame.repair_corrects,
    ``TwoBlockSumBoundary.PolynomialFrame.repair_from_wiring,
    ``TwoBlockSumBoundary.PolynomialFrame.sum_from_wiring,
    ``TwoBlockSumBoundary.PolynomialFrame.raw_not_procedure,
    ``TwoBlockSumBoundary.PolynomialFrame.routed_repair,
    ``TwoBlockSumBoundary.PolynomialFrame.assembly_step,
    ``TwoBlockSumBoundary.PolynomialFrame.assembly_rule,
    ``TwoBlockSumBoundary.PolynomialFrame.assembly_threshold,
    ``LevelReduction.weave_rows,
    ``LevelReduction.weave_expansion,
    ``LevelReduction.Encodes.spread,
    ``LevelReduction.Repair.index,
    ``LevelReduction.Banked.columns,
    ``LevelReduction.Transverse.procedure,
    ``LevelReduction.lay_spec,
    ``LevelReduction.encodes_forward,
    ``LevelReduction.encodes_diagonal,
    ``LevelReduction.discard_procedure,
    ``LevelReduction.line_tick,
    ``TwoBlockSumBoundary.PolynomialFrame.sector_as_sites,
    ``TwoBlockSumBoundary.PolynomialFrame.native_banked,
    ``TwoBlockSumBoundary.PolynomialFrame.native_transverse,
    ``TwoBlockSumBoundary.PolynomialFrame.encodes_plus,
    ``TwoBlockSumBoundary.PolynomialFrame.encodes_minus,
    ``TwoBlockSumBoundary.PolynomialFrame.encodes_reflect,
    ``TwoBlockSumBoundary.PolynomialFrame.encodes_coupled,
    ``TwoBlockSumBoundary.PolynomialFrame.lemma_one,
    ``TwoBlockSumBoundary.PolynomialFrame.FieldGate.plus_matrix,
    ``TwoBlockSumBoundary.PolynomialFrame.FieldBanks.assemble,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.field_once,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.field_ticks,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.field_volume,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.field_space,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.discard_assembly,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.rule,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.sparse,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.threshold,
    ``TwoBlockSumBoundary.PolynomialFrame.RecoveryCircuit.uniform,
    ``TwoBlockSumBoundary.PolynomialFrame.disjoint_high_words,
    ``TwoBlockSumBoundary.PolynomialFrame.high_phase_impossible]
