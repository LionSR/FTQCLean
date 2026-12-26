# Open paper gaps

Written by `tools/gaps.py --write`; do not edit. 63 of the 278 notes in [paper-gaps](paper-gaps/) are open.

A note is open if a statement of the source is neither proved nor refuted in the library.
Theorems that keep a declared hypothesis are listed in [assumptions.md](assumptions.md).
The verdicts on the notes about the paper of Aharonov and Ben-Or are in
[status.tsv](paper-gaps/status.tsv). They come from an audit in December 2026 that compared
each note with the library, mostly without the text of the journal version.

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

## [abo08_extraction_fault_sets](paper-gaps/abo08_extraction_fault_sets.tex)

*scope-restriction.* Fault tolerance of the printed recovery for every number of faults when one ancilla factory has two or more faults; proved are many faults with at most one per factory (issued_tier, for the SUM rectangle) and one fault in the own recovery circuit (repair_procedure)

Proved so far: `RecoveryFaultSets.stitched_polynomial_extraction_tails`, `TwoBlockSumBoundary.PolynomialFrame.issued_tier`, `TwoBlockSumBoundary.PolynomialFrame.repair_procedure`, `TwoBlockSumBoundary.PolynomialFrame.repair_channel`.

## [abo08_final_predicate_replacement_faults](paper-gaps/abo08_final_predicate_replacement_faults.tex)

*scope-restriction.* Section 4.13.2: the printed recursive factory with several faults is not formalized; Section 4.13.1 is proved for one fault, with ideal correction and decoding after the factory. Theorem 6 itself is proved with other procedures (gate_procedure; polynomialComputationCode for several faults)

Proved so far: `FactoryNativeRecovery.decoded_logicalZero`, `FactoryWireCoverage.native_wait_coverage`, `PreparedFactory.simultaneousPreparation_distance_three`, `TwoBlockSumBoundary.PolynomialFrame.gate_procedure`.

## [abo08_simultaneous_probe_preparation](paper-gaps/abo08_simultaneous_probe_preparation.tex)

*open-gap.* Whether the printed factory and the procedures using it have spread one for codes correcting two or more errors (Definitions 17 and 20). The theorem gives two preparation faults with a nonzero accepted branch at distance three, evidence against it; no formal contradiction with Definition 17 is derived, and no positive theorem exists.

Proved so far: `PreparedFactory.simultaneousPreparation_distance_three`.

## [abo08_spread_budget](paper-gaps/abo08_spread_budget.tex)

*local-correction.* Lemma 9 itself for spread l>1 with the printed condition 2kl<=q and k>1 allowed faults, and with the printed one-pass schedule (Section 7.2). Theorems 12 and 13 do not need it: proved for 2l<=q with one allowed fault per rectangle and another schedule.

Proved so far: `published_budget_not_sufficient`, `ComputationCode.Definition20.theorem12_13_selected`, `Thirteen.theorem12`.

## [abo43_joint_syndrome_frame](paper-gaps/abo43_joint_syndrome_frame.tex)

*open-gap.* The recursive clause as printed: for an arbitrary density matrix and an (r,k)-sparse fault path the state is (r,d)-deviated from some code word. The library has its one-level form and replaces the induction by replaced_channel, which starts from encoded inputs. The note on this point, abo42_total_syndrome_reset, was deleted from the repository together with its Lean file; the statement is still not proved

Proved so far: `TwoBlockSumBoundary.PolynomialFrame.liveRepair_reset`.

## [abo7_paired_sum_instrument](paper-gaps/abo7_paired_sum_instrument.tex)

*open-gap.* Fault tolerance of the printed cat preparation with adjacent equality checks and check bits (arXiv sections 4.6 and 5.1.3): only basis and coherent identities of its parts were found; the final theorems use another verified ancilla

Proved so far: `TwoBlockSumBoundary.nativeSUM_goodTerminalMass`, `PolynomialMachine.verified_source`, `TwoBlockSumBoundary.PolynomialFrame.native_accuracy`, `TwoBlockSumBoundary.PolynomialFrame.Thirteen.general_noise`.

## [agp05_cnot_exrec_order](paper-gaps/agp05_cnot_exrec_order.tex)

*open-gap.* The order of the syndrome measurements in the threshold of Aliferis, Gottesman and Preskill

## [agp05_postselected_preparation](paper-gaps/agp05_postselected_preparation.tex)

*scope-restriction.* Postselected preparations in the threshold tower

## [agp_aprep_count](paper-gaps/agp_aprep_count.tex)

*open-gap.* The count of malignant pairs for the preparation of $|\bar A_{\pi/4}\rangle$ in the threshold of Aliferis, Gottesman and Preskill

## [agp_cnot_exrec_order](paper-gaps/agp_cnot_exrec_order.tex)

*open-gap.* The order of the syndrome measurements in the threshold of Aliferis, Gottesman and Preskill

## [agp_cnot_exrec_order_family](paper-gaps/agp_cnot_exrec_order_family.tex)

*open-gap.* agp_cnot_exrec_order_family

## [be21_errata](paper-gaps/be21_errata.tex)

*scope-restriction.* Errata in Breuckmann--Eberhardt, \emph{Quantum low-density parity-check codes}

## [bgh13_depolarizing_class](paper-gaps/bgh13_depolarizing_class.tex)

*local-correction.* Pauli channels with three nonzero weights in the depolarizing class of Ben-Or, Gottesman and Hassidim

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

## [expander_codes_corrections](paper-gaps/expander_codes_corrections.tex)

*local-correction.* Local corrections to two papers on quantum expander codes

## [fgl17_alpha_percolation](paper-gaps/fgl17_alpha_percolation.tex)

*scope-restriction.* The threshold of $\alpha$-percolation under local stochastic noise

## [fgl18_parallel_rounds](paper-gaps/fgl18_parallel_rounds.tex)

*scope-restriction.* The syndrome decrease and the number of rounds of the parallel small-set-flip decoder

## [gkp01_corrections](paper-gaps/gkp01_corrections.tex)

*local-correction.* Local corrections to the paper of Gottesman, Kitaev and Preskill

## [gottesman14_theorem3_residual](paper-gaps/gottesman14_theorem3_residual.tex)

*clarification.* the residual bound of Theorem 3 is joint with success, not conditional on it; the second half of Theorem 3 is not formalized, and the constant-overhead theorems decode each block from its whole syndrome history instead

Proved so far: `ConstantOverheadProtocol.constant_overhead_circuit_output`.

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

## [kmm13_tcount_formula](paper-gaps/kmm13_tcount_formula.tex)

*false-source.* the T-count formula of Appendix B has the parities of l and j inverted (U = HTHTH); the exact H- and T-counts are not formalized

Proved so far: `CliffordTExact.tCount_sandwich`.

## [koh26_phantom_codes_scope](paper-gaps/koh26_phantom_codes_scope.tex)

*scope-restriction.* Phantom codes: what is formalized

## [litinski19_multicorner_patch](paper-gaps/litinski19_multicorner_patch.tex)

*scope-restriction.* Patches with $2N+2$ corners: boundary operators only

## [local_threshold_values](paper-gaps/local_threshold_values.tex)

*scope-restriction.* The cited thresholds of the 7-qubit code with local gates

## [ltz15_lemma8_unequal_degrees](paper-gaps/ltz15_lemma8_unequal_degrees.tex)

*open-gap.* part (ii) of LTZ Lemma 8 is unjustified in case 4 when the two degrees differ and is not proved; Corollary 9, the only result that uses it, is proved for any degrees with a weighted reduced weight (HGPSSF.robust_of_expansion_w)

Proved so far: `HGPSSF.exists_good_flip23`.

## [lz22_expander_hypothesis](paper-gaps/lz22_expander_hypothesis.tex)

*scope-restriction.* The expander hypothesis of the quantum Tanner families: what it asks for, and which routes could discharge it

## [menon25_tricycle_codes_scope](paper-gaps/menon25_tricycle_codes_scope.tex)

*false-source.* Tricycle codes: what is formalized

## [pattison24_bell_distillation_scope](paper-gaps/pattison24_bell_distillation_scope.tex)

*scope-restriction.* Concatenated Bell-pair distillation: what is formalized

## [thm15_2_clause_i](paper-gaps/thm15_2_clause_i.tex)

*scope-restriction.* Theorem 15.2 (i): Clifford$+T$ words of length $O(\log 1/\delta)$ rest on the Ramanujan property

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
| [abo08_cat_data_coupling](paper-gaps/abo08_cat_data_coupling.tex) | superseded: Theorems 5 and 6 use other circuits; the printed cat circuit with replicated flags is not itself analysed |
| [abo08_cat_equality_check](paper-gaps/abo08_cat_equality_check.tex) | superseded: Theorems 5 and 6 use other circuits; the printed cat circuit is not itself analysed |
| [abo08_cat_internal_faults](paper-gaps/abo08_cat_internal_faults.tex) | superseded: Theorems 5 and 6 use other circuits; the printed replicated controls and the bound of four qubits are not analysed |
| [abo08_cat_phase_probe](paper-gaps/abo08_cat_phase_probe.tex) | superseded: Theorems 5 and 6 use other circuits |
| [abo08_cat_readout_transcript](paper-gaps/abo08_cat_readout_transcript.tex) | superseded: Theorems 5 and 6 are proved without measurement; the printed feedback circuit is not itself analysed |
| [abo08_coherent_fourth_resource](paper-gaps/abo08_coherent_fourth_resource.tex) | superseded: the verified preparation tolerates one arbitrary fault anywhere, for the library's own preparation |
| [abo08_coherent_rectangle_order](paper-gaps/abo08_coherent_rectangle_order.tex) | superseded: the regrouping (8.7) is not formalized as printed; Theorem 13 and the bad part of Lemma 12 are proved without it. The printed bound on the good part of Lemma 12 has no separate theorem |
| [abo08_computation_coding](paper-gaps/abo08_computation_coding.tex) | goes beyond the source |
| [abo08_computation_digits](paper-gaps/abo08_computation_digits.tex) | superseded: the control hypothesis is removed |
| [abo08_computation_exposure](paper-gaps/abo08_computation_exposure.tex) | superseded: the control hypothesis is removed |
| [abo08_computation_hardware](paper-gaps/abo08_computation_hardware.tex) | superseded: spread one and the control hypothesis are removed |
| [abo08_computation_interface](paper-gaps/abo08_computation_interface.tex) | goes beyond the source |
| [abo08_computation_printer](paper-gaps/abo08_computation_printer.tex) | goes beyond the source |
| [abo08_computation_radius_inputs](paper-gaps/abo08_computation_radius_inputs.tex) | superseded: both extra hypotheses are removed |
| [abo08_computation_recast](paper-gaps/abo08_computation_recast.tex) | the procedures of the paper for its own codes are not shown to be computation codes; the library uses others |
| [abo08_computation_reference](paper-gaps/abo08_computation_reference.tex) | goes beyond the source |
| [abo30_radius_and_reserve](paper-gaps/abo30_radius_and_reserve.tex) | whether two faults in the native factories really produce the alias is undecided, but the source claims nothing beyond its radius |
| [abo36_factory_pair_selector](paper-gaps/abo36_factory_pair_selector.tex) | no factory implements this selector; not claimed by the source |
| [abo44_fourier_syndrome_frame](paper-gaps/abo44_fourier_syndrome_frame.tex) | printed recursive clause: see abo43 |
| [abo45_clean_raw_syndrome_instrument](paper-gaps/abo45_clean_raw_syndrome_instrument.tex) | printed recursive clause: see abo43 |
| [abo7_unconditional_readout_cq](paper-gaps/abo7_unconditional_readout_cq.tex) | arbitrary bad child blocks: one-level form doubleRepair_handoff; printed clause see abo43 |
