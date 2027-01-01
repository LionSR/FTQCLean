/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.SlotTowersUpTo
import FTQCLean.FT.ConstantOverhead.HGP.TowerLaw.SlotMagicLevel
import FTQCLean.FT.Tower.Magic.SlotMeasureRaw
import FTQCLean.FT.ConstantOverhead.HGP.GuaranteeMono
import FTQCLean.FT.ConstantOverhead.HGP.CliffordT.InPlace

/-!
# Logical Clifford+T circuits with measured slots of the concatenated 15-bit code

Gottesman (`arXiv:1310.2984v3`, Theorem 1, lines 139–154) asserts that every sequential logical
circuit has a fault-tolerant simulation with constant space overhead whose output law is within
`ε` of the output law of the logical circuit. A `T` gate is teleported through the encoded pair
`(I ⊗ T)|Φ⟩` (§6, lines 441–449), prepared with "a small probability of complete failure of the
ancilla, plus local stochastic noise" (§7, line 573).

This file instantiates the end theorem up to failure
(`SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`) at the slot towers
`FTQCLean.Tower.slotMagicPT` of the encoded `T` pairs: at a scale `V` of the number `W` of logical
qubits (`SingleShotCSS.Scale`), a Steane tower of level `r = towerLevel βt V` prepares a CSS
state of the pair and of `15 ^ r` slots carrying the concatenated 15-bit code on which the `π/8`
gate is transversal, at the same level `r`; every slot is measured once. While the slots are
measured, every pair qubit has a wait location at each time step, and the Steane towers carry
wait-complete schedules, so every tower of the menu has a wait location at every idle time step
of every live qubit (l.95;
`FTQCLean.Tower.isWaitComplete_slotMagicPT`). The record of a slot tower holds the raw outcome of
every slot measurement, and the physical outputs are `FTQCLean.Tower.slotOutRaw`, the raw outputs
`FTQCLean.Tower.slotMeasuredRaw` with the faults at the waits absorbed; the adversary's kernel may
read the raw outcomes. They agree up to failure with the ideal outputs spread over the raw records
(`FTQCLean.Tower.slotIdealOut`), which refine the ideal outputs
(`FTQCLean.Tower.slotIdealOut_refines`). The failure bound of a slot is at most
`(M + 1) / V ^ (βt + 1)` (`FTQCLean.Tower.slotFailBound_le_of_le_half`), with `M` polylogarithmic
in `V`, and a circuit within the budget has at most `V ^ βt` `T` gates, so the whole bound is at
most `ε` once the scale is large against `1 / ε` (`FTQCLean.Tower.slotFailBound_le_of_scale`).
The clock of the menu, the slot towers included, has at most `η W / R` qubits
alive at every time step (Theorem 1, line 150, and eq. (totalqubits), line 627), and so has the
timeline with the engine used in place on every branch.

## Main statements

* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale`: the end theorem
  with the slot towers of the concatenated 15-bit code, with total-variation bound `ε`, at every
  scale `V` of the number `W` of logical qubits, with constants independent of `ε`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure`: the case `V = W`, for
  every `W ≥ W₀(ε)`.
* `SingleShotCSSFamily.exists_protocol_of_cliffordTCircuit_of_slotMeasure_polylog`: the case
  `V = W ⌈1 / ε⌉`, with the explicit threshold `c₀ (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ e₀ ≤ W`.

**Scope restriction (slot towers of the library's construction):** in
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale` and its corollaries

* the magic ancilla is made by the library's construction, a CSS state and one non-Clifford
  one-qubit measurement per slot (gates from the finite universal set, line 95), and not by the
  simulation of the source (line 449);
* the bases of the slot measurements are chosen from the record of the tower in zero time
  (classical computation is free, line 125);
* the location of the measurement of a slot has the operation `wait` in the circuit type, which
  has no non-Clifford measurement; its record carries the raw outcome, and a fault there is a
  Pauli fault on the slot before the measurement, a `Z` fault flipping the outcome
  (`FTQCLean.Tower.slotMeasuredRaw_of_slotErr_eq_add`);
* the decoded class bit sits at a placeholder location; it is a function of the raw record,
  computed in zero time (line 125);
* a qubit of a tower that is not an output qubit is discarded at its last location;
* the engine uses the output qubits of a tower in place, as the source uses prepared qubits where
  they are (lines 113, 124, 441, 445 and 449): placed on the output qubits of the towers of a
  branch, it acts on no qubit of the receiving blocks, operations at one time step act on
  disjoint qubits, and every location of a tower precedes every operation of the engine on its
  pair (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`, `SingleShotBlocks.Phys.Spec.placeQ_ne_inl`);
  the statement carries no premise on the output qubits and bounds the space in place: its clause
  on the output qubits asserts that every tower of the menu acts on each of its output qubits and
  that every output qubit is located from each of its locations up to the injection of its pair
  (`SingleShotCSSFamily.ctTeleProtocol_menu_out_located`), and its conjunct in place asserts that
  on every branch at most `η W / R` qubits are alive in place at every time step
  (`SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`), for the timeline in place, which
  serves the towers and the placed engine (`SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`);
  there is no joint layout of the towers and the placed engine, the initial preparations of the
  register stay at the time step `0`, inert and outside the timeline in place, and the tower not
  chosen on a branch still runs; the faults of the pair are placed at the engine index `0` of the
  injection round, which is the gate step at offset `1`, the time step `t₀ + 1` and the first
  location of the engine on the pair
  (`SingleShotBlocks.Phys.Spec.effXE_pairCell`, `SingleShotCSS.CSSProtocol.layout_time_gateStep`,
  `SingleShotCSS.CSSProtocol.time_pairName`; offset `2` holds the extraction step `0`); the clock
  also counts a read-out cell on the receiving block at offset `0`, the time step `t₀`, which the
  engine does not perform at an injection round, an over-count since the receiving blocks are not
  live before it (`SingleShotBlocks.Phys.Spec.liveN_pred_eq_false_of_bornAt`);
* at every other round boundary, a block live across the boundary and not measured there has a
  boundary wait on each of its data qubits at the read-out time step (offset `0`), a counted
  faulty location labelled by the read-out cell of the qubit, as every wait is a location in the
  source's model (line 95) (`SingleShotBlocks.Phys.Spec.WaitAt`,
  `SingleShotBlocks.Phys.Spec.bwait_mem_prog`, `SingleShotBlocks.Phys.Spec.exists_progJ_of_waitAt`);
  its fault acts on the data as a flip at the last index of the previous round
  (`SingleShotBlocks.Phys.Spec.bwFlip`, `SingleShotBlocks.Phys.Spec.bwEff`), and such waits occur
  in every step of a gate (`SingleShotBlocks.Phys.Spec.waitAt_gate_data`); a counted operation of
  the engine acts on every lifetime of a data qubit at every time step from its first location,
  the gate-step wait of its injection round, to its last operation
  (`SingleShotBlocks.Phys.Spec.exists_progJ_of_lt_of_le`), and for the protocols here, whose
  schedules are well formed, that last operation is a measurement, a transversal measurement or
  the final read-out of a block live at the end
  (`SingleShotCSSFamily.ctTeleProtocol_menu_exists_meas_last_pairName`, on the clock of the
  menu, from `SingleShotBlocks.Phys.Spec.exists_meas_last_pairName`);
* the initial preparations of the data qubits are uncounted and fault-free; they are inert, the
  lifetime each starts being touched by no other operation
  (`SingleShotBlocks.Phys.Spec.eq_l0_of_mem_supp_progJ`), so Pauli faults there, chosen even from
  the record, do not change the law (`SingleShotBlocks.Phys.Spec.towerLawPF_eq_towerLawP`);
* the receiving blocks are counted in the space bound also while they are free;
* the time step of the protocol is the teleportation period of a tower of length `2 L`, and the
  towers fit the budget of the exponent `e` while the protocol runs at the exponent `e + 1`;
* the time steps (line 95) are proved as follows. The law of the composite does not depend on the
  order in which a tower reads locations on disjoint qubits, and it equals the law of the towers
  read in nondecreasing time step of their schedules
  (`SingleShotBlocks.Phys.Spec.towerLawM_withOrder`,
  `SingleShotBlocks.Phys.Spec.towerLawM_congr_outs`,
  `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layered`,
  `FTQCLean.Tower.slotOutRaw_withOrder`). The clock of the menu orders the engine: two distinct
  operations of the engine at one time step act on disjoint qubits
  (`SingleShotBlocks.Phys.Spec.disjoint_fst_of_clockTime_eq`), the engine read in nondecreasing
  time step of the clock is the concatenation of its time steps, and the run of one time step does
  not depend on the order of its operations (`SingleShotBlocks.Phys.Spec.layeredJ_prog_eq_flatMap`,
  `SingleShotBlocks.Phys.Spec.run_layerJ_eq_of_perm`). The law of the end theorem is the law of the
  layered protocol, the towers read in nondecreasing time step of their schedules and the engine
  in nondecreasing time step of the clock (`SingleShotBlocks.Phys.Spec.towerLawML_eq_towerLawM`,
  `SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_layeredProtocol`), and the clock of the
  layered menu is the clock of the menu
  (`SingleShotCSS.CSSProtocol.clockLayout_layered_eq_menuLayout`). On the clock of the menu every
  location of a tower is before every operation of the engine on the pair of its slot, and every
  qubit of a counted operation of the engine is the qubit of a counted location at its time step
  (`SingleShotCSS.CSSProtocol.menuLayout_isTimeStep`,
  `SingleShotCSS.CSSProtocol.exists_menuCell_of_mem_progJ`); every counted cell of the engine
  is exactly one of an operation cell, a partner cell acted on by exactly one `CNOT` labelled by
  another cell, and an idle cell on whose qubit nothing acts at its time step
  (`SingleShotBlocks.Phys.Spec.cell_trichotomy`,
  `SingleShotBlocks.Phys.Spec.existsUnique_progJ_of_partnerCell`,
  `SingleShotBlocks.Phys.Spec.not_mem_supp_of_idleCell`). The operator of a time step is the
  commuting product of its locations, defined without an order, and the faulted outputs of the
  Steane towers and the Born law of the engine are products of these over the time steps
  (`FTQCLean.Tower.Frag.Sched.layerOp`, `SingleShotCSS.CSSProtocol.towerOut_menuPT_eq_layerOp`,
  `SingleShotBlocks.Phys.Spec.layerRun`,
  `SingleShotCSS.CSSProtocol.recDistI_physSpec_eq_layers`). In the joint branch operators below,
  the engine factor is the product, in time order, of the Kraus operators of the time steps of
  the clock, each the commuting product of the Kraus operators of the folded operations at that
  time step (`SingleShotBlocks.Phys.Spec.jointOp_eq_prod_engineLayer`); the branch operator of a
  Steane tower is its final Pauli error times the product, in time order, of its time steps
  (`FTQCLean.Tower.OutCirc.Branches.op_ofCirc_eq_prod_layerOp`), so that for Steane towers the
  tower factor is the placed final errors times one product over time steps on the clock
  (`SingleShotBlocks.Phys.Spec.jointOp_ofCirc_eq_prod`); the measurement of the slots enters as
  one operator at the end of its tower
  (`FTQCLean.Tower.op_slotBranches_ofCirc_eq_prod_layerOp`). For the slot towers of a slot code
  with their raw outputs, under the guarantees of the menu
  (`SingleShotCSS.CSSProtocol.MenuGuarantee`) and with every branch using the towers of a
  branch of alternates, the two products are interleaved into one product, in time order, over
  the time steps of the clock of the menu, of the Kraus operator of the time step of the engine
  after the step operators of all the towers: the ideal operators of the locations of the tower
  at that time step, the final error of a Steane tower at its last time step, and the slot
  measurement times the final error of the head at the time step of the slot measurements of a
  slot tower (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_bornInterleaved`,
  `SingleShotCSS.CSSProtocol.jointOp_menuBranches_eq_prod`); the engine commutes with the later
  time steps of the towers because it acts on the qubits of a tower only after the last time
  step of that tower (`SingleShotCSS.CSSProtocol.menu_time_pairName`). The law is the Born rule,
  from `|0…0⟩` on the qubits of the clock (the block register, the syndrome ancillas and the
  qubits of all the towers, the register of `SingleShotCSS.CSSProtocol.inPlaceTimeline_serves`),
  of joint branch operators: the engine folded onto the clock, the pair qubits on the output
  qubits of the towers of the branch, after one branch operator per tower, the measurement of the
  slots a projector on the slot qubits of its tower
  (`SingleShotCSS.CSSProtocol.towerLawM_menuOuts_eq_jointBorn`,
  `FTQCLean.Tower.realizes_slotRawBranches`, `SingleShotBlocks.Phys.Spec.supp_mapOp_placeQ`).
  So the law of the end theorem is, on the clock of the protocol, a Born rule of time-ordered
  products of time-step operators: under the guarantees `MenuGuarantee` that the statement
  asserts, it equals `SingleShotCSS.CSSProtocol.bornInterleavedLaw` at the horizon
  `SingleShotCSS.CSSProtocol.menuHorizon`
  (`SingleShotCSSFamily.ctTeleProtocol_towerLawM_eq_bornInterleaved`, a companion of the
  statement in `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Interleaved.lean`). What remains of the
  composite: there is one family of operators per branch of the engine, the output qubits on
  which the engine acts depending on the branch, summed with the fixed-point filter of the
  selection, and no single adaptive circuit; the law is a mixture over the fault data of the
  adversary, with the frame shift a classical function of the joint record (line 125); the towers
  and the engine are two circuit types glued as matrices; the faults of a tower enter through the
  flips of its record and its final error, fixed Pauli faults on the qubits of their own
  locations, and not as operators of its time steps; the towers not chosen on a branch still run;
  the initial preparations of the register are at the time step `0`; and the reordering identity
  of the raw slot output (`FTQCLean.Tower.slotOutRaw_withOrder`) concerns the head only;
* faults are Pauli faults;
* the adversary's law of the faults of the towers does not read the records of the towers; the
  kernel formulation generalises the source's model of one law of faults on all locations
  (lines 95–125), which is the instance with a kernel blind to the records and strategies that do
  not read the record (`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/VanishingJoint.lean`), and this
  hypothesis restricts only the adaptive adversaries beyond that model: their tower faults are
  non-adaptive, their engine faults causal;
* the constants `C, C', K₀, c₀, e₀` of the size, time and location bounds do not depend on `ε`,
  and the forms at the two scales differ in the threshold size and in the number from which the
  block index is chosen. At `V = W` the blocks are chosen from the number `W` of logical qubits
  alone, as in the source (line 645), and the threshold `W₀(ε)` is not explicit
  (`exists_protocol_of_cliffordTCircuit_of_slotMeasure`). At `V = W` with the explicit threshold
  `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ W⌋ + 1) ^ e₀ ≤ ε W` the blocks are chosen from `W`
  alone and the threshold is polynomial in `1 / ε`
  (`exists_protocol_of_cliffordTCircuit_of_slotMeasure_explicit`, in
  `FTQCLean/FT/ConstantOverhead/HGP/CliffordT/VanishingExplicit.lean`). At `V = W ⌈1 / ε⌉` the
  threshold `c₀ (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ e₀ ≤ W` is polylogarithmic in `1 / ε`, the blocks are
  chosen from `W ⌈1 / ε⌉`, and the level `towerLevel βt (W ⌈1 / ε⌉)` of the towers grows like
  `log log (W / ε)` (`exists_protocol_of_cliffordTCircuit_of_slotMeasure_polylog`). The reason:
  the failure bound `(M + 1) / V` of the slots, with `M` polylogarithmic in the scale `V`, must be
  at most `ε / 4`, so the scale must be large against `1 / ε`; with the scale equal to `W` this
  makes the threshold polynomial in `1 / ε`, and a threshold polylogarithmic in `1 / ε` needs a
  scale beyond `W`. The source has the same feature: its threshold size `k₀(η, f, ε)` is fixed by
  `D / g(n_i) ≤ ε / (3 f(k))` (eq. (zerothk0), lines 597–602) with `n_i` chosen from `k`. In each
  form the time and the block size are polylogarithmic in the scale, within the form
  `polylog(k / ε)` of the last paragraph of Theorem 1 (lines 150–153) for `ε ≤ 1`. The classical
  depth `O(h(2 k ^ α') + log log (k / ε))` per logical time step is not formalized (classical
  computation takes no time step);
* the restrictions of `exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo` and of the
  composite theorems it rests on remain.

Design choices of the simulation, not restrictions: Theorem 1 asserts that a simulation exists
(line 150), and the simulation here meets its space and `ε` bounds with the following choices,
each paid for in the bounds proved.

* Inside a rectangle of a Steane tower the schedule is sequential, and the circuit at level `0`
  has one gate per time step. The source fixes no schedule for the concatenated code; the idle
  time steps this adds carry wait locations, all counted, and enter only the constants of the
  time and location bounds.
* The two candidate towers of a gate slot both run, in parallel, in the same window of the clock,
  and the last time step of every tower is the first time step `t₀` of the step of the protocol
  that injects its pair. The source uses up to two ancilla preparations per logical location
  (lines 597 and 655) and may prepare the ancillas of upcoming gates in parallel (line 511); here
  the noise acts on both towers and the space bound counts both.

The proof counts the failure of a tower twice (the factor `2` in the bound `ε / 2 + 2 |Ct| φ p`);
this is a matter of constants in the proof and is not visible in the statement.

This is not Theorem 1 of the source. Documented in `docs/paper-gaps/gottesman_unencoding.tex`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Theorem 1 and §§6–7.
-/

open Finset Matrix

namespace SingleShotCSSFamily

open SingleShotCSS SingleShotCSS.CliffCompile SingleShotBlocks SingleShotBlocks.TeleChain HGPSSF
  FTQCLean.Tower CliffordWord ComposableFT

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean FTQCLean.Tower.Steane in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through measured slots of the
concatenated 15-bit code, within `ε` in total variation, with constants independent of `ε` at
every scale of the number of logical qubits** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines
139–154, with its last paragraph, lines 150–153; §6, lines 441–449, line 573 and line 580; §7,
lines 597–602 and eq. (choosei)). This is not Theorem 1 of the source: the scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies.

In words: there are `s`, a threshold `pT > 0` and, for every `βt`, constants `C, C', K₀, c₀, e₀`
that do not depend on `ε`, such that for every `ε > 0`, every scale `V` and every count `W` of
logical qubits with `Scale c₀ e₀ ε V W`, that is `W ≤ V`, `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and
`c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`, there are a member `m` of the family and a number `B ≥ 4` of
blocks with `W ≤ B k_m`, at most `η / R · W` physical data qubits and
`N ≤ K₀ (⌊log₂ V⌋ + 1) ^ 2` qubits per block, and for every logical Clifford+T circuit `Ct` on
`2 Np` blocks within the budget `16 |Ct| + 2 + Np ≤ V ^ βt`, the protocol `Pr` at the scale `V`
and the exponent `slotBudgetExp + 1 = 38`, with towers at the level `towerLevel βt V`, satisfies
the conclusions listed in `exists_protocol_of_cliffordTCircuit_of_slotMeasure`, with the scale
`V` in the tower level, the budget of the circuit and the powers of the logarithm, and the count
`W` in the space: at every time step of the clock of the menu, and on every branch at every time
step of the timeline with the engine used in place, at most `η / R · W` qubits are alive, the
horizon is at most `(Ni + Nt + 1) C (⌊log₂ V⌋ + 1) ^ 38` time steps and there are at
most `(Ni + Nt + 1) C' W (⌊log₂ V⌋ + 1) ^ 38` counted locations, for `Ni = Np` initial pairs and
`Nt` gate slots, and at every rate `p ≤ pT` the law of the logical outcomes is within `ε` of the
output law `ctLaw` of `Ct`. Under the guarantees `MenuGuarantee` of the conclusion, the law in
the statement is, on the clock of the protocol, the Born rule of time-ordered products of
time-step operators (`ctTeleProtocol_towerLawM_eq_bornInterleaved`, in
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Interleaved.lean`).

So, for every `ε`, the bounds on space, on time per protocol step and on locations per protocol
step hold with constants independent of `ε` at every scale `V` of the count `W`, the shape of the
last paragraph of Theorem 1 (lines 150–153), in which the block size is chosen from the number of
logical qubits (lines 597–602, eq. (choosei)) and `ε` enters through the ancilla factories and
the threshold size `k₀`. The two cases are the corollaries
`exists_protocol_of_cliffordTCircuit_of_slotMeasure` (`V = W`, for every `W ≥ W₀(ε)`) and
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_polylog` (`V = W ⌈1 / ε⌉`, with an explicit
threshold). Not formalized: the classical depth `O(h(2 k ^ α') + log log (k / ε))` per logical
time step of the source (classical computation takes no time step here).

The proof applies `exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo` at `ε / 2`
(`SingleShotCSS.Scale.half`) with the quality `slotMagicPT_quality`, the intermediate families
`slotIdealOut` with the refinements `slotIdealOut_refines`, and the agreement
`slotMagicPT_agreeUpTo`, with one failure bound `φ` for every logical qubit, read at the rate
`k p` of the core with `k = slotPadConst` and taken with the bound `M = (m + 1) (m + m²)` on the
locations of the wait completion of a CSS state on `m = 2 N + 15 ^ r` qubits, `r = towerLevel βt V`
(`Steane.towerBase_le_of_isTowerPrep`). Then `n_T ≤ |Ct| ≤ V ^ βt` (`tCount_le_length`),
`V ^ βt φ p ≤ (M + 1) / V` (`slotFailBound_le_of_le_half`, for
`p ≤ min pairThreshold slotThreshold`), and `(M + 1) / V ≤ ε / 4`
(`slotFailBound_le_of_scale`): `M` is polylogarithmic in the scale, so the failure term is paid by
the scale bound `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`, not by the count. The constants are
`c₀ = 2 c₁ + 20 (2 K₀ + (4 (βt + 1)) ^ 4 + 1) ^ 3` and `e₀ = max e₁ 12`, with `(c₁, e₁)` those of
`exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`. The guarantees at `ε / 2` hold at `ε`
(`CSSProtocol.Guarantee.mono_eps`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W →
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) V m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) V m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * W) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * W) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo hη
  have hθ0 : 0 < Steane.pairThreshold :=
    (injSteaneThreshold_pos one_pos 0).trans_le (min_le_left _ _)
  refine ⟨s, hs, min pT (min Steane.pairThreshold slotThreshold),
    lt_min hpT (lt_min hθ0 slotThreshold_pos), fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h2⟩ := h βt slotBudgetExp pairBudgetExp_le_slotBudgetExp
  -- the constant `20 C₁ ^ 3` pays for the failure bound of the slots at the scale
  set C₁ := 2 * K₀ + (4 * (βt + 1)) ^ 4 + 1 with hC₁
  refine ⟨C, C', K₀, 2 * c₀ + 20 * C₁ ^ 3, max e₀ 12, fun ε hε V W hVW => ?_⟩
  have hW1 : 1 ≤ W := hVW.one_le (by positivity)
  have hV1 : 1 ≤ V := hW1.trans hVW.le
  obtain ⟨m, B, hk, hBN, hN, hB4, h3⟩ := h2 (ε / 2) (half_pos hε) V W
    (hVW.mono (Nat.le_add_right _ _) (le_max_left _ _) le_rfl).half
  refine ⟨m, B, hk, hBN, hN, hB4, fun Np hNp hB inp Ct hbud => ?_⟩
  intro Pr alt ZT outsT Zt
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hM, h8⟩ := h3 Np hNp hB inp Ct hbud
  have hle := min_le_left pT (min Steane.pairThreshold slotThreshold)
  have hεε : ε / 2 ≤ ε := half_le_self hε.le
  have hMZ := hM ZT (fun q => card_slotMagicPT_rm15_le _ q βt V le_rfl)
    fun q => depth_slotMagicPT_rm15_le _ q βt V le_rfl
  have hwc := Pr.isWaitComplete_menuPT alt Zt
    (Pr.isWaitComplete_tSlotPT ZT (fun q => isWaitComplete_slotMagicPT _ q _ _) _)
  refine ⟨h1, h2, h3, h4, h5, (h6.of_le hle).mono_eps hεε,
    fun c => ((h7 c).of_le hle).mono_eps hεε, hMZ.1, hwc,
    F.ctTeleProtocol_menu_out_located s hs _ βt _ V m B hNp hB inp Ct
      (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V) hMZ.1 hwc,
    hMZ.2,
    fun d => F.ctTeleProtocol_inPlace_width_le s hs _ βt _ V m B hNp hB inp Ct
      (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V) d hMZ.1 hwc hMZ.2,
    fun p hp d w hw κN hκ0 hκ1 hκT => ?_⟩
  clear hMZ hwc
  have hBd : 0 < 2 * Np := by omega
  -- the rate is nonnegative: a read-out location of the first block
  have hQ : 0 < Fintype.card (Qb (κ m) (ι m)) := by
    have := hk.trans (Nat.mul_le_mul_left B (Nat.sub_le _ _))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at this; omega
  obtain ⟨q₀⟩ := Fintype.card_pos_iff.1 hQ
  have hp0 : 0 ≤ p := hw.rate_nonneg (Sum.inl (Sum.inr (0, (⟨0, by omega⟩, q₀))))
  -- one failure bound for every logical qubit
  set N := Fintype.card (Qb (κ m) (ι m)) with hNdef
  set M : ℕ := ((2 * N + 15 ^ towerLevel βt V) + 1) *
    ((2 * N + 15 ^ towerLevel βt V) + (2 * N + 15 ^ towerLevel βt V) ^ 2) with hMdef
  set k : ℝ := (slotPadConst : ℝ) with hkdef
  set φ : ℝ → ℝ := fun x =>
    (M : ℝ) * ((k * x) * towerRatio (k * x) ^ (2 ^ towerLevel βt V - 1)) +
      (105 * (((steaneBadConst + 1 : ℕ) : ℝ) * (k * x))) ^ (2 ^ towerLevel βt V) / 105 with hφ
  have hk0 : 0 < k := Nat.cast_pos.2 slotPadConst_pos
  have hb : ∀ x : ℝ, 0 ≤ x → (rm15Slot.pow (towerLevel βt V)).mal.enumerator (fun _ => x) ≤
      (105 * x) ^ (2 ^ towerLevel βt V) / 105 :=
    fun x hx => enumerator_rm15Slot_pow_le (towerLevel βt V) hx
  have hcard : ∀ q,
      Steane.towerBase (slotPrep (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V))) ≤ M :=
    fun q => by
      have hc := Steane.towerBase_le_of_isTowerPrep (cssState_isTowerPrep (slotChoiCode
        (bellXCode (hgpEngineCode (F.H m))) (pairLogZ (hgpEngineCode (F.H m)) q)
        (rm15Slot.pow (towerLevel βt V))))
      rw [Fintype.card_sum, Fintype.card_sum, ← two_mul, card_rm15Slot_pow] at hc
      exact hc
  have hrat : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * towerRatio x ^ (2 ^ towerLevel βt V - 1) :=
    fun x hx => mul_nonneg hx (pow_nonneg (Steane.towerRatio_nonneg hx) _)
  have hφle : ∀ q (x : ℝ), 0 ≤ x →
      (Steane.towerBase (slotPrep (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V))) :
          ℝ) * ((k * x) * towerRatio (k * x) ^ (2 ^ towerLevel βt V - 1)) +
        (105 * (((steaneBadConst + 1 : ℕ) : ℝ) * (k * x))) ^ (2 ^ towerLevel βt V) / 105 ≤
      φ x := fun q x hx =>
    add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hcard q))
      (hrat _ (mul_nonneg hk0.le hx))) le_rfl
  have hqual : ∀ q, (ZT q).Quality (magicSp (hgpEngineCode (F.H m)) q)
      (slotFail (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V))
      Steane.pairThreshold Steane.badConst φ := fun q =>
    (slotMagicPT_quality _ q _ (towerLevel βt V) hb).mono le_rfl le_rfl le_rfl
      fun x hx _ => hφle q x hx
  have hagree : ∀ q, (ZT q).AgreeUpTo (outsT q)
      (slotIdealOut (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V))
      Steane.pairThreshold φ := fun q =>
    ⟨fun hμ hp hpθ hΦ => ((slotMagicPT_agreeUpTo _ q _ (towerLevel βt V) hb).fail_le hμ hp hpθ
      hΦ).trans (hφle q _ hp)⟩
  have key := h8 ZT outsT
    (fun q => slotIdealOut (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V))
      (towerLevel βt V))
    (fun q => slotFail (hgpEngineCode (F.H m)) q (rm15Slot.pow (towerLevel βt V))
      (towerLevel βt V))
    Steane.pairThreshold φ φ hqual
    (fun q o _ hx hxθ => enumerator_slotMagicPT_bad_le _ q _ (towerLevel βt V) o hx hxθ)
    (fun q => slotMagicPT_isOutput_raw _ q _ (towerLevel βt V)) hagree
    (fun q => slotIdealOut_refines _ q _ (towerLevel βt V)) p (hp.trans (min_le_left _ _))
    (hp.trans ((min_le_right _ _).trans (min_le_left _ _))) d w hw κN hκ0 hκ1 hκT
  refine ⟨key.1, key.2.trans ?_⟩
  -- the number of `T` gates times the failure bound of a slot is at most `ε / 2`
  have hs : p ≤ slotThreshold := hp.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hq := slotRate_le_half hs
  have hkp0 : 0 ≤ k * p := mul_nonneg hk0.le hp0
  have hkθ : k * p ≤ Steane.steaneThreshold :=
    (le_div_iff₀' hk0).1 (hp.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hp1 : k * p ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((steaneBadConst + 1 : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.succ_pos _)
    nlinarith
  have hfb := slotFailBound_le_of_le_half (βt := βt) hV1 hp1 (Steane.towerRatio_nonneg hkp0)
    (Steane.towerRatio_le_half hkθ) (by positivity) hq M
  have hev : ((M : ℝ) + 1) / V ≤ ε / 4 := by
    exact_mod_cast slotFailBound_le_of_scale hVW (Nat.le_add_left _ _) (le_max_right _ _) N hN
  have hφ0 : 0 ≤ φ p := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrat _ hkp0))
    (div_nonneg (pow_nonneg (by positivity) _) (by norm_num))
  have ht : (tCount Ct : ℝ) ≤ ((V ^ βt : ℕ) : ℝ) := by
    exact_mod_cast (tCount_le_length Ct).trans (by omega)
  calc ε / 2 + tCount Ct * (φ p + φ p) ≤ ε / 2 + 2 * (((V ^ βt : ℕ) : ℝ) * φ p) := by nlinarith
    _ ≤ ε / 2 + 2 * ((M + 1) / V) := by gcongr
    _ ≤ ε := by linarith

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean FTQCLean.Tower.Steane in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through measured slots of the
concatenated 15-bit code, within `ε` in total variation** (Gottesman `arXiv:1310.2984v3`,
Theorem 1, lines 139–154, for logical Clifford+T circuits, with the `π/8` gate teleported through
`(I ⊗ T)|Φ⟩` and its correction through `(I ⊗ S^b)|Φ⟩`, §6, lines 441–449, line 573 and
line 580). This is not Theorem 1 of the source: the scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies. The towers have a wait location
at every idle time step of every live qubit (line 95), the pair qubits during the slot measurements
included.

In words: there are `s`, a threshold `pT > 0` and, for every `βt`, constants `C, C', K₀` that do
not depend on `ε`, such that for every `ε > 0` there is `W₀` such that for every `W ≥ W₀` there
are a member `m` of the family and a number `B` of blocks with the size bounds of
`exists_protocol_of_cliffordTCircuit_of_slotTowers_upTo`, and
for every logical Clifford+T circuit `Ct` on `2 Np` blocks within the budget
`16 |Ct| + 2 + Np ≤ W ^ βt`, the protocol `Pr` at the exponent `slotBudgetExp + 1`, whose towers
fit the budget of the exponent `slotBudgetExp`, satisfies

* the structural properties and the guarantees `Guarantee` of the protocol and of its branches,
  at `ε`;
* the resource bounds `MenuGuarantee` of the towers of the menu, whose slots with a `T` qubit
  carry the slot towers `slotMagicPT` at the level `r = towerLevel βt W` with the concatenated
  15-bit code at the same level; the two candidate towers of a gate slot run in parallel, in the
  same window of the clock, and the last time step of every tower is the first time step of the
  step that injects its pair (`MenuGuarantee.tower_end`);
* every tower of the menu has a schedule that is wait complete for its output qubits: every qubit
  of the tower has a location at every time step between two of its locations, and every output
  qubit at every time step after its first location until the end of the schedule (line 95);
* every output qubit of a tower carries a location of the tower, and in the clock of the menu it
  has a location at every time step from each of its locations up to the first time step `t₀` of
  the step that injects its pair (`SingleShotCSSFamily.ctTeleProtocol_menu_out_located`); from
  `t₀ + 1` on the engine uses the output qubits in place
  (`SingleShotCSS.CSSProtocol.menuLayout_inPlace`) and acts on the pair at `t₀ + 1`
  (`SingleShotCSS.CSSProtocol.menu_located_pairName`);
* at every time step of the clock of the menu, the slot towers included, at most `η W / R`
  qubits are alive (Theorem 1, line 150; eq. (totalqubits), line 627), and for every choice `d`
  of the data of the physical circuit and every branch `u`, at most `η W / R` qubits are alive at
  every time step of the timeline with the engine used in place on the output qubits of the
  chosen towers (`SingleShotCSSFamily.ctTeleProtocol_inPlace_width_le`);
* at every rate `p ≤ pT`, for every choice `d` of the data of the physical circuit, every local
  stochastic fault-set law `w` of rate `p` on the locations of the towers of the menu and the
  counted cells, and every adversary's kernel `κN` as in
  `isProbDist_towerLawM_and_eq_physAdaptLawM`, reading the records of the towers, the raw slot
  outcomes included, the composite law `towerLawM` with the physical outputs `slotOutRaw` of the
  slot towers is a probability law, and its law of the logical outcomes `readFin` is within
  `ε` in total variation of the output law `ctLaw` of `Ct`.

The constants `C, C', K₀` are chosen before `ε` and the threshold size `W₀` after it. This is
`exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale` at the scale `V = W`
(`SingleShotCSS.exists_threshold_of_scale`). -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure (F : SingleShotCSSFamily κ ι D R)
    {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ W ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt W)) (towerLevel βt W)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) W m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
              (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 W + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * W) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * W) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h⟩ := h βt
  have h' := SingleShotCSS.exists_threshold_of_scale h
  exact ⟨C, C', K₀, h'⟩

open SingleShotBlocks.Phys ConstantOverheadJointNoise CSSTower ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit CSSInput PhaseTeleport FTQCLean FTQCLean.Tower.Steane in
-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Simulation of logical Clifford+T circuits by gate teleportation through measured slots of the
concatenated 15-bit code, within `ε` in total variation, with overhead polylogarithmic in `W / ε`
above an explicit threshold size** (Gottesman `arXiv:1310.2984v3`, Theorem 1, lines 139–154,
with its last paragraph, lines 150–153; §7, lines 597–602 and eq. (choosei)). This is not
Theorem 1 of the source: the scope restriction of
`FTQCLean/FT/ConstantOverhead/HGP/CliffordT/Vanishing.lean` applies.

In words: there are `s`, a threshold `pT > 0` and, for every `βt`, constants `C, C', K₀, c₀, e₀`
that do not depend on `ε`, such that for every `ε > 0` and every number `W` of logical qubits
above the explicit threshold `c₀ (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ e₀ ≤ W`, a condition polylogarithmic
in `W / ε`, the conclusions of `exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale` hold at
the scale `V = W ⌈1 / ε⌉` (`SingleShotCSS.Scale.of_ceil`): blocks of
`N ≤ K₀ (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ 2` qubits, at most `η / R · W` physical data qubits and at most
`η / R · W` qubits alive at every time step, on the clock of the menu and in place, a horizon of
at most `(Ni + Nt + 1) C (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ 38` time steps and at most
`(Ni + Nt + 1) C' W (⌊log₂ (W ⌈1 / ε⌉)⌋ + 1) ^ 38` counted locations, for every logical
Clifford+T circuit within the budget `16 |Ct| + 2 + Np ≤ (W ⌈1 / ε⌉) ^ βt`, and at every rate
`p ≤ pT` an output law within `ε` of the law of the circuit. The towers are at the level
`towerLevel βt (W ⌈1 / ε⌉) = ⌈log₂ ((βt + 1) ⌈log₂ (W ⌈1 / ε⌉)⌉ + 1)⌉`, which grows like
`log log (W / ε)`: the level is adapted to `ε`.

This is the shape of the last paragraph of Theorem 1 (lines 150–153): for every `ε`, space at
most `η / R · W`, time and locations per protocol step polylogarithmic in `W / ε` with constants
independent of `ε`, and a threshold size polylogarithmic in `1 / ε`. The remaining differences:
the block size is polylogarithmic in `W / ε`, where the source chooses it from the number of
logical qubits alone (lines 597–602, eq. (choosei)); the classical depth
`O(h(2 k ^ α') + log log (k / ε))` per logical time step is not formalized; the other
restrictions of the module docstring apply. -/
theorem exists_protocol_of_cliffordTCircuit_of_slotMeasure_polylog
    (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η) :
    ∃ (s : ℕ) (hs : 0 < s) (pT : ℝ), 0 < pT ∧ ∀ βt : ℕ,
      ∃ (C : ℕ) (C' : ℝ) (K₀ c₀ e₀ : ℕ), ∀ ε : ℝ, 0 < ε → ∀ W : ℕ,
      c₀ * (Nat.log 2 (W * ⌈1 / ε⌉₊) + 1) ^ e₀ ≤ W →
      let V := W * ⌈1 / ε⌉₊
      ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ η / R * W ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧ 4 ≤ B ∧
        ∀ (Np : ℕ) (hNp : 0 < Np) (hB : 2 * Np + 2 ≤ B)
          (inp : Fin (2 * Np) → cssLogPiv (hgpEngineCode (F.H m)) → Bool)
          (Ct : List (CTStep (2 * Np) (cssLogPiv (hgpEngineCode (F.H m))))),
          16 * Ct.length + 2 + Np ≤ V ^ βt →
          let Pr := F.ctTeleProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) V m B hNp
            hB inp Ct
          let alt := F.ttAlt m (by omega) Ct
          let ZT := fun q => slotMagicPT (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
          let outsT := fun q => slotOutRaw (hgpEngineCode (F.H m)) q
            (rm15Slot.pow (towerLevel βt V)) (towerLevel βt V)
          let Zt := Pr.tSlotPT ZT (ttTQubit (by omega) Ct Np)
          IsWellScheduled Pr.tele Pr.link Pr.init₁ Pr.init₂ ∧
          (∀ c, (Pr.prep c).SynFree) ∧ (∀ k, (alt k).SynFree) ∧ Nonempty Pr.PhysData ∧
          (∀ x ∈ CnotCompile.finData hB Pr.rounds,
            x.1 = Fin.last _ ∧ schedOcc (CliffCompile.tele hB (ttPairs (by omega) Ct))
              (CnotCompile.initL hB) (CnotCompile.initR hB)
              (2 * (ttPairs (by omega) Ct).length) x.2 = 1) ∧
          Pr.Guarantee (η / R * W) (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
            (2 * (D + D + D - 1) + 2) pT ε ∧
          (∀ c : ℕ → Bool,
            (F.ctBranchProtocol s hs (2 * (D + D + D - 1) + 2) βt (slotBudgetExp + 1) V m B hNp hB
              inp Ct c).Guarantee
              (η / R * W) (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
              (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) (2 * D)
              (2 * (D + D + D - 1) + 2) pT ε) ∧
          Pr.MenuGuarantee alt Zt (C * (Nat.log 2 V + 1) ^ (slotBudgetExp + 1))
            (C' * W * ((Nat.log 2 V + 1 : ℕ) : ℝ) ^ (slotBudgetExp + 1)) ∧
          (∀ t, (Pr.menuPT alt Zt t).sched.IsWaitComplete
            (univ.map (Pr.menuPT alt Zt t).out.out)) ∧
          (∀ t o, (∃ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support) ∧
            ∀ l₀ : (Pr.menuTowers alt Zt t).Loc,
            (Pr.menuPT alt Zt t).out.out o ∈ ((Pr.menuTowers alt Zt t).frag.op l₀).support →
            ∀ u, (Pr.menuLayout alt Zt).time (.inr (.inr ⟨t, l₀⟩)) ≤ u →
            u ≤ ((menuStep _ _ t : ℕ) + 1) * (Pr.period * (Pr.s * Pr.S₀ + 2)) →
            ∃ l, Sum.inr (Sum.inr ⟨t, (Pr.menuPT alt Zt t).out.out o⟩) ∈
              (Pr.menuLayout alt Zt).qubits l ∧ (Pr.menuLayout alt Zt).time l = u) ∧
          (∀ D', ((Pr.menuTimeline alt Zt).width D' : ℝ) ≤ η / R * W) ∧
          (∀ (d : Pr.PhysData) u D',
            ((Pr.inPlaceTimeline (CnotCompile.injective_init hB) d alt Zt u).width D' : ℝ) ≤
              η / R * W) ∧
          ∀ p, p ≤ pT → ∀ (d : Pr.PhysData) (w : Finset (Pr.MenuLoc alt Zt) → ℝ),
            IsLocalStochastic w (fun _ => p) →
          ∀ (κN : Finset (Pr.MenuLoc alt Zt) → TowerRec (Pr.menuTowers alt Zt) →
            (Pr.physSpec (CnotCompile.injective_init hB) d).Strategy ×
              TowerChoice (Pr.menuTowers alt Zt) → ℝ),
            (∀ Ψ s' x, 0 ≤ κN Ψ s' x) → (∀ Ψ s', ∑ x, κN Ψ s' x = 1) →
            (∀ Ψ s' s'' tc, ∑ S, κN Ψ s' (S, tc) = ∑ S, κN Ψ s'' (S, tc)) →
            IsProbDist
              ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m)))
                  (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                  (ttGamma (F.H m) (by omega) Ct))
                (fun _ => d.finalBasis)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                  (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                  ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                w κN) ∧
            tvDist
              (fiberWeight (fun o => CliffCompile.readFin hB Pr.rounds o.2)
                ((Pr.physSpec (CnotCompile.injective_init hB) d).towerLawM (Pr.menuPT alt Zt)
                  (Pr.menuOuts alt (ttTQubit (by omega) Ct Np) ZT outsT)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).branchCtrl
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m)))
                    (CnotCompile.finData hB Pr.rounds) (fun _ => d.finalBasis)
                    (ttGamma (F.H m) (by omega) Ct))
                  (fun _ => d.finalBasis)
                  ((Pr.physSpec (CnotCompile.injective_init hB) d).adaptFrames
                    (ssfDecS (F.H m) B) (ssfDecS₁ (F.H m))
                    ((logRead (F.H m)).prod (logReadZ (F.H m))) (ttGamma (F.H m) (by omega) Ct))
                  (fun f => menuPick Np fun k => ttUse (ttRule (by omega) Ct (ttHist f)) Ct k)
                  w κN))
              (ctLaw inp (fun i => d.finalBasis (CnotCompile.dataBlock hB i)) Ct) ≤ ε := by
  obtain ⟨s, hs, pT, hpT, h⟩ := F.exists_protocol_of_cliffordTCircuit_of_slotMeasure_scale hη
  refine ⟨s, hs, pT, hpT, fun βt => ?_⟩
  obtain ⟨C, C', K₀, c₀, e₀, h⟩ := h βt
  exact ⟨C, C', K₀, c₀, e₀, fun ε hε W hW => h ε hε _ W (Scale.of_ceil hε hW)⟩

end SingleShotCSSFamily
