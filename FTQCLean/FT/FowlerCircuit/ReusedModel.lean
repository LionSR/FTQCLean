/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.BornRealistic
import FTQCLean.FT.FowlerCircuit.ReusedEquivalence

/-!
# The surface code with ancillas that are measured and not reset

This file describes the noisy syndrome extraction circuit of `1009.3686`, Fig. 1, for the planar
surface code, with one ancilla for every check. A round consists of four `CNOT` layers and one
measurement of every ancilla that does not destroy it. No ancilla is reset. The outcome of a check
in a round is the change of the measured value of its ancilla, and the detection events are the
changes of the outcomes of the checks.

Every operation fails with probability `p`: the `CNOT` gates, the idle steps of the data qubits
during the measurement of the ancillas, the idle qubits at the boundary, the measurements of the
ancillas and the final measurements. As in `1009.3686`, p. 2, a measurement that fails reports the
wrong eigenstate and leaves the ancilla in it. This is an error just before the measurement that
exchanges the two eigenstates.

The detection events and the logical readouts of this circuit respond to every single error as in
the circuit with new ancillas of `PlanarFaults.lean`.

## Main definitions

* `PlanarCode.circuitR O τ`: the circuit, with a final measurement of `τ` on all data qubits.
* `PlanarCode.Fault.pauliR`: the single errors as Pauli operators in this circuit.
* `PlanarCode.detectorsR`, `PlanarCode.detectorsRX`: the detection events of the `Z`-checks and the
  logical `Z` readout, and those of the `X`-checks and the logical `X` readout.

## Main results

* `PlanarCode.dem_detectorsR`, `PlanarCode.dem_detectorsRX`: **every single error triggers the same
  detection events and flips the same logical readout** as in the circuit with new ancillas.
-/

open Matrix FlatCircuit Finset ParallelSched

namespace PlanarCode

variable {m C T : ℕ}

/-- The qubits of the circuit: the data qubits and one ancilla for every check. -/
abbrev QubitR (m C : ℕ) : Type := QbR (Data m C) (XCheck m C) (ZCheck m C)

/-- Equality of qubits is decidable. -/
instance instDecidableEqQubitR : DecidableEq (QubitR m C) := fun a b => instDecidableEqSum a b

variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

/-- **The circuit with measured ancillas that are never reset**: `T` rounds of four `CNOT` layers
and a measurement of all ancillas, followed by the measurement of `τ` on every data qubit. -/
abbrev circuitR (τ : SinglePauliType) : FlatCircuit (QubitR m C) := (sched m C).circR O τ

/-! ### The errors -/

/-- The Pauli operator of an optional error on the qubit `j`. -/
def optPauliR (o : Option SinglePauliType) (j : QubitR m C) : Pauli (QubitR m C) :=
  o.elim 1 fun τ => τ.toPauli j

namespace Fault

variable {cyc : Cycle}

/-- The Pauli operator of an error in the circuit with measured ancillas that are never reset. A
measurement of an ancilla that fails exchanges the two eigenstates before the measurement, and hence
reports the wrong one and leaves the ancilla in it. The operator `σ` describes a wrong final
measurement of a data qubit: `X` for a measurement of `Z` and `Z` for a measurement of `X`. -/
def pauliR (σ : SinglePauliType) : Fault cyc m C T → Pauli (QubitR m C)
  | idle _ _ q τ => τ.toPauli (Sum.inl q)
  | prep _ _ a => (ancFlip a).toPauli (Sum.inr a)
  | before _ _ a τ => τ.toPauli (Sum.inr a)
  | cnot _ g τ => optPauliR τ.val.1 (Sum.inr g.anc) * optPauliR τ.val.2 (Sum.inl g.data)
  | rest _ ρ τ => τ.toPauli ρ.qubit
  | after _ _ a τ => τ.toPauli (Sum.inr a)
  | outcome _ a => (ancFlip a).toPauli (Sum.inr a)
  | final q => σ.toPauli (Sum.inl q)

/-- The round of an error, and `T` for the final measurements. -/
def round : Fault cyc m C T → ℕ
  | idle r _ _ _ => r.val
  | prep r _ _ => r.val
  | before r _ _ _ => r.val
  | cnot r _ _ => r.val
  | rest r _ _ => r.val
  | after r _ _ _ => r.val
  | outcome r _ => r.val
  | final _ => T

end Fault

/-- Two Pauli operators with the same `X` part and the same `Z` part. -/
def SameParts {Q : Type} [Fintype Q] (E E' : Pauli Q) : Prop := E.x = E'.x ∧ E.z = E'.z

theorem liftV_add (r : ℕ) (u v : QubitR m C → F2) :
    (liftV r (u + v) : Qubit m C T → F2) = liftV r u + liftV r v := by
  funext j
  rcases j with q | ⟨r', a⟩ | ⟨r', b⟩ <;> simp only [liftV, Pi.add_apply] <;> split_ifs <;> simp

theorem liftV_zero (r : ℕ) : (liftV r (0 : QubitR m C → F2) : Qubit m C T → F2) = 0 := by
  funext j
  rcases j with q | ⟨r', a⟩ | ⟨r', b⟩ <;> simp [liftV]

theorem liftV_single_data (r : ℕ) (q : Data m C) :
    (liftV r (Pi.single (Sum.inl q) 1) : Qubit m C T → F2) = Pi.single (dq q) 1 := by
  have h := liftV_update_data (T := T) r (0 : QubitR m C → F2) q 1
  rw [liftV_zero] at h
  exact h

theorem liftV_single_anc (r : Fin T) (a : Anc m C) :
    (liftV r.val (Pi.single (Sum.inr a) 1) : Qubit m C T → F2) = Pi.single (ancQubit r a) 1 := by
  rcases a with a | b
  · have h := liftV_update_xa r (0 : QubitR m C → F2) a 1
    rw [liftV_zero] at h
    exact h
  · have h := liftV_update_zb r (0 : QubitR m C → F2) b 1
    rw [liftV_zero] at h
    exact h

/-- A single-qubit error corresponds to the same error on the corresponding qubit. -/
theorem sameParts_lift_toPauli {r : ℕ} {j : QubitR m C} {j' : Qubit m C T}
    (h : (liftV r (Pi.single j 1) : Qubit m C T → F2) = Pi.single j' 1) (τ : SinglePauliType) :
    SameParts (lift r (τ.toPauli j)) (τ.toPauli j' : Pauli (Qubit m C T)) := by
  cases τ <;> simp only [SameParts, lift, SinglePauliType.toPauli, GenPauli.X_def, GenPauli.Z_def,
    GenPauli.ofX, GenPauli.ofZ, Pauli.Y, h, liftV_zero, and_self]

theorem sameParts_lift_optPauli {r : ℕ} {j : QubitR m C} {j' : Qubit m C T}
    (h : (liftV r (Pi.single j 1) : Qubit m C T → F2) = Pi.single j' 1)
    (o : Option SinglePauliType) :
    SameParts (lift r (optPauliR o j)) (optPauli o j' : Pauli (Qubit m C T)) := by
  cases o with
  | none => exact ⟨liftV_zero r, liftV_zero r⟩
  | some τ => exact sameParts_lift_toPauli h τ

theorem SameParts.lift_mul {r : ℕ} {E F : Pauli (QubitR m C)} {E' F' : Pauli (Qubit m C T)}
    (h : SameParts (lift r E) E') (h' : SameParts (lift r F) F') :
    SameParts (lift r (E * F)) (E' * F') := by
  constructor
  · rw [GenPauli.mul_x, ← h.1, ← h'.1]
    exact liftV_add r E.x F.x
  · rw [GenPauli.mul_z, ← h.2, ← h'.2]
    exact liftV_add r E.z F.z

variable {cyc : Cycle}

/-- **The errors of the two circuits correspond to each other**, for a final measurement of `Z`. -/
theorem Fault.sameParts_pauliR (μ : Fault cyc m C T) :
    SameParts (lift μ.round (μ.pauliR .X)) μ.pauli := by
  cases μ with
  | idle r i q τ => exact sameParts_lift_toPauli (liftV_single_data _ q) τ
  | prep r i a => exact sameParts_lift_toPauli (liftV_single_anc r a) _
  | before r i a τ => exact sameParts_lift_toPauli (liftV_single_anc r a) τ
  | cnot r g τ =>
    exact (sameParts_lift_optPauli (liftV_single_anc r g.anc) _).lift_mul
      (sameParts_lift_optPauli (liftV_single_data _ g.data) _)
  | rest r ρ τ =>
    simp only [Fault.pauliR, Fault.pauli, Fault.round]
    rcases ρ.qubit with q | a
    · exact sameParts_lift_toPauli (liftV_single_data _ q) τ
    · exact sameParts_lift_toPauli (liftV_single_anc r a) τ
  | after r i a τ => exact sameParts_lift_toPauli (liftV_single_anc r a) τ
  | outcome r a => exact sameParts_lift_toPauli (liftV_single_anc r a) _
  | final q => exact sameParts_lift_toPauli (liftV_single_data _ q) _

/-- **The errors of the two circuits correspond to each other**, for a final measurement of `X`. -/
theorem Fault.sameParts_pauliRX (μ : Fault cyc m C T) :
    SameParts (lift μ.round (μ.pauliR .Z)) μ.pauliX := by
  cases μ with
  | final q => exact sameParts_lift_toPauli (liftV_single_data _ q) _
  | idle r i q τ => exact (Fault.idle r i q τ : Fault cyc m C T).sameParts_pauliR
  | prep r i a => exact (Fault.prep r i a : Fault cyc m C T).sameParts_pauliR
  | before r i a τ => exact (Fault.before r i a τ : Fault cyc m C T).sameParts_pauliR
  | cnot r g τ => exact (Fault.cnot r g τ : Fault cyc m C T).sameParts_pauliR
  | rest r ρ τ => exact (Fault.rest r ρ τ : Fault cyc m C T).sameParts_pauliR
  | after r i a τ => exact (Fault.after r i a τ : Fault cyc m C T).sameParts_pauliR
  | outcome r a => exact (Fault.outcome r a : Fault cyc m C T).sameParts_pauliR

/-- **The fault model** of the circuit with measured ancillas that are never reset. The errors and
their steps are those of `PlanarFaults.lean`. -/
noncomputable def faultModelR (cyc : Cycle) (τ σ : SinglePauliType) :
    FaultModel (circuitR O τ) where
  Mech := Fault cyc m C T
  step μ := O.start ((sched m C).slotInstrR τ) μ.layer
  pauli := Fault.pauliR σ
  roFlip _ := 0

/-! ### The detection events -/

/-- The detection events `(t, b)` of the `Z`-checks and the logical `Z` readout, computed from the
outcomes of the checks as in the circuit with new ancillas. The outcome of a check in a round is the
change of the measured value of its ancilla (`ParallelSched.checkOutcomes`). -/
noncomputable def detectorsR :
    DetectorData (circuitR O .Z) (Fin (T + 1) × ZCheck m C) Unit where
  det := Matrix.of fun d => reuseMask (I := (sched m C).slotInstr) O ((detectors O).det d)
  obs := Matrix.of fun u => reuseMask (I := (sched m C).slotInstr) O ((detectors O).obs u)

/-- The detection events `(t, a)` of the `X`-checks and the logical `X` readout. -/
noncomputable def detectorsRX :
    DetectorData (circuitR O .X) (Fin (T + 1) × XCheck m C) Unit where
  det := Matrix.of fun d => reuseMask (I := (sched m C).slotInstrX) O ((detectorsX O).det d)
  obs := Matrix.of fun u => reuseMask (I := (sched m C).slotInstrX) O ((detectorsX O).obs u)

/-- The detection events from the outcomes of the checks. -/
theorem detectorsR_mulVec (x : Fin (circuitR O .Z).numMeas → F2) :
    (detectorsR O).det *ᵥ x =
        (detectors O).det *ᵥ checkOutcomes (I := (sched m C).slotInstr) O x ∧
      (detectorsR O).obs *ᵥ x =
        (detectors O).obs *ᵥ checkOutcomes (I := (sched m C).slotInstr) O x :=
  ⟨funext fun _ => reuseMask_dotProduct O _ x, funext fun _ => reuseMask_dotProduct O _ x⟩

theorem detectorsRX_mulVec (x : Fin (circuitR O .X).numMeas → F2) :
    (detectorsRX O).det *ᵥ x =
        (detectorsX O).det *ᵥ checkOutcomes (I := (sched m C).slotInstrX) O x ∧
      (detectorsRX O).obs *ᵥ x =
        (detectorsX O).obs *ᵥ checkOutcomes (I := (sched m C).slotInstrX) O x :=
  ⟨funext fun _ => reuseMask_dotProduct O _ x, funext fun _ => reuseMask_dotProduct O _ x⟩

/-! ### Stabilizers of the ancillas -/

/-- The sum over the ancillas of all rounds of an error on those of round `r`. -/
theorem sum_ite_round {K : Type*} [Fintype K] (r : Fin T) (v : K → F2) (s : ℕ → K → F2)
    (hs : ∀ a, s r.val a = 0) :
    ∑ r' : Fin T, ∑ a, (if r'.val = r.val then v a else 0) * s r'.val a = 0 := by
  refine sum_eq_zero fun r' _ => sum_eq_zero fun a _ => ?_
  split_ifs with h
  · rw [h, hs, mul_zero]
  · exact zero_mul _

theorem ignoresAncillaStabilizers_det (d : Fin (T + 1) × ZCheck m C) :
    IgnoresAncillaStabilizers (I := (sched m C).slotInstr) O ((detectors O).det d) := by
  intro r E
  refine (eventRow_dotProduct _ O d.1 d.2 (κ := 5 * r.val) (by omega) (fixPart r.val E)).trans ?_
  have h := sum_ite_round r (fun a => E.x (Sum.inr (Sum.inl a)))
    ((sched m C).spread ((sched m C).eventZ d.1.val d.2) (5 * r.val))
    fun a => (isEndSum_event d).spread_zero r.val a.1 a.2
  simp only [fixPart, zero_mul, sum_const_zero, add_zero, h]

theorem ignoresAncillaStabilizers_obs (u : Unit) :
    IgnoresAncillaStabilizers (I := (sched m C).slotInstr) O ((detectors O).obs u) := by
  intro r E
  refine (readoutRow_dotProduct _ O leftColumn (κ := 5 * r.val) (by omega)
    (fixPart r.val E)).trans ?_
  have h := sum_ite_round r (fun a => E.x (Sum.inr (Sum.inl a)))
    ((sched m C).spread (fun _ => leftColumn) (5 * r.val))
    fun a => (isEndSum_leftColumn (m := m) (C := C)).spread_zero r.val a.1 a.2
  simp only [fixPart, zero_mul, sum_const_zero, zero_add, h]

theorem ignoresAncillaStabilizers_detX (d : Fin (T + 1) × XCheck m C) :
    IgnoresAncillaStabilizers (I := (sched m C).slotInstrX) O ((detectorsX O).det d) := by
  intro r E
  refine (eventRowX_dotProduct _ O d.1 d.2 (κ := 5 * r.val) (by omega) (fixPart r.val E)).trans ?_
  have h := sum_ite_round r (fun b => E.z (Sum.inr (Sum.inr b)))
    ((sched m C).swap.spread ((sched m C).swap.eventZ d.1.val d.2) (5 * r.val))
    fun b => (isEndSumX_event d).spread_zero r.val b.1 b.2
  simp only [fixPart, zero_mul, sum_const_zero, add_zero, h]

theorem ignoresAncillaStabilizers_obsX (u : Unit) :
    IgnoresAncillaStabilizers (I := (sched m C).slotInstrX) O ((detectorsX O).obs u) := by
  intro r E
  refine (readoutRowX_dotProduct _ O firstRow (κ := 5 * r.val) (by omega)
    (fixPart r.val E)).trans ?_
  have h := sum_ite_round r (fun b => E.z (Sum.inr (Sum.inr b)))
    ((sched m C).swap.spread (fun _ => firstRow) (5 * r.val))
    fun b => (isEndSumX_firstRow (m := m) (C := C)).spread_zero r.val b.1 b.2
  simp only [fixPart, zero_mul, sum_const_zero, zero_add, h]

/-! ### The effect of the single errors -/

/-- The layer of an error belongs to its round. -/
theorem Fault.layer_eq (μ : Fault cyc m C T) :
    (∃ j ≤ 4, μ.round < T ∧ μ.layer = 5 * μ.round + j) ∨ μ.round = T ∧ μ.layer = 5 * T := by
  cases μ with
  | idle r i q τ => exact Or.inl ⟨0, by omega, r.isLt, rfl⟩
  | prep r i a => exact Or.inl ⟨0, by omega, r.isLt, rfl⟩
  | before r i a τ => exact Or.inl ⟨0, by omega, r.isLt, rfl⟩
  | cnot r g τ =>
    exact Or.inl ⟨g.layer.val + 1, by omega, r.isLt, by simp only [layer, round]; omega⟩
  | rest r ρ τ =>
    exact Or.inl ⟨ρ.layer.val + 1, by omega, r.isLt, by simp only [layer, round]; omega⟩
  | after r i a τ => exact Or.inl ⟨4, le_rfl, r.isLt, rfl⟩
  | outcome r a => exact Or.inl ⟨4, le_rfl, r.isLt, rfl⟩
  | final q => exact Or.inr ⟨rfl, rfl⟩

/-- A parity `w` of the outcomes of the checks responds in the same way to a single error in both
circuits. -/
theorem flipParity_fault {τ : SinglePauliType}
    {I : Slot (Data m C) (XCheck m C) (ZCheck m C) T → CircuitInstr (Qubit m C T)}
    (hI : (sched m C).IsFresh τ I) {w : Fin (O.flat I).numMeas → F2}
    (hw : IgnoresAncillaStabilizers O w) (μ : Fault cyc m C T) {E : Pauli (QubitR m C)}
    {E' : Pauli (Qubit m C T)} (hE : SameParts (lift μ.round E) E') :
    (circuitR O τ).flipParity (reuseMask O w) (layerStep O μ.layer) E =
      (O.flat I).flipParity w (layerStep O μ.layer) E' := by
  rw [← flipParity_congr _ _ _ hE.1 hE.2]
  rcases μ.layer_eq with ⟨j, hj, hr, hl⟩ | ⟨hr, hl⟩
  · rw [hl]
    exact flipParity_reuseMask O w hI hw hr hj E
  · rw [hl, hr]
    exact flipParity_reuseMask_final O w hI E

/-- **Every single error triggers the same detection events of the `Z`-checks and flips the logical
`Z` readout in the same way** as in the circuit with new ancillas in every round. -/
theorem dem_detectorsR (μ : Fault cyc m C T) :
    (∀ d, (dem (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)).H d μ =
      (dem (circuit O) (detectors O) (faultModel O cyc)).H d μ) ∧
    ∀ u, (dem (circuitR O .Z) (detectorsR O) (faultModelR O cyc .Z .X)).L u μ =
      (dem (circuit O) (detectors O) (faultModel O cyc)).L u μ := by
  have key : ∀ w : Fin (circuit O).numMeas → F2,
      IgnoresAncillaStabilizers (I := (sched m C).slotInstr) O w →
      reuseMask (I := (sched m C).slotInstr) O w ⬝ᵥ (faultModelR O cyc .Z .X).flipVec μ =
        w ⬝ᵥ (faultModel O cyc).flipVec μ := fun w hw => by
    refine (congrArg _ (add_zero _)).trans (Eq.trans ?_ (congrArg _ (add_zero _)).symm)
    exact flipParity_fault O (sched m C).isFresh_slotInstr hw μ μ.sameParts_pauliR
  exact ⟨fun d => key _ (ignoresAncillaStabilizers_det O d),
    fun u => key _ (ignoresAncillaStabilizers_obs O u)⟩

/-- **Every single error triggers the same detection events of the `X`-checks and flips the logical
`X` readout in the same way** as in the circuit with new ancillas in every round. -/
theorem dem_detectorsRX (μ : Fault cyc m C T) :
    (∀ d, (dem (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)).H d μ =
      (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).H d μ) ∧
    ∀ u, (dem (circuitR O .X) (detectorsRX O) (faultModelR O cyc .X .Z)).L u μ =
      (dem (circuitX O) (detectorsX O) (faultModelX O cyc)).L u μ := by
  have key : ∀ w : Fin (circuitX O).numMeas → F2,
      IgnoresAncillaStabilizers (I := (sched m C).slotInstrX) O w →
      reuseMask (I := (sched m C).slotInstrX) O w ⬝ᵥ (faultModelR O cyc .X .Z).flipVec μ =
        w ⬝ᵥ (faultModelX O cyc).flipVec μ := fun w hw => by
    refine (congrArg _ (add_zero _)).trans (Eq.trans ?_ (congrArg _ (add_zero _)).symm)
    exact flipParity_fault O (sched m C).isFresh_slotInstrX hw μ μ.sameParts_pauliRX
  exact ⟨fun d => key _ (ignoresAncillaStabilizers_detX O d),
    fun u => key _ (ignoresAncillaStabilizers_obsX O u)⟩

end PlanarCode
