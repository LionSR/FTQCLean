/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LongLines
import FTQCLean.FT.FowlerCircuit.OperationNoise
import FTQCLean.FT.FowlerCircuit.ReusedModel

/-!
# The effect of misreported measurements and wrong preparations

This file adds two kinds of errors to the fault model of the surface code circuit of `1009.3686`,
Fig. 1, in which the ancillas are measured in every round and never reset: the wrong preparation of
an ancilla before the first round, and a measurement of an ancilla that reports the wrong eigenstate
but leaves the ancilla in the right one. The second error changes the measurement record and does
not act on the qubits.

A misreport in round `r` changes the outcomes of the check in the rounds `r` and `r + 1`, because an
outcome is the change of the measured value of the ancilla. It is therefore not equivalent to any
other single error, except in the last round. It triggers the detection events at the times `r` and
`r + 2`, the ends of a line of `LongLines.lean`. A wrong preparation has the effect of a wrong
outcome in the first round.

## Main definitions

* `PlanarCode.opFaultModel`: the fault model with all errors of `PlanarCode.OpFault`.
* `PlanarCode.OpFault.line`, `PlanarCode.OpFault.lineX`: the line of an error in the two matching
  graphs with lines over two rounds.

## Main results

* `PlanarCode.dem_opFaultModel_eq`, `PlanarCode.demX_opFaultModel_eq`: **the detection events and
  the flip of the logical readout caused by a single error** are given by the ends of its line.
-/

open Matrix FlatCircuit Finset ParallelSched

namespace PlanarCode

variable {m C T : ℕ}
variable (O : Serialization (Data m C) (XCheck m C) (ZCheck m C) T)

/-! ### The fault model -/

/-- The slot in which the ancilla `a` is measured in round `r`. -/
def measSlot (r : Fin T) : Anc m C → Slot (Data m C) (XCheck m C) (ZCheck m C) T
  | Sum.inl a => xMeas r a
  | Sum.inr b => zMeas r b

/-- The Pauli operator of an error. A misreport does not act on the qubits. -/
def OpFault.pauli (σ : SinglePauliType) : OpFault m C T → Pauli (QubitR m C)
  | Sum.inl μ => μ.pauliR σ
  | Sum.inr (Sum.inl a) => (ancFlip a).toPauli (Sum.inr a)
  | Sum.inr (Sum.inr _) => 1

/-- The layer before which an error happens. -/
def OpFault.layer : OpFault m C T → ℕ
  | Sum.inl μ => μ.layer
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (r, _)) => 5 * r.val + 4

/-- The measured values that an error changes directly in the record: the reported value for a
misreport, none for the other errors. -/
def OpFault.roFlip (τ : SinglePauliType) :
    OpFault m C T → Fin (circuitR O τ).numMeas → F2
  | Sum.inr (Sum.inr (r, a)) => fun j =>
      if ((circuitR O τ).measStep j).val = O.code (measSlot r a) then 1 else 0
  | _ => 0

/-- **The fault model** with all errors of `PlanarCode.OpFault`, for a final measurement of `τ` on
the data qubits. The operator `σ` exchanges the eigenstates of `τ`. -/
noncomputable def opFaultModel (τ σ : SinglePauliType) : FaultModel (circuitR O τ) where
  Mech := OpFault m C T
  step μ := O.start ((sched m C).slotInstrR τ) (OpFault.layer μ)
  pauli := OpFault.pauli σ
  roFlip := OpFault.roFlip O τ

/-! ### The effect of an error on a parity -/

section Effect

variable {O} {τ σ : SinglePauliType}
variable {I : Slot (Data m C) (XCheck m C) (ZCheck m C) T → CircuitInstr (Qubit m C T)}
variable {w : Fin (O.flat I).numMeas → F2}

/-- A parity `w` contains the measurement of the ancilla `a` in round `r` if and only if it is
changed by a wrong preparation of this ancilla in the circuit with new ancillas. -/
theorem maskAt_measSlot (hI : (sched m C).IsFresh τ I) (r : Fin T) (a : Anc m C) :
    maskAt O w (measSlot r a) = (O.flat I).flipParity w (layerStep O (5 * r.val))
      ((ancFlip a).toPauli (ancQubit r a)) := by
  have h := hI.flipParity_flipPart O w r ((ancFlip a).toPauli (Sum.inr a))
  have h1 : SameParts (flipPart r.val ((ancFlip a).toPauli (Sum.inr a) : Pauli (QubitR m C)))
      ((ancFlip a).toPauli (ancQubit r a) : Pauli (Qubit m C T)) := by
    obtain ⟨h2, h3⟩ := sameParts_lift_toPauli (liftV_single_anc r a) (ancFlip a)
    rw [SameParts, ← h2, ← h3]
    rcases a with a | b <;> constructor <;> funext j <;> rcases j with q | ⟨r', a'⟩ | ⟨r', b'⟩ <;>
      simp [flipPart, lift, liftV, ancFlip, SinglePauliType.toPauli, GenPauli.X_def,
        GenPauli.Z_def, GenPauli.ofX, GenPauli.ofZ]
  rw [← flipParity_congr _ _ _ h1.1 h1.2, h]
  rcases a with a | b <;>
    simp [measSlot, ancFlip, SinglePauliType.toPauli, GenPauli.X_def, GenPauli.Z_def, GenPauli.ofX,
      GenPauli.ofZ, Pi.single_apply]

/-- The effect of a misreport on a parity: the sum of the effects of two wrong preparations in the
circuit with new ancillas, one in the same round and one in the next round. -/
theorem reuseMask_dotProduct_misread (r : Fin T) (a : Anc m C) :
    reuseMask O w ⬝ᵥ (opFaultModel O τ σ).flipVec (Sum.inr (Sum.inr (r, a)) : OpFault m C T) =
      maskAt O w (measSlot r a) +
        if h : r.val + 1 < T then maskAt O w (measSlot ⟨r.val + 1, h⟩ a) else 0 := by
  have h1 : reuseMask O w ⬝ᵥ
      (opFaultModel O τ σ).flipVec (Sum.inr (Sum.inr (r, a)) : OpFault m C T) =
      maskAt O (reuseMask (I' := (sched m C).slotInstrR τ) O w) (measSlot r a) := by
    have h2 : reuseMask O w ⬝ᵥ (circuitR O τ).pauliFlipVec
        (O.start ((sched m C).slotInstrR τ) (5 * r.val + 4)) 1 = 0 := by
      have h3 := flipParity_mul (circuitR O τ) (reuseMask O w) (layerStep O (5 * r.val + 4)) 1 1
      rw [mul_one, left_eq_add] at h3
      exact h3
    refine (dotProduct_add _ _ _).trans ?_
    refine (congrArg₂ (· + ·) h2 ?_).trans (zero_add _)
    simp only [dotProduct, opFaultModel, OpFault.roFlip, mul_ite, mul_one, mul_zero, maskAt]
  rw [h1]
  rcases a with a | b
  · refine (maskAt_reuseMask_x (sched m C) O τ w r a).trans ?_
    simp only [xMaskAt, r.isLt, dite_true, measSlot]
  · refine (maskAt_reuseMask_z (sched m C) O τ w r b).trans ?_
    simp only [zMaskAt, r.isLt, dite_true, measSlot]

/-- The effect of a wrong preparation of an ancilla before the first round. -/
theorem reuseMask_dotProduct_prep (hI : (sched m C).IsFresh τ I)
    (hw : IgnoresAncillaStabilizers O w) (a : Anc m C) :
    reuseMask O w ⬝ᵥ (opFaultModel O τ σ).flipVec (Sum.inr (Sum.inl a) : OpFault m C T) =
      if h : 0 < T then maskAt O w (measSlot ⟨0, h⟩ a) else 0 := by
  have h1 : reuseMask O w ⬝ᵥ (opFaultModel O τ σ).flipVec (Sum.inr (Sum.inl a) : OpFault m C T) =
      (O.flat I).flipParity w (layerStep O (5 * 0)) (lift 0 ((ancFlip a).toPauli (Sum.inr a))) :=
    (congrArg _ (add_zero _)).trans (flipParity_reuseMask_start O w hI hw (Nat.zero_le T) _)
  rw [h1]
  split_ifs with hT
  · obtain ⟨h2, h3⟩ := sameParts_lift_toPauli (liftV_single_anc (⟨0, hT⟩ : Fin T) a) (ancFlip a)
    exact (flipParity_congr _ _ _ h2 h3).trans (maskAt_measSlot hI ⟨0, hT⟩ a).symm
  · have h2 : ∀ v : QubitR m C → F2, (∀ q, v (Sum.inl q) = 0) →
        (liftV 0 v : Qubit m C T → F2) = 0 := fun v hv => by
      funext j
      rcases j with q | ⟨r, _⟩ | ⟨r, _⟩
      · exact hv q
      · exact absurd r.pos hT
      · exact absurd r.pos hT
    have h3 := flipParity_mul (O.flat I) w (layerStep O (5 * 0)) 1 1
    rw [mul_one, left_eq_add] at h3
    refine (flipParity_congr _ _ _ (h2 _ fun q => ?_) (h2 _ fun q => ?_)).trans h3 <;>
      rcases a with a | b <;>
      simp [ancFlip, SinglePauliType.toPauli, GenPauli.X_def, GenPauli.Z_def, GenPauli.ofX,
        GenPauli.ofZ]

end Effect

/-! ### The lines of the errors -/

/-- **The line of an error in the graph of the `Z`-checks** with lines over two rounds. -/
def OpFault.line : OpFault m C T → Option (FullLine m C T)
  | Sum.inl μ => μ.line.map Sum.inl
  | Sum.inr (Sum.inl a) => if h : 0 < T then (ancLine ⟨0, h⟩ a).map Sum.inl else none
  | Sum.inr (Sum.inr (_, Sum.inl _)) => none
  | Sum.inr (Sum.inr (r, Sum.inr b)) => some (Sum.inr (b, r))

/-- **The line of an error in the graph of the `X`-checks** with lines over two rounds. -/
def OpFault.lineX : OpFault m C T → Option (FullLine C m T)
  | Sum.inl μ => μ.lineX.map Sum.inl
  | Sum.inr (Sum.inl a) => if h : 0 < T then (ancLineX ⟨0, h⟩ a).map Sum.inl else none
  | Sum.inr (Sum.inr (r, Sum.inl a)) => some (Sum.inr (a.swap, r))
  | Sum.inr (Sum.inr (_, Sum.inr _)) => none

/-- The effect of an error on a parity is that of the ends of its line, for an effect `Λ` of the
lines that is additive for the lines over two rounds. -/
theorem reuseMask_dotProduct_eq_line {w : Fin (circuit O).numMeas → F2}
    (hw : IgnoresAncillaStabilizers (I := (sched m C).slotInstr) O w) {Λ : FullLine m C T → F2}
    (hΛ : ∀ b r, Λ (Sum.inr (b, r)) = Λ (Sum.inl (.s b.1 b.2 r)) +
      if h : r.val + 1 < T then Λ (Sum.inl (.s b.1 b.2 ⟨r.val + 1, h⟩)) else 0)
    (h : ∀ (cyc : Cycle) (μ : Fault cyc m C T),
      w ⬝ᵥ (faultModel O cyc).flipVec μ = μ.line.elim 0 fun e => Λ (Sum.inl e))
    (μ : OpFault m C T) :
    reuseMask (I := (sched m C).slotInstr) O w ⬝ᵥ (opFaultModel O .Z .X).flipVec μ =
      (OpFault.line μ).elim 0 Λ := by
  have hI := (sched m C).isFresh_slotInstr (T := T)
  have hprep : ∀ (r : Fin T) (a : Anc m C), maskAt (I := (sched m C).slotInstr) O w
      (measSlot r a) = (ancLine r a).elim 0 fun e => Λ (Sum.inl e) := fun r a =>
    (maskAt_measSlot hI r a).trans ((congrArg (w ⬝ᵥ ·) (add_zero _)).symm.trans
      (h .standard (.prep r ⟨0, Nat.one_pos⟩ a)))
  rcases μ with μ | a | ⟨r, a⟩
  · have h1 : reuseMask (I := (sched m C).slotInstr) O w ⬝ᵥ
        (opFaultModel O .Z .X).flipVec (Sum.inl μ : OpFault m C T) =
        w ⬝ᵥ (faultModel O .nondemolition).flipVec μ := by
      refine (congrArg _ (add_zero _)).trans (Eq.trans ?_ (congrArg _ (add_zero _)).symm)
      exact flipParity_fault O hI hw μ μ.sameParts_pauliR
    rw [h1, h, OpFault.line]
    cases μ.line <;> rfl
  · refine (reuseMask_dotProduct_prep hI hw a).trans ?_
    simp only [OpFault.line, hprep]
    split_ifs with hT
    · cases ancLine (⟨0, hT⟩ : Fin T) a <;> rfl
    · rfl
  · refine (reuseMask_dotProduct_misread r a).trans ?_
    simp only [hprep]
    rcases a with a | b
    · simp [ancLine, OpFault.line]
    · exact (hΛ b r).symm

/-- The effect of an error on a parity in the circuit with the final measurement of `X`. -/
theorem reuseMask_dotProduct_eq_lineX {w : Fin (circuitX O).numMeas → F2}
    (hw : IgnoresAncillaStabilizers (I := (sched m C).slotInstrX) O w) {Λ : FullLine C m T → F2}
    (hΛ : ∀ b r, Λ (Sum.inr (b, r)) = Λ (Sum.inl (.s b.1 b.2 r)) +
      if h : r.val + 1 < T then Λ (Sum.inl (.s b.1 b.2 ⟨r.val + 1, h⟩)) else 0)
    (h : ∀ (cyc : Cycle) (μ : Fault cyc m C T),
      w ⬝ᵥ (faultModelX O cyc).flipVec μ = μ.lineX.elim 0 fun e => Λ (Sum.inl e))
    (μ : OpFault m C T) :
    reuseMask (I := (sched m C).slotInstrX) O w ⬝ᵥ (opFaultModel O .X .Z).flipVec μ =
      (OpFault.lineX μ).elim 0 Λ := by
  have hI := (sched m C).isFresh_slotInstrX (T := T)
  have hprep : ∀ (r : Fin T) (a : Anc m C), maskAt (I := (sched m C).slotInstrX) O w
      (measSlot r a) = (ancLineX r a).elim 0 fun e => Λ (Sum.inl e) := fun r a =>
    (maskAt_measSlot hI r a).trans ((congrArg (w ⬝ᵥ ·) (add_zero _)).symm.trans
      (h .standard (.prep r ⟨0, Nat.one_pos⟩ a)))
  rcases μ with μ | a | ⟨r, a⟩
  · have h1 : reuseMask (I := (sched m C).slotInstrX) O w ⬝ᵥ
        (opFaultModel O .X .Z).flipVec (Sum.inl μ : OpFault m C T) =
        w ⬝ᵥ (faultModelX O .nondemolition).flipVec μ := by
      refine (congrArg _ (add_zero _)).trans (Eq.trans ?_ (congrArg _ (add_zero _)).symm)
      exact flipParity_fault O hI hw μ μ.sameParts_pauliRX
    rw [h1, h, OpFault.lineX]
    cases μ.lineX <;> rfl
  · refine (reuseMask_dotProduct_prep hI hw a).trans ?_
    simp only [OpFault.lineX, hprep]
    split_ifs with hT
    · cases ancLineX (⟨0, hT⟩ : Fin T) a <;> rfl
    · rfl
  · refine (reuseMask_dotProduct_misread r a).trans ?_
    simp only [hprep]
    rcases a with a | b
    · exact (hΛ a.swap r).symm
    · simp [ancLineX, OpFault.lineX]

/-- The sum over the left boundary of the ends of an additional line. -/
theorem sum_isLeft_lineInc_longLine {E : Line m C T → Vertex m C T × Vertex m C T}
    (hE : E = ends ∨ E = endsX) (b : ZCheck m C) (r : Fin T) :
    ∑ v with IsLeft v, Fowler.lineInc (fullEnds E) (Sum.inr (b, r)) v =
      ∑ v with IsLeft v, Fowler.lineInc E (.s b.1 b.2 r) v +
        if h : r.val + 1 < T then
          ∑ v with IsLeft v, Fowler.lineInc E (.s b.1 b.2 ⟨r.val + 1, h⟩) v else 0 := by
  simp only [lineInc_longLine hE, sum_add_distrib]
  split_ifs with h
  · rfl
  · rw [sum_const_zero]

/-- **The effect of a single error on the detection events of the `Z`-checks and on the logical `Z`
readout**: it triggers the detection events at the ends of its line, and flips the readout once for
every end on the left boundary. -/
theorem dem_opFaultModel_eq (μ : OpFault m C T) :
    (∀ d, (dem (circuitR O .Z) (detectorsR O) (opFaultModel O .Z .X)).H d μ =
      (OpFault.line μ).elim 0 fun e => Fowler.lineInc (fullEnds ends) e (vtx d)) ∧
    ∀ u, (dem (circuitR O .Z) (detectorsR O) (opFaultModel O .Z .X)).L u μ =
      (OpFault.line μ).elim 0 fun e => ∑ v with IsLeft v, Fowler.lineInc (fullEnds ends) e v :=
  ⟨fun d => reuseMask_dotProduct_eq_line O
      (Λ := fun e => Fowler.lineInc (fullEnds ends) e (vtx d))
      (ignoresAncillaStabilizers_det O d)
      (fun b r => lineInc_longLine (Or.inl rfl) b r _) (fun cyc μ => dem_H_eq O cyc d μ) μ,
    fun u => reuseMask_dotProduct_eq_line O
      (Λ := fun e => ∑ v with IsLeft v, Fowler.lineInc (fullEnds ends) e v)
      (ignoresAncillaStabilizers_obs O u)
      (fun b r => sum_isLeft_lineInc_longLine (Or.inl rfl) b r)
      (fun cyc μ => dem_L_eq O cyc u μ) μ⟩

/-- **The effect of a single error on the detection events of the `X`-checks and on the logical `X`
readout.** -/
theorem demX_opFaultModel_eq (μ : OpFault m C T) :
    (∀ d, (dem (circuitR O .X) (detectorsRX O) (opFaultModel O .X .Z)).H d μ =
      (OpFault.lineX μ).elim 0 fun e => Fowler.lineInc (fullEnds endsX) e (vtxX d)) ∧
    ∀ u, (dem (circuitR O .X) (detectorsRX O) (opFaultModel O .X .Z)).L u μ =
      (OpFault.lineX μ).elim 0 fun e => ∑ v with IsLeft v, Fowler.lineInc (fullEnds endsX) e v :=
  ⟨fun d => reuseMask_dotProduct_eq_lineX O
      (Λ := fun e => Fowler.lineInc (fullEnds endsX) e (vtxX d))
      (ignoresAncillaStabilizers_detX O d)
      (fun b r => lineInc_longLine (Or.inr rfl) b r _) (fun cyc μ => demX_H_eq O cyc d μ) μ,
    fun u => reuseMask_dotProduct_eq_lineX O
      (Λ := fun e => ∑ v with IsLeft v, Fowler.lineInc (fullEnds endsX) e v)
      (ignoresAncillaStabilizers_obsX O u)
      (fun b r => sum_isLeft_lineInc_longLine (Or.inr rfl) b r)
      (fun cyc μ => demX_L_eq O cyc u μ) μ⟩

end PlanarCode
