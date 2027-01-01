/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.ErrorClass
import FTQCLean.FT.Tower.CSS.Circuits.SelectCircuit

/-!
# Biased noise in circuits of `CPHASE` gates

The scheme of P. Aliferis and J. Preskill for biased noise (arXiv:0710.1301) uses preparations of
`|+⟩`, measurements of `X` and `CPHASE` gates. These operations commute with `Z`, up to the flip of
a measured bit, so a device can perform them with *dephasing* faults at a rate `ε` much larger than
the rate `ε'` of the other faults.

Such a circuit is a CSS circuit (`CSSTower.Circuit`) up to Hadamard gates: with a Hadamard on the
target qubits a `CPHASE` is a `CNOT`, `|+⟩` is `|0⟩` and a measurement of `X` is one of `Z`. The
*frame* `σ` names the qubits on which the Hadamard acts, and a circuit is a phase circuit in the
frame `σ` (`CSSTower.Circuit.IsPhase`) when it comes from preparations of `|+⟩`, measurements of `X`
and `CPHASE` gates. A fault of a `CNOT` of the frame is dephasing (`CSSTower.Op.Dephasing`) when it
is a `Z` operator before the Hadamards: it has no `X` part on a qubit outside the frame and no `Z`
part on a qubit in it.

The noise has two kinds of faults per location, as in `CSSTower.SelectCircuit.biased`: the kind
`inl l`, of rate `ε`, is a dephasing fault of a gate or an arbitrary fault of a preparation or a
measurement, and the kind `inr l`, of rate `ε'`, an arbitrary fault. For the frame without qubits
this contains the biased noise of the CSS circuits (`CSSTower.Circuit.biased_real`).

At a preparation or a measurement of a phase circuit the part of the fault in the picture in which
the location is random is a shift of the tape (`CSSTower.SelectCircuit.lawOf_outcome_clean`): `X` on
`|+⟩` is trivial.

## Main definitions

* `CSSTower.Op.Dephasing`: the dephasing faults of a location in a frame.
* `CSSTower.SelectCircuit.biased`: the noisy circuit with the two kinds of faults.
* `CSSTower.Circuit.IsPhase`: the circuits of `CPHASE` gates.
* `CSSTower.SelectCircuit.clean`: the faults without the trivial parts.

## Main statements

* `CSSTower.Circuit.biased_real`: the biased noise of CSS circuits.
* `CSSTower.SelectCircuit.lawOf_outcome_clean`: the trivial parts do not change the outcome
  distribution.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section II; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset

namespace CSSTower

/-! ### Dephasing faults -/

/-- **A dephasing fault** of a location in the frame `σ`: at a gate the fault has no `X` part on a
qubit outside the frame and no `Z` part on a qubit in the frame; at a preparation or a measurement
every fault is counted as dephasing. -/
def Op.Dephasing {Q : Type} (σ : Q → Bool) : Op Q → Fault → Prop
  | .prep _, _ => True
  | .meas _, _ => True
  | .cnot a b _, f => (bif σ a then f.2.1.1 else f.1.1.1) = 0 ∧
      (bif σ b then f.2.1.2 else f.1.1.2) = 0
  | .wait q, f => (bif σ q then f.2.1.1 else f.1.1.1) = 0

theorem Op.dephasing_zero {Q : Type} (σ : Q → Bool) (op : Op Q) : op.Dephasing σ 0 := by
  cases op with
  | cnot a b h => exact ⟨by cases σ a <;> rfl, by cases σ b <;> rfl⟩
  | wait q => change (bif σ q then _ else _) = _; cases σ q <;> rfl
  | _ => trivial

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- The location with a given label. -/
noncomputable def opAt (l : C.L) : Op C.Q :=
  (Classical.choose (List.mem_map.mp (C.complete l))).2

theorem opAt_mem (l : C.L) : (l, C.opAt l) ∈ C.prog := by
  obtain ⟨h1, h2⟩ := Classical.choose_spec (List.mem_map.mp (C.complete l))
  have : (l, C.opAt l) = Classical.choose (List.mem_map.mp (C.complete l)) :=
    Prod.ext h2.symm rfl
  rw [this]
  exact h1

theorem opAt_eq {x : C.L × Op C.Q} (hx : x ∈ C.prog) : C.opAt x.1 = x.2 := by
  have h : ((x.1, C.opAt x.1) : C.L × Op C.Q) = x :=
    List.inj_on_of_nodup_map C.nodup (C.opAt_mem x.1) hx rfl
  exact (Prod.ext_iff.mp h).2

/-- **A circuit of preparations of `|+⟩`, measurements of `X` and `CPHASE` gates**, seen as a CSS
circuit with a Hadamard on the qubits of the frame `σ`: a preparation or a measurement has the basis
`X` outside the frame and `Z` in the frame, and every gate is a `CNOT` with its control outside the
frame and its target in the frame, that is `(1 ⊗ H) CZ (1 ⊗ H)`. -/
def IsPhase (σ : C.Q → Bool) : Prop :=
  ∀ x ∈ C.prog, match x.2 with
    | .prep q => C.basis x.1 = !σ q
    | .meas q => C.basis x.1 = !σ q
    | .cnot a b _ => C.basis x.1 = false ∧ σ a = false ∧ σ b = true
    | .wait q => σ q = false

end Circuit

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out)

/-! ### The noise -/

section Noise

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with biased noise** in the frame `σ`: its locations are `inl l`, a dephasing
fault at `l`, and `inr l`, a fault of any kind at `l`. A realization confined to `Φ` has a fault at
`l` only if `inl l` or `inr l` is in `Φ`, and a fault that is not dephasing only if `inr l` is in
`Φ`. -/
noncomputable def biased (σ : C.Q → Bool) : NoisyCircuit (C.L ⊕ C.L) Out where
  Real Φ := {F : C.L → Fault //
    ∀ l, (Sum.inr l ∉ Φ → (C.opAt l).Dephasing σ (F l)) ∧
      (Sum.inl l ∉ Φ → Sum.inr l ∉ Φ → F l = 0)}
  out F := lawOf (C.outcome F.val)
  ideal := lawOf (C.outcome 0)
  isProbDist_out _ := isProbDist_lawOf _
  isProbDist_ideal := isProbDist_lawOf _
  out_empty F := by
    have : F.val = 0 := funext fun l => (F.property l).2 (notMem_empty _) (notMem_empty _)
    change lawOf (C.outcome F.val) = _
    rw [this]

/-- **The biased noise of a CSS circuit** (`CSSTower.biased`, faults without `X` part and other
faults) is biased noise in the frame without qubits. -/
theorem _root_.CSSTower.Circuit.biased_real (D : Circuit Out) {Φ : Finset (D.L ⊕ D.L)}
    (F : (CSSTower.biased D).Real Φ) :
    ∃ F' : (D.toSelect.biased fun _ => false).Real Φ,
      (D.toSelect.biased fun _ => false).out F' = (CSSTower.biased D).out F := by
  refine ⟨⟨F.val, fun l => ⟨fun h => ?_, (F.property l).2⟩⟩, ?_⟩
  · have h1 := (F.property l).1 h
    cases D.toSelect.opAt l with
    | cnot a b hab => exact ⟨congrArg (fun f : PF => f.1.1) h1, congrArg (fun f : PF => f.1.2) h1⟩
    | wait q => exact congrArg (fun f : PF => f.1.1) h1
    | _ => trivial
  · change lawOf (D.toSelect.outcome F.val) = lawOf (D.outcome F.val)
    exact congrArg lawOf (funext (D.outcome_toSelect F.val))

end Noise

/-! ### The trivial parts of the faults -/

/-- A preparation or a measurement. -/
def _root_.CSSTower.Op.isEnd {Q : Type} : Op Q → Bool
  | .prep _ => true
  | .meas _ => true
  | _ => false

/-- **The faults without their trivial parts**: at a preparation or a measurement of basis `X` only
the `Z` part is kept, at one of basis `Z` only the `X` part. -/
noncomputable def clean (F : C.L → Fault) (l : C.L) : Fault :=
  if (C.opAt l).isEnd then if C.basis l then (0, (F l).2) else ((F l).1, 0) else F l

/-- The shift of the tape made by the trivial parts. -/
noncomputable def cleanTape (F : C.L → Fault) (l : C.L) : Bool :=
  if (C.opAt l).isEnd then if C.basis l then (F l).1.1.1 else (F l).2.1.1 else 0

variable {C}

theorem clean_of_isEnd {F : C.L → Fault} {l : C.L} (h : (C.opAt l).isEnd = true) :
    (if C.basis l then (C.clean F l).1 else (C.clean F l).2) = 0 := by
  rw [clean, ite_eq_left h]
  cases C.basis l <;> rfl

theorem clean_of_not_isEnd {F : C.L → Fault} {l : C.L} (h : (C.opAt l).isEnd = false) :
    C.clean F l = F l := by
  rw [clean, ite_eq_right (by simp [h])]

theorem clean_eq_zero {F : C.L → Fault} {l : C.L} (h : F l = 0) : C.clean F l = 0 := by
  rw [clean, h]
  split_ifs <;> rfl

theorem stepPair_clean (F : C.L → Fault) (ω : C.L → Bool) (st : PSt C.Q C.L × PSt C.Q C.L)
    {x : C.L × Op C.Q} (hx : x ∈ C.prog) :
    C.stepPair F ω st x = C.stepPair (C.clean F) (ω + C.cleanTape F) st x := by
  obtain ⟨l, op⟩ := x
  have ho : C.opAt l = op := C.opAt_eq hx
  have key : ∀ (b : Bool) (f : Fault) (w : Bool) (s : PSt C.Q C.L × PSt C.Q C.L),
      (step b l op f.1 w s.1, step (!b) l op f.2 w s.2) =
        (step b l op (if op.isEnd then if b then ((0, f.2) : Fault) else (f.1, 0) else f).1
          (w + if op.isEnd then if b then f.1.1.1 else f.2.1.1 else 0) s.1,
        step (!b) l op (if op.isEnd then if b then ((0, f.2) : Fault) else (f.1, 0) else f).2
          (w + if op.isEnd then if b then f.1.1.1 else f.2.1.1 else 0) s.2) := by
    intro b f w s
    cases op <;> cases b <;> simp [step, Op.isEnd, add_assoc]
  have := key (C.basis l) (F l) (ω l) st
  unfold stepPair clean cleanTape
  simp only [Pi.add_apply, ho]
  exact this

/-- **The trivial parts of the faults shift the tape.** -/
theorem outcome_clean (F : C.L → Fault) (ω : C.L → Bool) :
    C.outcome F ω = C.outcome (C.clean F) (ω + C.cleanTape F) := by
  have h : C.run F ω = C.run (C.clean F) (ω + C.cleanTape F) :=
    List.foldl_ext _ _ _ fun st x hx => by
      unfold stepBoth
      rw [stepPair_clean F ω st hx]
  rw [outcome, outcome, record, record, h]

/-- **The trivial parts of the faults do not change the outcome distribution.** -/
theorem lawOf_outcome_clean [DecidableEq Out] (F : C.L → Fault) :
    lawOf (C.outcome F) = lawOf (C.outcome (C.clean F)) := by
  have h := lawOf_comp_add (AddMonoidHom.id (C.L → Bool)) Function.surjective_id
    (C.cleanTape F) (C.outcome (C.clean F))
  rw [← h]
  exact congrArg lawOf (funext (outcome_clean F))

end SelectCircuit

end CSSTower
