import FTQCLean.FT.AharonovBenOr.CatComparatorUncompute

/-!
# Surviving control errors under independently faulty uncompute

The reverse history may carry different X packets. Surviving control
errors have an exact sitewise XOR law even when the tape retains
additional errors. This statement does not bound the tape or flag.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

open SplitX

variable {I : Type} [DecidableEq I]

private theorem xor_cancel_right (a b : Bool) : ((a ^^ b) ^^ b) = a := by
  cases a <;> cases b <;> rfl

theorem undo_controls (f : NativeX) (w : Wires) :
    (f.undo w).left = (w.left ^^ f.leftShift) ∧
      (f.undo w).right = (w.right ^^ f.rightShift) := by
  have h := f.eval_controls (f.undo w)
  rw [f.eval_undo] at h
  constructor
  · rw [h.1, xor_cancel_right]
  · rw [h.2, xor_cancel_right]

def slotControlShift (a : NativeSlot I) (k : Nat) : Bool :=
  if k = a.key.2 then a.faults.leftShift
  else if k = a.key.2 + 1 then a.faults.rightShift else false

theorem nativeStep_control (s : History.State I) (a : NativeSlot I) (k : Nat) :
    (nativeStep s a).cat k = (s.cat k ^^ slotControlShift a k) := by
  have h := a.faults.eval_controls (getWires s a.key.1 a.key.2)
  by_cases hk : k = a.key.2
  · subst k
    simpa [nativeStep, putWires, getWires, slotControlShift] using h.1
  · by_cases hr : k = a.key.2 + 1
    · subst k
      simpa [nativeStep, putWires, getWires, slotControlShift, hk] using h.2
    · simp [nativeStep, putWires, slotControlShift, hk, hr]

theorem nativeUndoStep_control (s : History.State I) (a : NativeSlot I) (k : Nat) :
    (nativeUndoStep s a).cat k = (s.cat k ^^ slotControlShift a k) := by
  have h := undo_controls a.faults (getWires s a.key.1 a.key.2)
  by_cases hk : k = a.key.2
  · subst k
    simpa [nativeUndoStep, putWires, getWires, slotControlShift] using h.1
  · by_cases hr : k = a.key.2 + 1
    · subst k
      simpa [nativeUndoStep, putWires, getWires, slotControlShift, hk] using h.2
    · simp [nativeUndoStep, putWires, slotControlShift, hk, hr]

def controlsParity (xs : List (NativeSlot I)) (k : Nat) : Bool :=
  (xs.map fun a => slotControlShift a k).foldr Bool.xor false

theorem nativeRun_control (s : History.State I) (xs : List (NativeSlot I)) (k : Nat) :
    (nativeRun s xs).cat k = (s.cat k ^^ controlsParity xs k) := by
  induction xs generalizing s with
  | nil => exact (Bool.xor_false _).symm
  | cons a xs ih =>
    change (nativeRun (nativeStep s a) xs).cat k =
      (s.cat k ^^ (slotControlShift a k ^^ controlsParity xs k))
    rw [ih, nativeStep_control, Bool.xor_assoc]

theorem nativeUndo_control (s : History.State I) (xs : List (NativeSlot I)) (k : Nat) :
    (nativeUndo s xs).cat k = (s.cat k ^^ controlsParity xs k) := by
  induction xs with
  | nil => exact (Bool.xor_false _).symm
  | cons a xs ih =>
    change (nativeUndoStep (nativeUndo s xs) a).cat k =
      (s.cat k ^^ (slotControlShift a k ^^ controlsParity xs k))
    rw [nativeUndoStep_control, ih, Bool.xor_assoc,
      Bool.xor_comm (controlsParity xs k)]

theorem uncompute_control_ne_iff (s : History.State I) (forward reverse : List (NativeSlot I))
    (k : Nat) :
    (nativeUndo (nativeRun s forward) reverse).cat k ≠ s.cat k ↔
      controlsParity forward k ≠ controlsParity reverse k := by
  rw [nativeUndo_control, nativeRun_control]
  cases s.cat k <;> cases controlsParity forward k <;>
    cases controlsParity reverse k <;> decide

theorem uncompute_control_eq_of_slotwise (s : History.State I)
    (forward reverse : List (NativeSlot I)) (k : Nat)
    (h : forward.map (fun a => slotControlShift a k) =
      reverse.map (fun a => slotControlShift a k)) :
    (nativeUndo (nativeRun s forward) reverse).cat k = s.cat k := by
  have hp : controlsParity forward k = controlsParity reverse k :=
    congrArg (fun bits => bits.foldr Bool.xor false) h
  by_cases he : (nativeUndo (nativeRun s forward) reverse).cat k = s.cat k
  · exact he
  · exact ((uncompute_control_ne_iff s forward reverse k).mp he hp).elim

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
