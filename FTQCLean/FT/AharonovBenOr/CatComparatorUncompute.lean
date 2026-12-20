import FTQCLean.FT.AharonovBenOr.CatComparatorRecordCuts

/-!
# Reversible flag extraction for a fixed comparator history

The inverse replays the exact same gates and X insertions in reverse
order. This is an algebraic uncompute, not an assumption that actual
noise on a physical reverse circuit matches the forward faults.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

private theorem translate_self (w p : Wires) :
    translate (translate w p) p = w := by
  rcases w with ⟨a, b, c⟩
  rcases p with ⟨d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem positive_self (w : Wires) : positive (positive w) = w := by
  rcases w with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem invertLeft_self (w : Wires) : invertLeft (invertLeft w) = w := by
  rcases w with ⟨a, b, c⟩
  cases a <;> rfl

private theorem invertRight_self (w : Wires) : invertRight (invertRight w) = w := by
  rcases w with ⟨a, b, c⟩
  cases b <;> rfl

def NativeX.undo (f : NativeX) (w : Wires) : Wires :=
  let w := invertRight (translate w ⟨false, f.notRightAfter, false⟩)
  let w := invertLeft (translate w ⟨f.notLeftAfter, false, false⟩)
  let w := positive (translate w f.second)
  let w := invertRight (translate w ⟨false, f.notRightBefore, false⟩)
  let w := invertLeft (translate w ⟨f.notLeftBefore, false, false⟩)
  positive (translate w f.first)

theorem NativeX.undo_eval (f : NativeX) (w : Wires) : f.undo (f.eval w) = w := by
  simp only [NativeX.eval, NativeX.undo, translate_self, positive_self,
    invertLeft_self, invertRight_self]

theorem NativeX.eval_undo (f : NativeX) (w : Wires) : f.eval (f.undo w) = w := by
  simp only [NativeX.eval, NativeX.undo, translate_self, positive_self,
    invertLeft_self, invertRight_self]

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

open SplitX

variable {I : Type} [DecidableEq I]

private theorem putWires_overwrite (s : History.State I) (i : I) (j : Nat) (u v : Wires) :
    putWires (putWires s i j u) i j v = putWires s i j v := by
  unfold putWires
  congr 1
  · funext k
    by_cases h : k = j <;> by_cases h' : k = j + 1 <;> simp [h, h']
  · funext k
    by_cases h : k = (i, j) <;> simp [h]

private theorem putWires_get (s : History.State I) (i : I) (j : Nat) :
    putWires s i j (getWires s i j) = s := by
  rcases s with ⟨cat, tape⟩
  change History.State.mk _ _ = History.State.mk cat tape
  congr 1
  · funext k
    by_cases h : k = j
    · subst k
      simp [getWires]
    · by_cases h' : k = j + 1
      · subst k
        simp [getWires]
      · simp [h, h']
  · funext k
    by_cases h : k = (i, j)
    · subst k
      simp [getWires]
    · simp [h]

def nativeUndoStep (s : History.State I) (a : NativeSlot I) : History.State I :=
  putWires s a.key.1 a.key.2 (a.faults.undo (getWires s a.key.1 a.key.2))

theorem nativeUndoStep_step (s : History.State I) (a : NativeSlot I) :
    nativeUndoStep (nativeStep s a) a = s := by
  simp only [nativeUndoStep, nativeStep, getWires_putWires, NativeX.undo_eval,
    putWires_overwrite, putWires_get]

def nativeUndo (s : History.State I) : List (NativeSlot I) → History.State I
  | [] => s
  | a :: xs => nativeUndoStep (nativeUndo s xs) a

theorem nativeUndo_run (s : History.State I) (xs : List (NativeSlot I)) :
    nativeUndo (nativeRun s xs) xs = s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change nativeUndoStep (nativeUndo (nativeRun (nativeStep s a) xs) xs) a = s
    rw [ih, nativeUndoStep_step]

def computeCopyUndo (s : History.State I) (xs : List (NativeSlot I))
    (keys : List (I × Nat)) (flag : Bool) : History.State I × Bool :=
  let v := nativeRun s xs
  (nativeUndo v xs, flag ^^ keys.all v.tape)

theorem computeCopyUndo_eq (s : History.State I) (xs : List (NativeSlot I))
    (keys : List (I × Nat)) (flag : Bool) :
    computeCopyUndo s xs keys flag = (s, flag ^^ keys.all (nativeRun s xs).tape) := by
  simp only [computeCopyUndo, nativeUndo_run]

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
