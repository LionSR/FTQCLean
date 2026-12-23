/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.EqualityFaultSupport

/-!
# Exact multi-occurrence X ledger for the native cat comparator

The native addressed comparator already supplies the coherent branch
operators and one-location Pauli support. Here we retain the chronology
of arbitrary local X translations: a scratch translation never returns
to the cat word and adds its entire signed shift to the returned tape.
This basis calculation does not identify coherent histories with the
same report or replace the paper's noisy equality and reserve circuit.
-/

namespace FTQCLean.AharonovBenOr.Cat.Equality

variable {I E : Type} (p : ℕ)

abbrev CatCompareState (p : ℕ) (I E : Type) := Candidate I p × Record E p

/-- One oriented SUM location. Its scratch target never controls a cat
gate, independent of the order used to execute these locations. -/
structure CatCompareCell (I E : Type) where
  control : I
  target : E
  subtract : Bool

variable [DecidableEq E]

/-- One elementary control-to-target basis update. -/
def CatCompareCell.apply (c : CatCompareCell I E) (z : CatCompareState p I E) :
    CatCompareState p I E :=
  (z.1, fun e => if e = c.target then
    z.2 e + (if c.subtract then -z.1 c.control else z.1 c.control) else z.2 e)

/-- One physical fault translation after the SUM, on at most the cat
control and the scratch target. Phases are outside this shift ledger. -/
def CatCompareCell.shift (c : CatCompareCell I E) [DecidableEq I]
    (a b : ZMod p) (z : CatCompareState p I E) : CatCompareState p I E :=
  (fun i => z.1 i + if i = c.control then a else 0,
    fun e => z.2 e + if e = c.target then b else 0)

/-- Faulted run retains one pair of shifts per *physical* SUM occurrence,
rather than treating both cat legs of a difference as a single gate. -/
def runCatCompare [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) : CatCompareState p I E :=
  steps.foldl (fun w (c, a, b) => c.shift p a b (c.apply p w)) z

/-- The output cat word depends on the control shifts only. No causal
path brings a scratch X shift back to any cat leg. -/
theorem runCatCompare_fst [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (i : I) :
    (runCatCompare p steps z).1 i =
      z.1 i + (steps.map fun w => if i = w.1.control then w.2.1 else 0).sum := by
  induction steps generalizing z with
  | nil => simp [runCatCompare]
  | cons w tail ih =>
    change (runCatCompare p tail (w.1.shift p w.2.1 w.2.2 (w.1.apply p z))).1 i = _
    rw [ih]
    simp only [CatCompareCell.shift, CatCompareCell.apply, List.map_cons, List.sum_cons,
      add_assoc]

/-- If no occurrence with a nonzero control shift addresses a leg,
that leg is unchanged for the full verification schedule. -/
theorem runCatCompare_fst_of_noControlShift [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (i : I)
    (h : ∀ w ∈ steps, i = w.1.control → w.2.1 = 0) :
    (runCatCompare p steps z).1 i = z.1 i := by
  rw [runCatCompare_fst]
  suffices (steps.map fun w => if i = w.1.control then w.2.1 else 0).sum = 0 by
    rw [this, add_zero]
  induction steps with
  | nil => rfl
  | cons w tail ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]
    by_cases hw : i = w.1.control
    · simp [hw, h w (List.mem_cons_self ..) hw]
    · simp [hw]

/-- Adding an arbitrary scratch-only translation before the run preserves
the final word and adds that same translation to the final tape. -/
theorem runCatCompare_addScratch [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) (δ : E → ZMod p) :
    runCatCompare p steps (z.1, z.2 + δ) =
      let w := runCatCompare p steps z
      (w.1, w.2 + δ) := by
  induction steps generalizing z with
  | nil => rfl
  | cons w tail ih =>
    let step := fun z => w.1.shift p w.2.1 w.2.2 (w.1.apply p z)
    change runCatCompare p tail (step (z.1, z.2 + δ)) =
      ((runCatCompare p tail (step z)).1, (runCatCompare p tail (step z)).2 + δ)
    have h : step (z.1, z.2 + δ) = ((step z).1, (step z).2 + δ) := by
      refine Prod.ext (by rfl) ?_
      funext e
      by_cases he : e = w.1.target <;>
        simp only [step, CatCompareCell.apply, CatCompareCell.shift, Pi.add_apply, he,
          ite_true, ite_false] <;> abel
    rw [h, ih]

/-- Erase scratch translations while keeping every physical location,
order and control translation fixed. -/
def clearCatScratchShifts (steps : List (CatCompareCell I E × (ZMod p × ZMod p))) :
    List (CatCompareCell I E × (ZMod p × ZMod p)) :=
  steps.map fun w => (w.1, w.2.1, 0)

/-- Scratch-only X faults contribute an exact signed sum to the tape,
even with arbitrary other control translations in the same execution. -/
theorem runCatCompare_clearScratchShifts [DecidableEq I]
    (steps : List (CatCompareCell I E × (ZMod p × ZMod p)))
    (z : CatCompareState p I E) :
    runCatCompare p steps z =
      let clean := runCatCompare p (clearCatScratchShifts p steps) z
      (clean.1, clean.2 + fun e =>
        (steps.map fun w => if e = w.1.target then w.2.2 else 0).sum) := by
  induction steps generalizing z with
  | nil =>
    change z = (z.1, z.2 + 0)
    rw [add_zero]
  | cons w tail ih =>
    let actual := w.1.shift p w.2.1 w.2.2 (w.1.apply p z)
    let clean := w.1.shift p w.2.1 0 (w.1.apply p z)
    let δ : E → ZMod p := fun e => if e = w.1.target then w.2.2 else 0
    have h : actual = (clean.1, clean.2 + δ) := by
      refine Prod.ext (by rfl) ?_
      funext e
      simp [actual, clean, δ, CatCompareCell.shift]
    change runCatCompare p tail actual =
      ((runCatCompare p (clearCatScratchShifts p tail) clean).1,
        (runCatCompare p (clearCatScratchShifts p tail) clean).2 +
          fun e => δ e + (tail.map fun v => if e = v.1.target then v.2.2 else 0).sum)
    rw [h, runCatCompare_addScratch, ih]
    refine Prod.ext (by rfl) ?_
    funext e
    simp only [Pi.add_apply]
    abel

section Native

variable [DecidableEq I] [Fact p.Prime]

/-- Recover the control, target and sign from one native occurrence.
False selects the negative SUM on the first address endpoint. -/
def compareCell (edges : Addresses I E) (b : E × Bool) : CatCompareCell I E :=
  ⟨if b.2 then (edges b.1).2 else (edges b.1).1, b.1, !b.2⟩

omit [DecidableEq E] [DecidableEq I] [Fact p.Prime] in
private theorem compareSplit_apply (z : CatCompareState p I E) (i : Site I E) :
    split p z i = pack p z.1 z.2 i := rfl

/-- Under packet packing, one ledger cell is exactly the basis action
of the native positive SUM or its inverse at the same address. -/
theorem pack_compareCell_apply (edges : Addresses I E) (b : E × Bool)
    (z : CatCompareState p I E) :
    split p ((compareCell edges b).apply p z) =
      if b.2 then addEquiv p edges b (split p z)
      else (addEquiv p edges b).symm (split p z) := by
  obtain ⟨k, s⟩ := b
  funext j
  cases s <;> cases j with
  | inl i =>
    simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
      QuditClifford.sumEquiv, target]
  | inr e =>
    by_cases h : e = k
    · subst e
      simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
        QuditClifford.sumEquiv, control, target, sub_eq_add_neg]
    · simp [compareCell, CatCompareCell.apply, compareSplit_apply, pack, addEquiv,
        QuditClifford.sumEquiv, target, h]

/-- Native basis translation supported on the two ends of the specified
physical SUM location. The scratch and control remain disjoint. -/
def shiftPacket (edges : Addresses I E) (b : E × Bool) (a t : ZMod p)
    (z : Packet I E p) : Packet I E p :=
  fun i => z i + (if i = control edges b then a else 0) +
    if i = target b then t else 0

theorem pack_compareCell_shift (edges : Addresses I E) (b : E × Bool)
    (a t : ZMod p) (z : CatCompareState p I E) :
    split p ((compareCell edges b).shift p a t z) =
      shiftPacket p edges b a t (split p z) := by
  funext i
  cases i with
  | inl i =>
    by_cases h : i = (if b.2 then (edges b.1).2 else (edges b.1).1) <;>
      simp [compareSplit_apply, pack, CatCompareCell.shift, shiftPacket, control, target,
        compareCell, h]
  | inr e =>
    by_cases h : e = b.1 <;>
      simp [compareSplit_apply, pack, CatCompareCell.shift, shiftPacket, control, target,
        compareCell, h]

/-- Chronological native basis program with post-gate X shifts.
The address list may repeat tags, but each list occurrence carries its
own fault data; physical aliasing across calls is a separate premise. -/
def runNativeCompareX (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : Packet I E p) :
    Packet I E p :=
  steps.foldl (fun w (b, a, t) =>
    shiftPacket p edges b a t
      (if b.2 then addEquiv p edges b w else (addEquiv p edges b).symm w)) z

/-- Exact agreement with native addressed basis dynamics at every
cut. Keeping the full packet here avoids dropping scratch records. -/
theorem runNativeCompareX_eq (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) :
    runNativeCompareX p edges steps (split p z) =
      split p (runCatCompare p (steps.map fun w => (compareCell edges w.1, w.2)) z) := by
  induction steps generalizing z with
  | nil => rfl
  | cons w tail ih =>
    let c := compareCell edges w.1
    change runNativeCompareX p edges tail
        (shiftPacket p edges w.1 w.2.1 w.2.2
          (if w.1.2 then addEquiv p edges w.1 (split p z)
            else (addEquiv p edges w.1).symm (split p z))) =
      split p (runCatCompare p (tail.map fun v => (compareCell edges v.1, v.2))
        (c.shift p w.2.1 w.2.2 (c.apply p z)))
    rw [← pack_compareCell_apply, ← pack_compareCell_shift, ih]

/-- A scratch fault cannot alter a cat coordinate, even with arbitrary
later control faults. Cat X support is bounded by the controls of the
locations with nonzero cat translation. -/
theorem runNativeCompareX_cat (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) (i : I) :
    runNativeCompareX p edges steps (split p z) (.inl i) =
      z.1 i + (steps.map fun w =>
        if i = (compareCell edges w.1).control then w.2.1 else 0).sum := by
  rw [runNativeCompareX_eq]
  change (runCatCompare p _ z).1 i = _
  rw [runCatCompare_fst, List.map_map]
  rfl

/-- The tape retains the exact scratch shifts; equal cat words are not
a license to identify the resulting full native branch histories. -/
theorem runNativeCompareX_tape (edges : Addresses I E)
    (steps : List ((E × Bool) × (ZMod p × ZMod p))) (z : CatCompareState p I E) (e : E) :
    runNativeCompareX p edges steps (split p z) (.inr e) =
      runNativeCompareX p edges (steps.map fun w => (w.1, w.2.1, 0)) (split p z) (.inr e) +
        (steps.map fun w => if e = w.1.1 then w.2.2 else 0).sum := by
  rw [runNativeCompareX_eq, runNativeCompareX_eq]
  change (runCatCompare p _ z).2 e = (runCatCompare p _ z).2 e + _
  rw [runCatCompare_clearScratchShifts]
  simp only [Pi.add_apply, clearCatScratchShifts, List.map_map]
  rfl

end Native

end FTQCLean.AharonovBenOr.Cat.Equality
