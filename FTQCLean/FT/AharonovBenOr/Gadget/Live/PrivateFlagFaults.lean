/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateRejectionFlags

/-!
# Copy faults before a private rejection decision

Copying a raw source may carry a dit error into many resident words, but
only at one word coordinate. A threshold-one test on every private word
therefore still accepts a clean input. Copying the result of one shared
predicate has a different failure mode.
-/

open FTQCLean.AharonovBenOr.FeedbackGate
open FTQCLean.AharonovBenOr.RepeatedExtraction

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

variable {I : Type} [Fintype I] [DecidableEq I] (p : ℕ) [Fact p.Prime]

/-- The live source and blank resident copy words. -/
def blankCopies (w : Word I p) : Basis I I p := wordBasis.symm (w, 0)

/-- The actual private words after one copy gate has simultaneous
after-location source and target dit shifts. -/
def faultCopies (before after : List (I × I)) (j i : I) (a b : ZMod p) (w : Word I p) :
    Raw I p :=
  fun k s =>
    schedulePerm (shiftAtCut (before ++ [(j, i)]) after j i a b) (blankCopies p w) (some k, s)

omit [Fintype I] in
/-- One fault can change many words, with the same affected coordinate
in all of them. The suffix order determines each actual shift. -/
theorem faultCopies_eq (before after : List (I × I)) (j i : I) (a b : ZMod p) (w : Word I p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) (k : I) :
    faultCopies p before after j i a b w k =
      w + Pi.single i (reportShift after j i a b k) := by
  funext s
  have h := shiftAtCut_raw (before ++ [(j, i)]) after j i a b
    (by simpa only [List.append_assoc, List.singleton_append] using hn)
    (by simpa only [List.append_assoc, List.singleton_append] using ha)
    (blankCopies p w) k s
  simpa only [faultCopies, blankCopies, wordBasis, Equiv.coe_fn_symm_mk,
    Pi.zero_apply, zero_add, Pi.add_apply] using h

/-- With an input in the tested code and one dit-shift fault at the physical
broadcast location, every private predicate still writes the accept flag.
The clean workspace assumption belongs to the later predicate circuits. -/
theorem copy_fault_accepts (C : Set (Word I p)) (w : Word I p) (hw : w ∈ C)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) :
    flags p (fun k => schedulePerm (laneSchedule p C)
      (cleanLane p (faultCopies p before after j i a b w k))) = 0 := by
  funext k
  change (schedulePerm (laneSchedule p C)
    (cleanLane p (faultCopies p before after j i a b w k))) (flagSite p) = 0
  rw [lane_ideal, finishedLane_flag, faultCopies_eq p before after j i a b w hn ha]
  apply reject_of_near p C _ w hw
  have h := ClassicalCode.hammingDist_le_card_of_forall_notMem (S := ({i} : Finset I))
    (x := w) (y := w + Pi.single i (reportShift after j i a b k)) (by
      intro s hs
      simp [Pi.single_eq_of_ne (by simpa using hs : s ≠ i)])
  simpa only [Finset.card_singleton] using h

/-- At the published preliminary check, a fault-free data-to-probe SUM
adds the third and fourth block words. Whenever both words are in C₂,
one subsequent broadcast fault still leaves every private flag at zero. -/
theorem polynomial_copy_fault_accepts (α : I → ZMod p) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (u v : Word I p) (hu : u ∈ zeroLabelCode α hα d) (hv : v ∈ zeroLabelCode α hα d)
    (before after : List (I × I)) (j i : I) (a b : ZMod p)
    (hn : (before ++ (j, i) :: after).Nodup)
    (ha : ∀ z, z ∈ before ++ (j, i) :: after) :
    let C : Set (Word I p) := zeroLabelCode α hα d
    flags p (fun k => schedulePerm (laneSchedule p C)
      (cleanLane p (faultCopies p before after j i a b (u + v) k))) = 0 :=
  copy_fault_accepts p _ _ (Submodule.add_mem _ hu hv) before after j i a b hn ha

/-- A hypothetical shared predicate output, then one fault on the
shared output dit before broadcasting it to the intended controls. -/
noncomputable def sharedFlagCopies (I : Type) [Fintype I] [DecidableEq I] (b e : ZMod p) :
    Word I p :=
  let order := (Finset.univ : Finset (I × Unit)).toList
  let input : Basis Unit I p := wordBasis.symm ((fun _ => b), 0)
  fun j => schedulePerm
    ((.shift (none, ()) e : FeedbackGate (RepeatedExtraction.Site Unit I) p) ::
      extractionSchedule order) input (some j, ())

/-- The outcome of the shared fault is copied to every final flag.
In particular a single shift by `-1` turns a joint rejection into an
all-lane acceptance. -/
theorem sharedFlagCopies_eq (b e : ZMod p) :
    sharedFlagCopies p I b e = fun _ => b + e := by
  funext j
  let order := (Finset.univ : Finset (I × Unit)).toList
  let input : Basis Unit I p := wordBasis.symm ((fun _ => b), 0)
  change schedulePerm ((.shift (none, ()) e : FeedbackGate (RepeatedExtraction.Site Unit I) p) ::
     extractionSchedule order) input (some j, ()) = b + e
  rw [schedulePerm_cons, extraction_raw, List.count_eq_one_of_mem (Finset.nodup_toList _) (by
    simp), Nat.cast_one, one_mul]
  simp [perm_apply, target, offset, input, wordBasis]

end FTQCLean.AharonovBenOr.PrivateRejectionFlags
