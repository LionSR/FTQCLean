import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorSplitX
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckHistory

/-!
# Addressed comparator cuts on one shared cat wire

The local gate map is lifted to a common cat register and separately
addressed scratch cells. The edge and copy indices are not physical fault
identifiers. The present basis map neither expands phase faults nor
bounds errors in the subsequent AND and routing operations.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies
namespace Addressed

open SplitX

variable {I : Type} [DecidableEq I]

structure Slot (I : Type) where
  copy : I
  edge : Nat
  cut : Nat
  packet : Wires

def getWires (s : History.State I) (j : I) (e : Nat) : Wires :=
  ⟨s.cat e, s.cat (e + 1), s.tape (j, e)⟩

def putWires (s : History.State I) (j : I) (e : Nat) (w : Wires) : History.State I :=
  ⟨fun i => if i = e then w.left else if i = e + 1 then w.right else s.cat i,
   fun a => if a = (j, e) then w.tape else s.tape a⟩

def step (s : History.State I) (a : Slot I) : History.State I :=
  putWires s a.copy a.edge (gateCut (getWires s a.copy a.edge) a.packet a.cut)

def run (s : History.State I) (xs : List (Slot I)) : History.State I :=
  xs.foldl step s

theorem getWires_putWires (s : History.State I) (j : I) (e : Nat) (w : Wires) :
    getWires (putWires s j e w) j e = w := by
  cases w
  simp [getWires, putWires]

theorem getWires_step (s : History.State I) (a : Slot I) :
    getWires (step s a) a.copy a.edge = gateCut (getWires s a.copy a.edge) a.packet a.cut :=
  getWires_putWires _ _ _ _

theorem step_tape_outside (s : History.State I) (a : Slot I) (key : I × Nat)
    (h : key ≠ (a.copy, a.edge)) : (step s a).tape key = s.tape key := by
  simp [step, putWires, h]

theorem step_cat_outside (s : History.State I) (a : Slot I) (i : Nat)
    (hl : i ≠ a.edge) (hr : i ≠ a.edge + 1) : (step s a).cat i = s.cat i := by
  simp [step, putWires, hl, hr]

/-- At every other copy of the same edge the scratch is untouched, but
there is only one pair of cat wires. Their corruption does not get
confined to the scratch selected by the faulty comparator. -/
theorem step_other_copy (s : History.State I) (a : Slot I) (j : I) (h : j ≠ a.copy) :
    getWires (step s a) j a.edge =
      { gateCut (getWires s a.copy a.edge) a.packet a.cut with tape := s.tape (j, a.edge) } := by
  simp [step, putWires, getWires, h]

theorem gateCut_zero (w : Wires) (k : Nat) :
    gateCut w ⟨false, false, false⟩ k = compare w := by
  have ht (x : Wires) : translate x ⟨false, false, false⟩ = x := by
    cases x with
    | mk l r t => cases l <;> cases r <;> cases t <;> rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gateCut_early, ht]
  · by_cases hm : k ≤ 3
    · rw [gateCut_middle _ _ _ ⟨hk, hm⟩]
      simp only [compareSplit, ht, SplitX.compare]
    · rw [gateCut_late _ _ _ (by omega), ht]

def cleanSlot (k : Nat) (p : I × Nat) : Slot I :=
  ⟨p.1, p.2, k, ⟨false, false, false⟩⟩

theorem step_cleanSlot (s : History.State I) (k : Nat) (p : I × Nat) :
    step s (cleanSlot k p) = History.step s (.sample p.1 p.2) := by
  simp only [step, cleanSlot, gateCut_zero, History.step, SplitX.compare, positive, negative,
    getWires, putWires, compareTarget]
  congr 1
  funext i
  split
  · rename_i h
    rw [h]
  · split
    · rename_i h
      rw [h]
    · rfl
  · funext key
    split
    · rename_i h
      rw [h]
    · rfl

theorem run_cleanSlots (s : History.State I) (k : Nat) (ps : List (I × Nat)) :
    run s (ps.map (cleanSlot k)) =
      History.run s (ps.map fun p => .sample p.1 p.2) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.map_cons, run, History.run, List.foldl_cons]
    rw [step_cleanSlot]
    exact ih _

/-- An isolated addressed record survives every other comparator slot,
even if those slots touch its cat controls. -/
theorem run_tape_outside (s : History.State I) (xs : List (Slot I)) (key : I × Nat)
    (h : ∀ a ∈ xs, key ≠ (a.copy, a.edge)) : (run s xs).tape key = s.tape key := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).tape key = _
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact step_tape_outside s a key (h a (List.mem_cons_self ..))

/-- The selected tape uses the actual cat word at its own native cut.
Other comparators can alter this word but do not write the selected tape. -/
theorem run_selected (s : History.State I) (pre post : List (Slot I)) (a : Slot I)
    (hp : ∀ b ∈ pre, (a.copy, a.edge) ≠ (b.copy, b.edge))
    (hq : ∀ b ∈ post, (a.copy, a.edge) ≠ (b.copy, b.edge)) :
    (run s (pre ++ a :: post)).tape (a.copy, a.edge) =
      (gateCut ⟨(run s pre).cat a.edge, (run s pre).cat (a.edge + 1),
          s.tape (a.copy, a.edge)⟩ a.packet a.cut).tape := by
  have hr : run s (pre ++ a :: post) = run (step (run s pre) a) post := by
    simp [run, List.foldl_append]
  rw [hr, run_tape_outside _ _ _ hq]
  have hw := congrArg Wires.tape (getWires_step (run s pre) a)
  change (step (run s pre) a).tape (a.copy, a.edge) = _ at hw
  rw [hw]
  simp only [getWires, run_tape_outside _ _ _ hp]

end Addressed
end FTQCLean.AharonovBenOr.CatLocalCheckCopies
