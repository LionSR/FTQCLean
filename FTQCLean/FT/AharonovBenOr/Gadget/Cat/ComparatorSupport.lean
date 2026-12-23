import FTQCLean.FT.AharonovBenOr.Gadget.Cat.ComparatorAddressed

/-!
# Surviving cat-control support of addressed comparator histories

The tape may report stale parity. In contrast, the cat-control output of
each native comparator cut is exactly a translation. We track the
surviving site flips and separate them from scratch corruption. The
budget counts nonzero control packets, not faults in the whole factory.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies
namespace Addressed

open SplitX

variable {I : Type} [DecidableEq I]

theorem gateCut_controls (w p : Wires) (k : Nat) :
    (gateCut w p k).left = (w.left ^^ p.left) ∧
      (gateCut w p k).right = (w.right ^^ p.right) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gateCut_early]
    exact ⟨rfl, rfl⟩
  · by_cases hm : k ≤ 3
    · rw [gateCut_middle _ _ _ ⟨hk, hm⟩]
      exact compareSplit_control _ _
    · rw [gateCut_late _ _ _ (by omega)]
      exact ⟨rfl, rfl⟩

/-- Entries repeat across slots; repetitions cancel in the word but still
count toward the support bound. Tape-only packets contribute no entry. -/
def flipSites (a : Slot I) : List Nat :=
  (if a.packet.left then [a.edge] else []) ++
    (if a.packet.right then [a.edge + 1] else [])

def flipLedger (xs : List (Slot I)) : List Nat :=
  xs.flatMap flipSites

omit [DecidableEq I] in
theorem mem_flipSites (a : Slot I) (i : Nat) :
    i ∈ flipSites a ↔ (i = a.edge ∧ a.packet.left = true) ∨
      (i = a.edge + 1 ∧ a.packet.right = true) := by
  cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
    simp [flipSites, h₁, h₂]

theorem step_cat_eq_xor (s : History.State I) (a : Slot I) (i : Nat) :
    (step s a).cat i = (s.cat i ^^ decide (i ∈ flipSites a)) := by
  have hc := gateCut_controls (getWires s a.copy a.edge) a.packet a.cut
  by_cases hl : i = a.edge
  · subst i
    simpa [step, putWires, mem_flipSites, getWires] using hc.1
  · by_cases hr : i = a.edge + 1
    · subst i
      simpa [step, putWires, mem_flipSites, getWires] using hc.2
    · simp [step_cat_outside s a i hl hr, mem_flipSites, hl, hr]

/-- Every surviving flip is the parity of its ledger occurrences. -/
def flipParity (i : Nat) (ys : List Nat) : Bool :=
  ys.foldr (fun j b => decide (i = j) ^^ b) false

theorem flipParity_append (i : Nat) (ys zs : List Nat) :
    flipParity i (ys ++ zs) = (flipParity i ys ^^ flipParity i zs) := by
  induction ys with
  | nil => simp [flipParity]
  | cons j ys ih =>
    change (decide (i = j) ^^ flipParity i (ys ++ zs)) = _
    rw [ih]
    simp only [flipParity, List.foldr_cons, Bool.xor_assoc]

omit [DecidableEq I] in
theorem flipParity_slot (i : Nat) (a : Slot I) :
    flipParity i (flipSites a) = decide (i ∈ flipSites a) := by
  by_cases hl : i = a.edge
  · subst i
    cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
      simp [flipParity, flipSites, h₁, h₂]
  · by_cases hr : i = a.edge + 1
    · subst i
      cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
        simp [flipParity, flipSites, h₁, h₂]
    · cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
        simp [flipParity, flipSites, h₁, h₂, hl, hr]

theorem run_cat_eq_xor (s : History.State I) (xs : List (Slot I)) (i : Nat) :
    (run s xs).cat i = (s.cat i ^^ flipParity i (flipLedger xs)) := by
  induction xs generalizing s with
  | nil => simp [run, flipLedger, flipParity]
  | cons a xs ih =>
    change (run (step s a) xs).cat i = (s.cat i ^^ flipParity i
      (flipSites a ++ flipLedger xs))
    rw [ih, step_cat_eq_xor, flipParity_append, flipParity_slot, Bool.xor_assoc]

theorem flipParity_eq_false_of_not_mem (i : Nat) (ys : List Nat) (h : i ∉ ys) :
    flipParity i ys = false := by
  induction ys with
  | nil => rfl
  | cons j ys ih =>
    have hj : i ≠ j := fun e => h (e ▸ List.mem_cons_self ..)
    have hy : i ∉ ys := fun hi => h (List.mem_cons_of_mem _ hi)
    change (decide (i = j) ^^ flipParity i ys) = false
    simp [hj, ih hy]

theorem run_cat_of_not_mem (s : History.State I) (xs : List (Slot I)) (i : Nat)
    (h : i ∉ flipLedger xs) : (run s xs).cat i = s.cat i := by
  rw [run_cat_eq_xor, flipParity_eq_false_of_not_mem _ _ h, Bool.xor_false]

def controlPacketCount (xs : List (Slot I)) : Nat :=
  (xs.filter fun a => a.packet.left || a.packet.right).length

omit [DecidableEq I] in
theorem flipLedger_length_le (xs : List (Slot I)) :
    (flipLedger xs).length ≤ 2 * controlPacketCount xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
      simp [flipLedger, flipSites, controlPacketCount, h₁, h₂] at ih ⊢ <;> omega

/-- The mask reports actual surviving changes, not all exposures. It can
be empty even if multiple comparators had nonzero control packets. -/
def survivingSites (xs : List (Slot I)) : List Nat :=
  (flipLedger xs).filter fun i => flipParity i (flipLedger xs)

omit [DecidableEq I] in
theorem survivingSites_length_le (xs : List (Slot I)) :
    (survivingSites xs).length ≤ 2 * controlPacketCount xs :=
  Nat.le_trans (List.length_filter_le _ _) (flipLedger_length_le xs)

theorem mem_survivingSites_iff (s : History.State I) (xs : List (Slot I)) (i : Nat) :
    i ∈ survivingSites xs ↔ (run s xs).cat i ≠ s.cat i := by
  rw [run_cat_eq_xor]
  simp only [survivingSites, List.mem_filter]
  by_cases hm : i ∈ flipLedger xs
  · rw [and_iff_right hm]
    cases s.cat i <;> cases flipParity i (flipLedger xs) <;> decide
  · rw [flipParity_eq_false_of_not_mem _ _ hm]
    simp

/-- A clean, uniquely written sample on two untouched controls reads the
final parity, even though no common fault-free copy was assumed. -/
theorem run_clean_sample_final (s : History.State I) (pre post : List (Slot I))
    (j : I) (e k : Nat)
    (hp : ∀ a ∈ pre, (j, e) ≠ (a.copy, a.edge))
    (hq : ∀ a ∈ post, (j, e) ≠ (a.copy, a.edge))
    (hl : e ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post))
    (hr : e + 1 ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
    let out := run s (pre ++ cleanSlot k (j, e) :: post)
    out.tape (j, e) = compareTarget (out.cat e) (out.cat (e + 1)) (s.tape (j, e)) := by
  dsimp only
  have hs := run_selected s pre post (cleanSlot k (j, e)) hp hq
  simp only [cleanSlot, gateCut_zero, compare_tape] at hs
  have hs' : (run s (pre ++ cleanSlot k (j, e) :: post)).tape (j, e) =
      compareTarget ((run s pre).cat e) ((run s pre).cat (e + 1)) (s.tape (j, e)) := hs
  rw [hs']
  rw [run_cat_of_not_mem _ _ _ hl, run_cat_of_not_mem _ _ _ hr]
  have liftNotMem (i : Nat) (h : i ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
      i ∉ flipLedger pre := by
    intro hi
    apply h
    simp only [flipLedger, List.flatMap_append, List.mem_append]
    exact Or.inl hi
  rw [run_cat_of_not_mem _ _ _ (liftNotMem _ hl), run_cat_of_not_mem _ _ _ (liftNotMem _ hr)]

theorem run_clean_sample_pass_iff (s : History.State I) (pre post : List (Slot I))
    (j : I) (e k : Nat) (hf : s.tape (j, e) = false)
    (hp : ∀ a ∈ pre, (j, e) ≠ (a.copy, a.edge))
    (hq : ∀ a ∈ post, (j, e) ≠ (a.copy, a.edge))
    (hl : e ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post))
    (hr : e + 1 ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
    let out := run s (pre ++ cleanSlot k (j, e) :: post)
    out.tape (j, e) = true ↔ out.cat e = out.cat (e + 1) := by
  dsimp only
  rw [run_clean_sample_final s pre post j e k hp hq hl hr, hf]
  cases (run s (pre ++ cleanSlot k (j, e) :: post)).cat e <;>
    cases (run s (pre ++ cleanSlot k (j, e) :: post)).cat (e + 1) <;> decide

end Addressed
end FTQCLean.AharonovBenOr.CatLocalCheckCopies
