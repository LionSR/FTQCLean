/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Select
import Mathlib.Data.List.Basic

/-!
# Recursive majority over an arbitrary readout alphabet

The physical fault mask remains Boolean, independently of the alphabet
of measured symbols. The decoder takes an explicit finite alphabet
enumeration and can be evaluated; it needs no witness for the support.
-/

namespace FTQCLean.AharonovBenOr

variable {α : Type} [DecidableEq α]

/-- At every leaf record a physical symbol, rather than a Boolean fault
flag. A depth-`r` block has the same branching structure as `Labels`. -/
def Word (α : Type) (m : Nat) : Nat → Type
  | 0 => α
  | r + 1 => Fin m → Word α m r

namespace Word

/-- The fault-free repetition word with symbol `a`. -/
def repetition {m : Nat} (a : α) : (r : Nat) → Word α m r
  | 0 => a
  | r + 1 => fun _ => repetition a r

/-- A Boolean mask displaying exactly the positions that differ. -/
def differs {m : Nat} : {r : Nat} → Word α m r → Word α m r → Labels m r
  | 0, x, y => decide ((show α from x) ≠ (show α from y))
  | _r + 1, x, y => fun i => differs (x i) (y i)

/-- Score of a symbol in a finite row of candidate child outputs. -/
def score {m : Nat} (f : Fin m → α) (a : α) : Nat :=
  tally (fun j => decide (f j = a))

theorem score_add_le {m : Nat} (f : Fin m → α) {a b : α} (hab : a ≠ b) :
    score f a + score f b ≤ m := by
  have hc : score f b ≤ tally (fun j => !decide (f j = a)) := by
    apply tally_mono
    intro j h
    have hb : f j = b := of_decide_eq_true h
    simp [hb, Ne.symm hab]
  have hsum := tally_complement (fun j => decide (f j = a))
  unfold score at *
  omega

/-- Pick any strict majority, falling back only when none is found.
The order of the enumeration has no effect whenever a strict majority
exists, even if the enumeration has repeated entries. -/
def majorityRow {m : Nat} (alphabet : List α) (fallback : α) (f : Fin m → α) : α :=
  (alphabet.find? (fun a => decide (m < 2 * score f a))).getD fallback

theorem majorityRow_eq {m : Nat} {alphabet : List α} {fallback a : α}
    {f : Fin m → α} (ha : a ∈ alphabet) (hmaj : m < 2 * score f a) :
    majorityRow alphabet fallback f = a := by
  unfold majorityRow
  cases h : alphabet.find? (fun b => decide (m < 2 * score f b)) with
  | none =>
      have hn := List.find?_eq_none.mp h a ha
      simp [hmaj] at hn
  | some b =>
      have hb : m < 2 * score f b :=
        of_decide_eq_true (List.find?_some (p := fun c => decide (m < 2 * score f c)) h)
      have he : b = a := by
        by_contra hba
        have hc := score_add_le f hba
        omega
      exact he

/-- Decode an entire word by bottom-up strict majority. -/
def majority {m : Nat} (alphabet : List α) (fallback : α) :
    {r : Nat} → Word α m r → α
  | 0, x => x
  | _r + 1, x => majorityRow alphabet fallback (fun j => majority alphabet fallback (x j))

/-- If the disagreement with a repetition is sparse, recursive
majority recovers the logical symbol. No symbol-specific noise model
is imposed. -/
theorem majority_of_sparse {m k r : Nat} (alphabet : List α)
    (fallback : α) {a : α} (ha : a ∈ alphabet) (hradius : 2 * k < m)
    {x : Word α m r} (h : Labels.Sparse k (differs x (repetition a r))) :
    majority alphabet fallback x = a := by
  induction r with
  | zero =>
      have h' : decide ((show α from x) ≠ a) = false := h
      simpa [majority] using h'
  | succ r ih =>
      let bad : Fin m → Bool := fun i =>
        Labels.bad k (differs (x i) (repetition a r))
      let decoded : Fin m → α := fun i => majority alphabet fallback (x i)
      have hc : tally bad ≤ k := (Labels.sparse_succ _).mp h
      have hh : tally (fun i => !decide (decoded i = a)) ≤ tally bad := by
        apply tally_mono
        intro i hi
        cases hh : bad i
        · have hi' := ih hh
          have : decoded i = a := hi'
          simp [this] at hi
        · rfl
      have hsum := tally_complement (fun i => decide (decoded i = a))
      have hmaj : m < 2 * score decoded a := by
        unfold score
        omega
      exact majorityRow_eq ha hmaj

/-- Erase the masked sites using an arbitrary fixed filler. Equality of
the result is independent of the filler. -/
def retain {m : Nat} (filler : α) : {r : Nat} → Labels m r → Word α m r → Word α m r
  | 0, erase, x => if (show Bool from erase) then filler else x
  | _r + 1, erase, x => fun i => retain filler (erase i) (x i)

/-- Equality of retained data is precisely containment of disagreement
in the discarded set. -/
theorem retain_eq_iff {m r : Nat} (filler : α) (mask : Labels m r) (x y : Word α m r) :
    retain filler mask x = retain filler mask y ↔ Labels.Contained (differs x y) mask := by
  induction r with
  | zero =>
      change α at x y
      change Bool at mask
      cases mask
      · change x = y ↔ (decide (x ≠ y) = true → (false : Bool) = true)
        by_cases he : x = y <;> simp [he]
      · change filler = filler ↔ (decide (x ≠ y) = true → (true : Bool) = true)
        simp
  | succ r ih =>
      change (fun i => retain filler (mask i) (x i)) =
          (fun i => retain filler (mask i) (y i)) ↔
        ∀ i, Labels.Contained (differs (x i) (y i)) (mask i)
      constructor
      · intro h i
        exact (ih (mask i) (x i) (y i)).mp (congrFun h i)
      · intro h
        funext i
        exact (ih (mask i) (x i) (y i)).mpr (h i)

omit [DecidableEq α] in
theorem retain_idem {m r : Nat} (filler : α) (mask : Labels m r) (x : Word α m r) :
    retain filler mask (retain filler mask x) = retain filler mask x := by
  induction r with
  | zero =>
      change Bool at mask
      cases mask <;> rfl
  | succ r ih =>
      funext i
      exact ih (mask i) (x i)

theorem majority_of_retained_eq {m r k : Nat} (alphabet : List α)
    (fallback filler : α) {a : α} (ha : a ∈ alphabet) (hradius : 2 * k < m)
    {mask : Labels m r} {x : Word α m r} (hm : Labels.Sparse k mask)
    (hview : retain filler mask x = retain filler mask (repetition a r)) :
    majority alphabet fallback x = a := by
  apply majority_of_sparse alphabet fallback ha hradius
  have hh := (retain_eq_iff filler mask x _).mp hview
  unfold Labels.Sparse at hm ⊢
  cases h : Labels.bad k (differs x (repetition a r))
  · rfl
  · have h' := hh.bad_mono h
    rw [hm] at h'
    contradiction

end Word
end FTQCLean.AharonovBenOr
