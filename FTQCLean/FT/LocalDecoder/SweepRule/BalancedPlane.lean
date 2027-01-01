/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Model
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Errors in one plane under the sweep rule

If all errors are on the faces of one plane of the periodic cubic lattice, the sweep rule keeps them
in this plane. There it is a monotone cellular automaton in two dimensions: if the three neighbours
behind a face, as seen in the sweep direction, agree, the face takes their value (`step`).

* `sweep_plane`: the reduction to the plane.
* `Oct`: the boundary of an octagon, displaced by `d` and `d'`.
* `Covers.step`: **no direction shrinks the octagon, it only displaces its corners**: one round
  moves the diagonal sides by `inc` and `inc'`, and opposite directions undo each other.
-/

namespace SweepRule.Balanced

variable {L : ℕ}

/-- The faces of a plane. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- The errors `X` on the faces orthogonal to the direction `2` at the height `0`. -/
def plane (X : Site L → F2) (c : Cell L) : F2 :=
  if c.2 = 2 ∧ c.1 2 = 0 then X (c.1 0, c.1 1) else 0

/-- The next site behind `a` for the direction `b`. -/
def back (b : Bool) (a : ZMod L) : ZMod L := if b then a - 1 else a + 1

/-- **One round of the rule in the plane.** -/
def step (ω : Fin 3 → Bool) (X : Site L → F2) (f : Site L) : F2 :=
  if X (back (ω 0) f.1, f.2) = X (back (ω 0) f.1, back (ω 1) f.2) ∧
      X (f.1, back (ω 1) f.2) = X (back (ω 0) f.1, back (ω 1) f.2) then
    X (back (ω 0) f.1, back (ω 1) f.2) else X f

theorem syndrome_plane (X : Site L → F2) (v : Vertex L) :
    syndrome (plane X) (v, 0) = (if v 2 = 0 then X (v 0, v 1) + X (v 0, v 1 - 1) else 0) ∧
    syndrome (plane X) (v, 1) = (if v 2 = 0 then X (v 0, v 1) + X (v 0 - 1, v 1) else 0) ∧
    syndrome (plane X) (v, 2) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> by_cases h : v 2 = 0 <;> simp [syndrome, plane, e, h]

/-- The marked edges at the first corner of the face `(v, 2)` of the plane. -/
theorem syndrome_owner (ω : Fin 3 → Bool) (X : Site L → F2) {v : Vertex L} (h : v 2 = 0) :
    syndrome (plane X) (fwd ω (owner ω (v, 2)) 0) = X (v 0, v 1) + X (v 0, back (ω 1) (v 1)) ∧
    syndrome (plane X) (fwd ω (owner ω (v, 2)) 1) = X (v 0, v 1) + X (back (ω 0) (v 0), v 1) ∧
    syndrome (plane X) (bwd ω (owner ω (v, 2)) 0) =
      X (back (ω 0) (v 0), v 1) + X (back (ω 0) (v 0), back (ω 1) (v 1)) ∧
    syndrome (plane X) (bwd ω (owner ω (v, 2)) 1) =
      X (v 0, back (ω 1) (v 1)) + X (back (ω 0) (v 0), back (ω 1) (v 1)) := by
  have h1 : ∀ v, syndrome (plane X) (v, 1) = _ := fun v => (syndrome_plane X v).2.1
  have h0 : ∀ v, syndrome (plane X) (v, 0) = _ := fun v => (syndrome_plane X v).1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases h0' : ω 0 <;> cases h1' : ω 1 <;>
    simp [fwd, bwd, owner, h1, h0, h0', h1', e, h, back, add_comm]

theorem f2_rule : ∀ a b c d : F2, (a + d) + (b + c) + ((a + b) + (d + c)) = 0 ∧
    (a + if b + c = 0 ∧ d + c = 0 ∧ a + d = 1 ∧ a + b = 1 then 1 else 0) =
      if b = c ∧ d = c then c else a := by decide

/-- Every vertex sees an even number of marked edges. -/
theorem parity_plane (ω : Fin 3 → Bool) (X : Site L → F2) (w : Vertex L) :
    ∑ i, (syndrome (plane X) (fwd ω w i) + syndrome (plane X) (bwd ω w i)) = 0 := by
  have h2 : ∀ v, syndrome (plane X) (v, 2) = 0 := fun v => (syndrome_plane X v).2.2
  by_cases h : w 2 = 0
  · obtain ⟨v, hv, rfl⟩ : ∃ v : Vertex L, v 2 = 0 ∧ owner ω (v, 2) = w :=
      ⟨w - ((if ω 0 then 0 else e 0) + if ω 1 then 0 else e 1),
        by cases ω 0 <;> cases ω 1 <;> simp [e, h],
        by simp [owner, add_assoc]⟩
    obtain ⟨a, b, c, d⟩ := syndrome_owner ω X hv
    rw [Fin.sum_univ_three, a, b, c, d]
    simp only [fwd, bwd, h2, add_zero]
    exact (f2_rule _ _ _ _).1
  · have h1 := fun v => (syndrome_plane X v).2.1
    have h0 := fun v => (syndrome_plane X v).1
    rw [Fin.sum_univ_three]
    cases h0' : ω 0 <;> cases h1' : ω 1 <;> simp [fwd, bwd, h2, h1, h0, h0', h1', e, h]

/-- **The rule keeps errors in a plane in this plane**, and acts there as `step`. -/
theorem sweep_plane {ω : Fin 3 → Bool} {φ : (Cell L → F2) → Vertex L → Fin 3 → F2}
    (hφ : IsSweep ω φ) (X : Site L → F2) :
    (fun c => plane X c + φ (syndrome (plane X)) (owner ω c) c.2) = plane (step ω X) := by
  have h2 : ∀ v, syndrome (plane X) (v, 2) = 0 := fun v => (syndrome_plane X v).2.2
  funext ⟨v, k⟩
  rw [hφ _ _ (parity_plane ω X _)]
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · simp [plane, fwd, h2]
  · simp [plane, fwd, h2]
  · by_cases h : v 2 = 0
    · obtain ⟨a, b, c, d⟩ := syndrome_owner ω X h
      have hall : (∀ i, syndrome (plane X) (bwd ω (owner ω (v, 2)) i) = 0) ↔
          syndrome (plane X) (bwd ω (owner ω (v, 2)) 0) = 0 ∧
            syndrome (plane X) (bwd ω (owner ω (v, 2)) 1) = 0 := by
        simp [Fin.forall_fin_succ, bwd, h2]
      have h2' : syndrome (plane X) (fwd ω (owner ω (v, 2)) 2) = 0 := h2 _
      simp only [hall, h2', show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
        a, b, c, d, true_and, and_assoc, plane, h, step, and_self, ite_true]
      exact (f2_rule _ _ _ _).2
    · have h1 := fun v => (syndrome_plane X v).2.1
      cases h0' : ω 0 <;> cases h1' : ω 1 <;>
        simp [plane, fwd, owner, h2, h1, h0', h1', e, h]

/-! ### The octagon -/

/-- The displacement of the first pair of diagonal sides in one round. -/
def inc (ω : Fin 3 → Bool) : ℤ :=
  if ω 0 = true ∧ ω 1 = true then 1 else if ω 0 = false ∧ ω 1 = false then -1 else 0

/-- The displacement of the second pair of diagonal sides in one round. -/
def inc' (ω : Fin 3 → Bool) : ℤ :=
  if ω 0 = true ∧ ω 1 = false then 1 else if ω 0 = false ∧ ω 1 = true then -1 else 0

/-- The boundary of an octagon: a square with side `4 m + 2` without its corners, and of it only the
faces at the sides. The diagonal sides are displaced by `d` and `d'`; they are two faces thick. -/
def Oct (m d d' x y : ℤ) : Prop :=
  (0 ≤ x ∧ x ≤ 4 * m + 1 ∧ 0 ≤ y ∧ y ≤ 4 * m + 1) ∧ (m + d ≤ x + y ∧ x + y ≤ 7 * m + 2 + d) ∧
    (d' - 3 * m - 1 ≤ x - y ∧ x - y ≤ 3 * m + 1 + d') ∧
      (x = 0 ∨ x = 4 * m + 1 ∨ y = 0 ∨ y = 4 * m + 1 ∨ x + y ≤ m + d + 1 ∨ 7 * m + 1 + d ≤ x + y ∨
        x - y ≤ d' - 3 * m ∨ 3 * m + d' ≤ x - y)

/-- All faces of the octagon at the place `u` have an error. -/
def Covers (X : Site L → F2) (u : Site L) (m d d' : ℤ) : Prop :=
  ∀ x y : ℤ, Oct m d d' x y → X (u.1 + (x : ZMod L), u.2 + (y : ZMod L)) = 1

/-- The integer version of `back`. -/
def backZ (b : Bool) (x : ℤ) : ℤ := if b then x - 1 else x + 1

theorem back_add (b : Bool) (a : ZMod L) (x : ℤ) :
    back b (a + (x : ZMod L)) = a + ((backZ b x : ℤ) : ZMod L) := by
  cases b <;> simp [back, backZ, add_sub_assoc, add_assoc]

/-- A face of the displaced octagon was in the old one together with one of the three faces behind
it, or all these three faces were in the old one. -/
theorem oct_back {m d d' x y : ℤ} {ω : Fin 3 → Bool} (hd : |d| ≤ m) (hd' : |d'| ≤ m)
    (h1 : |d + inc ω| ≤ m) (h1' : |d' + inc' ω| ≤ m) (h : Oct m (d + inc ω) (d' + inc' ω) x y) :
    (Oct m d d' (backZ (ω 0) x) y ∧ Oct m d d' (backZ (ω 0) x) (backZ (ω 1) y) ∧
      Oct m d d' x (backZ (ω 1) y)) ∨
    Oct m d d' x y ∧ (Oct m d d' (backZ (ω 0) x) y ∨ Oct m d d' (backZ (ω 0) x) (backZ (ω 1) y) ∨
      Oct m d d' x (backZ (ω 1) y)) := by
  rw [abs_le] at *
  unfold Oct at *
  cases h0 : ω 0 <;> cases h2 : ω 1 <;>
    simp only [inc, inc', backZ, h0, h2, and_true, and_false, and_self, reduceCtorEq,
      ite_true, ite_false] at * <;> omega

/-- **One round displaces the corners of an octagon of errors.** -/
theorem Covers.step {X : Site L → F2} {u : Site L} {m d d' : ℤ} {ω : Fin 3 → Bool}
    (hX : Covers X u m d d') (hd : |d| ≤ m) (hd' : |d'| ≤ m)
    (h1 : |d + inc ω| ≤ m) (h1' : |d' + inc' ω| ≤ m) :
    Covers (step ω X) u m (d + inc ω) (d' + inc' ω) := by
  intro x y h
  simp only [Balanced.step, back_add]
  rcases oct_back hd hd' h1 h1' h with ⟨a, b, c⟩ | ⟨a, b⟩
  · rw [hX _ _ a, hX _ _ b, hX _ _ c]
    simp
  · rw [hX _ _ a]
    rcases b with b | b | b <;> rw [hX _ _ b] <;> split_ifs with h
    · exact h.1.symm
    · rfl
    · rfl
    · rfl
    · exact h.2.symm
    · rfl

end SweepRule.Balanced
