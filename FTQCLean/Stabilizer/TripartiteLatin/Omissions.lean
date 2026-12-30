/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TripartiteLatin.Layout
import FTQCLean.Stabilizer.PairedLatin.Board

/-!
# Prescribed positions on a Latin board

Use the former three-part board with some of its middle
positions reassigned to the panels. For each panel vertex,
the omissions consist of its incident panel edges and at most
one additional position. Odd vertices use this last position
on just one side.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

abbrev Outer (H X D : Type*) := (H ⊕ D) ⊕ X
abbrev Index (H X D : Type*) := Track (Outer H X D) (H ⊕ D)
abbrev Alphabet (H X D : Type*) := Option (Hub H X) ⊕ D ⊕ (H ⊕ D) ⊕ (H ⊕ D)

variable {H X D : Type*}

def middle : H ⊕ D ↪ Index H X D := Embedding.inl.trans PairedLatin.inner

def edgePos : Outer H X D ↪ Index H X D where
  toFun := Sum.elim patch (fun x => PairedLatin.inner (.inr x))
  inj' := by rintro (p | x) (q | y) <;> simp [patch, PairedLatin.inner]

def first : H ⊕ D ↪ Index H X D := Embedding.inl.trans outer

def basic : D ↪ Index H X D := Embedding.inr.trans middle

def extra (b : Bool) : Option (Hub H X) → Finset (Index H X D)
  | none => ∅
  | some (.inl h) => {middle (.inl h)}
  | some (.inr (s, x)) => if b = s then {outer (.inr x)} else ∅

variable [DecidableEq H] [DecidableEq X] [DecidableEq D] [Fintype H] [Fintype X] [Fintype D]

namespace Pairs

variable (M : Pairs H X (Outer H X D))

def absent (b : Bool) : Option (Hub H X) → Finset (Index H X D)
  | none => ∅
  | some v => ((univ.filter fun w => v ∈ ends (M.x b w, M.y b w)).map edgePos) ∪
    extra b (some v)

omit [Fintype H] [Fintype X] [Fintype D] [DecidableEq H] [DecidableEq X] [DecidableEq D] in
private theorem disjoint_extra (b : Bool) (v : Hub H X) (w : Outer H X D) :
    edgePos w ∉ extra b (some v) := by
  rcases v with h | ⟨s, y⟩
  · rcases w with p | x <;> simp [edgePos, middle, extra, patch, PairedLatin.inner]
  rcases w with p | x <;> by_cases he : b = s <;>
    simp [edgePos, extra, outer, patch, PairedLatin.inner, he]

theorem absent_count (b : Bool) (v : Hub H X) :
    #(M.absent b (some v)) = #(univ.filter fun w => v ∈ ends (M.x b w, M.y b w)) +
      (match v with | .inl _ => 1 | .inr _ => bias b v) := by
  rw [absent, card_union_of_disjoint, card_map]
  · rcases v with h | ⟨s, x⟩
    · simp [extra]
    by_cases he : b = s <;> simp [extra, bias, he]
  exact disjoint_left.mpr fun _ hi => by
    obtain ⟨w, _, rfl⟩ := mem_map.mp hi
    exact disjoint_extra _ _ _

theorem absent_balance (z : Option (Hub H X)) : #(M.absent false z) = #(M.absent true z) := by
  cases z with
  | none => rfl
  | some v =>
    rw [absent_count, absent_count]
    have hh := M.balance v
    cases v <;> simp only [bias] at hh ⊢ <;> omega

theorem absent_le (z : Option (Hub H X)) (b : Bool) :
    #(M.absent b z) ≤ Fintype.card (Outer H X D) + 1 := by
  cases z with
  | none => simp [absent]
  | some v =>
    rw [absent_count]
    refine Nat.add_le_add (card_le_univ _) ?_
    rcases v with h | ⟨s, x⟩
    · exact le_rfl
    simp only [bias]
    split <;> decide

@[simp] theorem first_mem (b : Bool) (z : Option (Hub H X)) (p : H ⊕ D) :
    first p ∉ M.absent b z := by
  rcases z with _ | h | ⟨s, x⟩
  · simp [absent]
  · simp [absent, extra, first, middle, edgePos, PairedLatin.inner, outer, patch, Sum.exists]
  by_cases he : b = s <;>
    simp [absent, extra, first, edgePos, PairedLatin.inner, outer, patch, Sum.exists, he]

@[simp] theorem middle_mem (b : Bool) (z : Option (Hub H X)) (p : H ⊕ D) :
    middle p ∈ M.absent b z ↔ ∃ h, z = some (.inl h) ∧ p = .inl h := by
  rcases z with _ | h | ⟨s, x⟩
  · simp [absent]
  · simp [absent, extra, middle, edgePos, PairedLatin.inner, patch, Sum.exists]
  by_cases he : b = s <;>
    simp [absent, extra, middle, edgePos, PairedLatin.inner, outer, patch, Sum.exists, he]

@[simp] theorem extra_mem (b : Bool) (z : Option (Hub H X)) (x : X) :
    outer (.inr x) ∈ M.absent b z ↔ z = some (.inr (b, x)) := by
  rcases z with _ | h | ⟨s, y⟩
  · simp [absent]
  · simp [absent, extra, middle, edgePos, PairedLatin.inner, outer, patch, Sum.exists]
  by_cases he : b = s <;>
    simp [absent, extra, edgePos, PairedLatin.inner, outer, patch, Sum.exists, he, eq_comm]

@[simp] theorem edge_mem (b : Bool) (z : Option (Hub H X)) (w : Outer H X D) :
    edgePos w ∈ M.absent b z ↔ z = some (M.x b w) ∨ z = some (M.y b w) := by
  cases z with
  | none => simp [absent]
  | some v => simp [absent, disjoint_extra, ends]

theorem edge_count (b : Bool) (w : Outer H X D) :
    #(univ.filter fun z => edgePos w ∈ M.absent b z) = 2 := by
  have he : (univ.filter fun z => edgePos w ∈ M.absent b z) =
      {some (M.x b w), some (M.y b w)} := by ext; simp
  rw [he, card_pair (fun h => M.apart b w (Option.some.inj h))]

end Pairs

end Symp.Checks.TripartiteLatin
