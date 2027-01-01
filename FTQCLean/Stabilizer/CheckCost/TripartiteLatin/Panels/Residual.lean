/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Shifts

/-!
# Balance after extracting cyclic shifts

Each remaining even-by-even rectangle is still split by
agreement of the two copy bits. The exceptional last row
is unchanged, so it still pays for the extra endpoints.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Shifts

open Split

variable {l a z m c : ℕ} [NeZero l]
  (e : Fin z ⊕ Fin m ≃ Fin l) (k : Fin z ⊕ Fin c ≃ Fin a)

def selected (s : Bool) (w : Rest l m c) := edge l a (s, slot e k w)

private def occurs (v : V l a) (s : Bool) (w : Rest l m c) : ℕ :=
  if v ∈ ends (selected e k s w) then 1 else 0

private def flip : Equiv.Perm (Split.Even l) where
  toFun p := (!p.1, p.2)
  invFun p := (!p.1, p.2)
  left_inv := by intro p; simp
  right_inv := by intro p; simp

section

omit [NeZero l]

private theorem at_cross (s : Bool) (x : Split.Even l) (p : Fin m) :
    selected e k s (.inl (x, p)) =
      (.inr (false, x), .inr (true, s ^^ x.1, x.2 + e (.inr p))) := rfl

private theorem at_even (s b : Bool) (x : Split.Even l) (p : Fin c) :
    selected e k s (.inr (.inl (b, x, p))) =
      (.inr (b, x), .inl (some (s ^^ x.1, k (.inr p)))) := rfl

private theorem at_odd (s : Bool) (x : Split.Even l) :
    selected e k s (.inr (.inr x)) = (.inr (!s, x), .inl none) := rfl

private theorem cross_balance (v : V l a) :
    ∑ w, occurs e k v false (.inl w) = ∑ w, occurs e k v true (.inl w) := by
  rcases v with h | ⟨_ | _, y⟩
  · apply sum_congr rfl
    rintro ⟨x, j⟩ _
    simp [occurs, at_cross, ends]
  · apply sum_congr rfl
    rintro ⟨x, j⟩ _
    simp [occurs, at_cross, ends]
  apply Fintype.sum_equiv (Equiv.prodCongr flip (Equiv.refl _))
  rintro ⟨⟨r, i⟩, j⟩
  cases r <;> simp [occurs, at_cross, ends, flip]

private theorem even_balance (v : V l a) :
    ∑ w, occurs e k v false (.inr (.inl w)) = ∑ w, occurs e k v true (.inr (.inl w)) := by
  rcases v with h | p
  · apply Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr flip (Equiv.refl _)))
    rintro ⟨t, ⟨r, i⟩, j⟩
    cases r <;> simp [occurs, at_even, ends, flip]
  apply sum_congr rfl
  rintro ⟨t, x, j⟩ _
  simp [occurs, at_even, ends]

private theorem odd_balance (v : V l a) :
    (∑ w, occurs e k v false (.inr (.inr w))) + bias false v =
      (∑ w, occurs e k v true (.inr (.inr w))) + bias true v := by
  rcases v with h | ⟨_ | _, x⟩ <;> simp [occurs, at_odd, ends, bias]

end

def remaining : Pairs (Odd a) (Split.Even l) (Rest l m c) where
  x s w := (selected e k s w).1
  y s w := (selected e k s w).2
  apart s w := (pairs l a).apart s (slot e k w)
  simple := fun i j he => Sum.inl.inj (ends_inj e k (a₁ := .inl i) (a₂ := .inl j) he)
  balance := by
    intro v
    rw [card_filter, card_filter]
    change (∑ w, occurs e k v false w) + _ = (∑ w, occurs e k v true w) + _
    simp only [Fintype.sum_sum_type, cross_balance, even_balance, add_assoc, odd_balance]

end Shifts

end Symp.Checks.TripartiteLatin
