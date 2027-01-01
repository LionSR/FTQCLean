/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Split
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Replacing three edge positions by a single triangle

The large panel has parts `2l, 2l, 2a+1`. Choose `z` of the
`a` pairs in the last class. Each chosen pair receives a full
cyclic shift between the first two classes, doubled by copy
bits. This gives `4lz` internal triangles. The map below
identifies their three edges and the remaining two lists
bijectively with the original two lists.
-/

open Finset Function

set_option synthInstance.maxSize 512

namespace Symp.Checks.TripartiteLatin

open PairedLatin

namespace Shifts

open Split

abbrev Rest (l m c : ℕ) :=
  (Split.Even l × Fin m) ⊕ (Bool × Split.Even l × Fin c) ⊕ Split.Even l

abbrev Tri (l z : ℕ) := Split.Even l × Split.Even z
abbrev Source (l z m c : ℕ) := (Bool × Rest l m c) ⊕ (Tri l z × Fin 3)

variable {l a z m c : ℕ} [NeZero l]
  (e : Fin z ⊕ Fin m ≃ Fin l) (k : Fin z ⊕ Fin c ≃ Fin a)

def slot : Rest l m c → ListSide l a
  | .inl (x, p) => .inl (x, x.2 + e (.inr p))
  | .inr (.inl (s, x, q)) => .inr (.inl (s, x, k (.inr q)))
  | .inr (.inr x) => .inr (.inr x)

def right (r : Tri l z) : Split.Even l := (r.2.1 ^^ r.1.1, r.1.2 + e (.inl r.2.2))

def triangle (r : Tri l z) : Trio (V l a) :=
  (.inr (false, r.1), .inr (true, right e r), .inl (some (r.2.1, k (.inl r.2.2))))

def address (r : Tri l z) : Fin 3 → Bool × ListSide l a :=
  ![(r.2.1 ^^ r.1.1, .inr (.inl (false, r.1, k (.inl r.2.2)))),
    (r.1.1, .inr (.inl (true, right e r, k (.inl r.2.2)))),
    (r.2.1, .inl (r.1, (right e r).2))]

def encode : Source l z m c → Bool × ListSide l a :=
  Sum.elim (Prod.map id (slot e k)) (fun p => address e k p.1 p.2)

def decode : Bool × ListSide l a → Source l z m c
  | (s, .inl (x, y)) =>
    match e.symm (y - x.2) with
    | .inl j => .inr ((x, s, j), 2)
    | .inr p => .inl (s, .inl (x, p))
  | (s, .inr (.inl (b, x, i))) =>
    match k.symm i with
    | .inl j =>
      if b then .inr (((s, x.2 - e (.inl j)), s ^^ x.1, j), 1)
      else .inr ((x, s ^^ x.1, j), 0)
    | .inr q => .inl (s, .inr (.inl (b, x, q)))
  | (s, .inr (.inr x)) => .inl (s, .inr (.inr x))

theorem left_inv : LeftInverse (decode e k) (encode e k) := by
  rintro (⟨s, ⟨x, p⟩ | ⟨b, x, q⟩ | x⟩ | ⟨⟨⟨b, x⟩, s, j⟩, i⟩)
  · simp [decode, encode, slot]
  · simp [decode, encode, slot]
  · rfl
  fin_cases i <;> cases s <;> cases b <;> simp [encode, address, right, decode]

theorem bijective : Bijective (encode e k) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨(left_inv e k).injective, ?_⟩
  have he := Fintype.card_congr e
  have hk := Fintype.card_congr k
  simp only [Source, Tri, Rest, ListSide, Split.Even, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin] at he hk ⊢
  rw [← he, ← hk]
  ring

def edge (l a : ℕ) (p : Bool × ListSide l a) :=
  ((pairs l a).x p.1 p.2, (pairs l a).y p.1 p.2)

theorem ends_inj : Injective (ends ∘ edge l a ∘ encode e k) :=
  (pairs l a).simple.comp (left_inv e k).injective

omit [NeZero l] in
/-- The slots of an internal triangle give its three edges,
in the same order as the syndrome labels. -/
theorem triangle_edge (r : Tri l z) (i : Fin 3) :
    edge l a (encode e k (.inr (r, i))) = sides (triangle e k r) i := by
  rcases r with ⟨⟨_ | _, x⟩, _ | _, j⟩ <;> fin_cases i <;> rfl

end Shifts

end Symp.Checks.TripartiteLatin
