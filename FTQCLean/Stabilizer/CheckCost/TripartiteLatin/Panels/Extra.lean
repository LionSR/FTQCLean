/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Construction.Embed

/-!
# Internal triangles on the symbols of a panel

A triangle uses three two-element labels and adds one site.
Its three incidences pay exactly the new baseline charge.
Thus the number of these triangles does not enter the premium.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin

open PairedLatin

variable {V U R A T P : Type*}

def liftTrio (e : V ↪ U) (t : Trio V) : Trio U :=
  (e t.1, e t.2.1, e t.2.2)

theorem lift_side (e : V ↪ U) (t : Trio V) (i : Fin 3) :
    sides (liftTrio e t) i = (e (sides t i).1, e (sides t i).2) := by
  fin_cases i <;> rfl

theorem lift_corners (e : V ↪ U) (t : Trio V) (f : U → U → F2) :
    corners (liftTrio e t) f = corners t (fun x y => f (e x) (e y)) := by
  simp only [corners, lift_side]

variable [DecidableEq V]

theorem lift_ends [DecidableEq U] (e : V ↪ U) (t : Trio V) (i : Fin 3) :
    ends (sides (liftTrio e t) i) = (ends (sides t i)).map e := by
  simp [lift_side, ends]

variable (L : Light V A T P) (t : R → Trio V)

private def flatten : A ⊕ (T ⊕ R) × Fin 3 → (A ⊕ T × Fin 3) ⊕ R × Fin 3
  | .inl a => .inl (.inl a)
  | .inr (.inl b, i) => .inl (.inr (b, i))
  | .inr (.inr r, i) => .inr (r, i)

private theorem flat_inj : Injective (flatten (A := A) (T := T) (R := R)) := by
  rintro (a | ⟨b | r, i⟩) (c | ⟨d | s, j⟩) <;> simp [flatten]

/-- The two lists may be joined when their pair labels are disjoint. -/
def extendLight (hi : Injective (fun z : R × Fin 3 => ends (sides (t z.1) z.2)))
    (hs : ∀ r i, #(ends (sides (t r) i)) = 2)
    (he : ∀ r i j, ends (supplied L.d L.t j) ≠ ends (sides (t r) i))
    (hl : ∀ r i p, leaves (L.s p) ≠ ends (sides (t r) i)) : Light V A (T ⊕ R) P where
  d := L.d
  t := Sum.elim L.t t
  s := L.s
  single := L.single
  edge := by
    have hinj := L.edge.sumElim hi (fun j z => he z.1 z.2 j)
    have h : ends ∘ supplied L.d (Sum.elim L.t t) =
        (Sum.elim (ends ∘ supplied L.d L.t)
          (fun z : R × Fin 3 => ends (sides (t z.1) z.2))) ∘ flatten := by
      funext z
      rcases z with a | ⟨b | r, i⟩ <;> rfl
    rw [h]
    exact hinj.comp flat_inj
  two := by
    rintro (a | ⟨b | r, i⟩)
    · exact L.two (.inl a)
    · exact L.two (.inr (b, i))
    exact hs r i
  leaf := L.leaf
  leaf_size := L.leaf_size
  leaf_ne := by
    rintro p (a | ⟨b | r, i⟩)
    · exact L.leaf_ne p (.inl a)
    · exact L.leaf_ne p (.inr (b, i))
    exact hl r i p
  outside := L.outside
  star := L.star

open Piece

theorem extra_sum [Fintype A] [Fintype T] [Fintype R] (d : A → V × V)
    (u : T → Trio V) (j k : V) :
    (∑ i, edgeSign j k (supplied d (Sum.elim u t) i)) =
    (∑ i, edgeSign j k (supplied d u i)) +
      ∑ r, corners (t r) (fun x y => edgeSign j k (x, y)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, supplied, Sum.elim_inl,
    Sum.elim_inr, corners, Prod.mk.eta, add_assoc]

end Symp.Checks.TripartiteLatin
