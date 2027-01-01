/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckRealization

/-!
# Pasting orthogonal partial spreads on two registers

In the notation of Yu et al., arXiv:0901.1968, Section III,
one register can use the zero projection left free by the other.
Here the projection can have arbitrary dimension. In addition to
distance three, we keep the incidences and the commutation test.
-/

open Finset

namespace Symp.Checks

variable {ι ρ κ τ : Type*} {g : κ ⊕ τ → Symp ι F2} {h : κ → Symp ρ F2}

/-- Place the second partial spread in the subspace where all the
last coordinates are zero. -/
def paste (g : κ ⊕ τ → Symp ι F2) (h : κ → Symp ρ F2) (j : κ ⊕ τ) : Symp (ι ⊕ ρ) F2 :=
  sumElim (g j) (Sum.elim h (fun _ => 0) j)

theorem paste_left (i : ι) (t : Fin 3) :
    columns (paste g h) (.inl i, t) = columns g (i, t) := by
  fin_cases t <;> rfl

theorem paste_right (i : ρ) (t : Fin 3) :
    columns (paste g h) (.inr i, t) = Sum.elim (columns h (i, t)) (fun _ => 0) := by
  funext j
  rcases j with j | j <;> fin_cases t <;> rfl

/-- A nonzero projection on the first register separates its columns
from the columns of the second register. -/
theorem Separate.paste_of_nonzero (hg : Separate g) (hh : Separate h)
    (hp : ∀ p, (fun j => columns g p (.inr j)) ≠ 0) :
    Separate (paste g h) := by
  have hne (i : ι) (u : ρ) (t v : Fin 3) :
      columns (paste g h) (.inl i, t) ≠ columns (paste g h) (.inr u, v) := by
    rw [paste_left, paste_right]
    intro he
    apply hp (i, t)
    rw [he]
    rfl
  constructor
  · rintro ⟨i | i, t⟩ he
    · rw [paste_left] at he
      exact hg.1 _ he
    rw [paste_right] at he
    exact hh.1 (i, t) (funext fun j => congrFun he (.inl j))
  rintro ⟨i | i, t⟩ ⟨j | j, u⟩ he
  · rw [paste_left, paste_left] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hg.2 he)
    rfl
  · exact (hne _ _ _ _ he).elim
  · exact (hne _ _ _ _ he.symm).elim
  rw [paste_right, paste_right] at he
  have he' : columns h (i, t) = columns h (j, u) :=
    funext fun k => congrFun he (.inl k)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hh.2 he')
  rfl

variable [Fintype ι] [Fintype ρ]

theorem paste_orthogonal (hg : ∀ j k, form (g j) (g k) = 0)
    (hh : ∀ j k, form (h j) (h k) = 0) (j k : κ ⊕ τ) :
    form (paste g h j) (paste g h k) = 0 := by
  rw [paste, paste, form_sumElim, hg, zero_add]
  cases j <;> cases k <;> simp [hh]

theorem weight_paste (g : κ ⊕ τ → Symp ι F2) (h : κ → Symp ρ F2) (j : κ ⊕ τ) :
    weight (paste g h j) = weight (g j) + Sum.elim (fun i => weight (h i)) (fun _ => 0) j := by
  classical
  rw [paste, weight_sumElim]
  cases j <;> simp

variable [DecidableEq ι] [DecidableEq ρ] [Fintype κ] [Fintype τ]

theorem load_paste_left (g : κ ⊕ τ → Symp ι F2) (h : κ → Symp ρ F2) (i : ι) :
    #(univ.filter fun j => Sum.inl i ∈ support (paste g h j)) =
      #(univ.filter fun j => i ∈ support (g j)) := by
  simp only [mem_support]
  rfl

theorem load_paste_right (g : κ ⊕ τ → Symp ι F2) (h : κ → Symp ρ F2) (i : ρ) :
    #(univ.filter fun j => Sum.inr i ∈ support (paste g h j)) =
      #(univ.filter fun j => i ∈ support (h j)) := by
  simp only [card_filter, Fintype.sum_sum_type, mem_support]
  have he (j : τ) : paste g h (.inr j) (.inl (.inr i)) = 0 ∧
      paste g h (.inr j) (.inr (.inr i)) = 0 := ⟨rfl, rfl⟩
  simp only [(he _).1, (he _).2, ne_eq, not_true_eq_false, or_self, ↓reduceIte, sum_const_zero,
    add_zero]
  rfl

end Symp.Checks
