/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.SumFreeBound

/-!
# Arbitrary products of binary tri-colored matchings

The length multiplies and the number of bits adds. We retain
the three arrays in `Size`, so subsequent constructions can use
the actual columns.
-/

open Function

namespace F2.Tricolor

variable {A B ρ σ : Type*} {x y z : A → ρ → F2} {x' y' z' : B → σ → F2}

theorem restrict (h : Tricolor x y z) {e : B → A} (he : Injective e) :
    Tricolor (x ∘ e) (y ∘ e) (z ∘ e) := by
  intro i j k
  rw [comp_apply, comp_apply, comp_apply, h, he.eq_iff, he.eq_iff]

def pair (x : A → ρ → F2) (x' : B → σ → F2) (p : A × B) : ρ ⊕ σ → F2 :=
  Sum.elim (x p.1) (x' p.2)

theorem prod (h : Tricolor x y z) (h' : Tricolor x' y' z') :
    Tricolor (pair x x') (pair y y') (pair z z') := by
  intro i j k
  constructor
  · intro he
    have hl := (h i.1 j.1 k.1).mp (funext fun d => congrFun he (.inl d))
    have hr := (h' i.2 j.2 k.2).mp (funext fun d => congrFun he (.inr d))
    exact ⟨Prod.ext hl.1 hr.1, Prod.ext hl.2 hr.2⟩
  rintro ⟨rfl, rfl⟩
  funext d
  exact Sum.rec (fun a => congrFun (h.add i.1) a) (fun a => congrFun (h'.add i.2) a) d

/-- A binary tri-colored matching of the indicated size and dimension. -/
def Size (n r : ℕ) : Prop := ∃ x y z : Fin n → Fin r → F2, Tricolor x y z

variable {n m r s : ℕ}

theorem size [Fintype A] [Fintype ρ] (h : Tricolor x y z)
    (hn : Fintype.card A = n) (hr : Fintype.card ρ = r) : Size n r := by
  let i := (Fintype.equivFinOfCardEq hn).symm
  let j := (Fintype.equivFinOfCardEq hr).symm
  refine ⟨fun a b => x (i a) (j b), fun a b => y (i a) (j b), fun a b => z (i a) (j b), ?_⟩
  intro a b c
  rw [← h.restrict i.injective a b c]
  exact ⟨fun he => funext fun d => by
    obtain ⟨t, rfl⟩ := j.surjective d
    exact congrFun he t, fun he => funext fun d => congrFun he (j d)⟩

theorem Size.take (h : Size n r) (hm : m ≤ n) : Size m r := by
  obtain ⟨x, y, z, ht⟩ := h
  exact ⟨_, _, _, ht.restrict (Fin.castLEEmb hm).injective⟩

theorem Size.prod (h : Size n r) (h' : Size m s) : Size (n * m) (r + s) := by
  obtain ⟨x, y, z, ht⟩ := h
  obtain ⟨x', y', z', ht'⟩ := h'
  exact (ht.prod ht').size (by simp) (by simp)

theorem Size.power (h : Size n r) (d : ℕ) : Size (n ^ d) (r * d) := by
  obtain ⟨x, y, z, ht⟩ := h
  exact (ht.power (Fin d)).size (by simp) (by simp [mul_comm])

end F2.Tricolor
