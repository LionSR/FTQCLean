/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointOutput

/-!
# Which classical reports can be seen at a cut?

Population refers to a nonzero entry in the operator span of a
fixed fault pattern. A bad output interface is closed under all
matrices on its own wires.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}


def Populated (U : Space Q B A) (x : Wire B Q) : Prop :=
  ∃ M ∈ U, ∃ z, M x z ≠ 0

def Off (β : B → Bool) (x y : Wire B Q) : Prop :=
  ∀ i, β i = false → x i = y i

def Stable (U : Space Q B A) (f : Wire B Q → O) : Prop :=
  ∀ β, LeftClosed U β → ∀ x y, Populated U x → Off β x y → f x = f y

theorem bank_nonzero {R : B → Mat Q S} {x : Wire B Q} {y : Wire B S}
    (h : bank R x y ≠ 0) (i : B) : R i (x i) (y i) ≠ 0 :=
  (prod_ne_zero_iff.mp h) i (mem_univ _)

theorem LeftClosed.populate (h : LeftClosed U β) {x y : Wire B Q}
    (hx : Populated U x) (hy : Off β x y) : Populated U y := by
  obtain ⟨M, hm, z, hz⟩ := hx
  let R : B → Mat Q Q := fun i =>
    if β i then Matrix.single (y i) (x i) 1 else 1
  have hr : Allows Scalar β R := by
    intro i hi
    exact ⟨1, by simp [R, hi]⟩
  have he (a : Wire B Q) (i : B) : R i (y i) (a i) = if x i = a i then 1 else 0 := by
    cases hβ : β i
    · simp [R, hβ, Matrix.one_apply, hy i hβ]
    by_cases ha : x i = a i <;> simp [R, hβ, ha]
  have hR (a : Wire B Q) : bank R y a = if a = x then 1 else 0 := by
    change ∏ i, R i (y i) (a i) = _
    split
    · rename_i ha
      subst a
      simp only [he, ↓reduceIte, prod_const_one]
    · rename_i ha
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      apply prod_eq_zero (mem_univ i)
      rw [he, ite_eq_right (Ne.symm hi)]
  refine ⟨_, h hm hr, z, ?_⟩
  simpa [Matrix.mul_apply, hR] using hz

end

end FTQCLean.AharonovBenOr.LevelReduction
