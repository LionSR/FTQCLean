/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Units of the incidence algebra

This generalizes the construction of the Möbius function `mu` to invert any element `f` of the
incidence algebra whose diagonal entries `f x x` are units. This is the first TODO in
`Mathlib.Combinatorics.Enumerative.IncidenceAlgebra`.

* `IncidenceInverse.leftInv f` : defined by recursion on `#(Icc a b)`, with
  `g a b = -(∑_{a ≤ x < b} g a x f x b) (f b b)⁻¹`. If the diagonal is invertible then
  `leftInv f * f = 1` (`IncidenceInverse.leftInv_mul`).
* `IncidenceInverse.rightInv f` : the mirror recursion, with `f * rightInv f = 1`.
* `IncidenceInverse.isUnit_iff` : `IsUnit f ↔ ∀ x, IsUnit (f x x)`, over any ring.
* `IncidenceInverse.leftInv_zeta` : `leftInv zeta = mu`.
-/

open Finset

noncomputable section

namespace IncidenceInverse

variable {𝕜 α : Type*} [Ring 𝕜] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The left inverse as a bare function, defined by recursion on `#(Icc a b)`. -/
def leftFun (f : IncidenceAlgebra 𝕜 α) (a : α) : α → 𝕜
  | b =>
    if a = b then Ring.inverse (f a a)
    else
      -(∑ x ∈ (Ico a b).attach,
          let h := mem_Ico.1 x.2
          have : #(Icc a x) < #(Icc a b) :=
            card_lt_card (Icc_ssubset_Icc_right (h.1.trans h.2.le) le_rfl h.2)
          leftFun f a x * f x b) * Ring.inverse (f b b)
termination_by b => #(Icc a b)

lemma leftFun_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    leftFun f a b = if a = b then Ring.inverse (f a a)
      else -(∑ x ∈ Ico a b, leftFun f a x * f x b) * Ring.inverse (f b b) := by
  rw [leftFun]
  congr 1
  rw [← sum_attach (Ico a b) (fun x => leftFun f a x * f x b)]

/-- The left inverse of `f` in the incidence algebra. -/
def leftInv (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α :=
  ⟨leftFun f, fun a b hab => by
    rw [leftFun_apply, ite_eq_right (fun (h : a = b) => hab (h ▸ le_rfl))]
    have : Ico a b = ∅ := Ico_eq_empty fun h => hab h.le
    simp [this]⟩

lemma leftInv_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    leftInv f a b = if a = b then Ring.inverse (f a a)
      else -(∑ x ∈ Ico a b, leftInv f a x * f x b) * Ring.inverse (f b b) :=
  leftFun_apply f a b

/-- The diagonal of `leftInv f` is `(f x x)⁻¹`. -/
lemma leftInv_self (f : IncidenceAlgebra 𝕜 α) (x : α) :
    leftInv f x x = Ring.inverse (f x x) := by
  rw [leftInv_apply]
  simp

theorem leftInv_mul {f : IncidenceAlgebra 𝕜 α} (hf : ∀ x, IsUnit (f x x)) :
    leftInv f * f = 1 := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  by_cases h : a = b
  · subst h
    rw [Icc_self, sum_singleton, leftInv_self, Ring.inverse_mul_cancel _ (hf a)]
    simp
  · rw [ite_eq_right h, Icc_eq_cons_Ico hab, sum_cons, leftInv_apply, ite_eq_right h, mul_assoc,
      Ring.inverse_mul_cancel _ (hf b), mul_one, neg_add_cancel]

/-- The right inverse as a bare function. -/
def rightFun (f : IncidenceAlgebra 𝕜 α) (b : α) : α → 𝕜
  | a =>
    if a = b then Ring.inverse (f a a)
    else
      -(Ring.inverse (f a a) * ∑ x ∈ (Ioc a b).attach,
          let h := mem_Ioc.1 x.2
          have : #(Icc ↑x b) < #(Icc a b) :=
            card_lt_card (Icc_ssubset_Icc_left (h.1.le.trans h.2) h.1 le_rfl)
          f a x * rightFun f b x)
termination_by a => #(Icc a b)

lemma rightFun_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    rightFun f b a = if a = b then Ring.inverse (f a a)
      else -(Ring.inverse (f a a) * ∑ x ∈ Ioc a b, f a x * rightFun f b x) := by
  rw [rightFun]
  congr 1
  rw [← sum_attach (Ioc a b) (fun x => f a x * rightFun f b x)]

/-- The right inverse of `f` in the incidence algebra. -/
def rightInv (f : IncidenceAlgebra 𝕜 α) : IncidenceAlgebra 𝕜 α :=
  ⟨fun a b => rightFun f b a, fun a b hab => by
    rw [rightFun_apply, ite_eq_right (fun (h : a = b) => hab (h ▸ le_rfl))]
    have : Ioc a b = ∅ := Ioc_eq_empty fun h => hab h.le
    simp [this]⟩

lemma rightInv_apply (f : IncidenceAlgebra 𝕜 α) (a b : α) :
    rightInv f a b = if a = b then Ring.inverse (f a a)
      else -(Ring.inverse (f a a) * ∑ x ∈ Ioc a b, f a x * rightInv f x b) :=
  rightFun_apply f a b

lemma rightInv_self (f : IncidenceAlgebra 𝕜 α) (x : α) :
    rightInv f x x = Ring.inverse (f x x) := by
  rw [rightInv_apply]
  simp

theorem mul_rightInv {f : IncidenceAlgebra 𝕜 α} (hf : ∀ x, IsUnit (f x x)) :
    f * rightInv f = 1 := by
  ext a b hab
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
  by_cases h : a = b
  · subst h
    rw [Icc_self, sum_singleton, rightInv_self, Ring.mul_inverse_cancel _ (hf a)]
    simp
  · rw [ite_eq_right h, Icc_eq_cons_Ioc hab, sum_cons, rightInv_apply f a b, ite_eq_right h,
      mul_neg,
      ← mul_assoc, Ring.mul_inverse_cancel _ (hf a), one_mul, neg_add_cancel]

theorem leftInv_eq_rightInv {f : IncidenceAlgebra 𝕜 α} (hf : ∀ x, IsUnit (f x x)) :
    leftInv f = rightInv f :=
  left_inv_eq_right_inv (leftInv_mul hf) (mul_rightInv hf)

/-- **Units of the incidence algebra**: `f` is invertible iff every diagonal entry `f x x` is
invertible. -/
theorem isUnit_iff {f : IncidenceAlgebra 𝕜 α} : IsUnit f ↔ ∀ x, IsUnit (f x x) := by
  constructor
  · rintro ⟨u, rfl⟩ x
    have h1 := congrArg (fun g : IncidenceAlgebra 𝕜 α => g x x) u.mul_inv
    have h2 := congrArg (fun g : IncidenceAlgebra 𝕜 α => g x x) u.inv_mul
    simp only [IncidenceAlgebra.mul_apply, Icc_self, sum_singleton,
      IncidenceAlgebra.one_apply] at h1 h2
    simp only [↓reduceIte] at h1 h2
    exact isUnit_iff_exists.2 ⟨_, h1, h2⟩
  · intro hf
    refine ⟨⟨f, leftInv f, ?_, leftInv_mul hf⟩, rfl⟩
    rw [leftInv_eq_rightInv hf]
    exact mul_rightInv hf

/-- The Möbius function is the inverse of `zeta` in this sense too. -/
theorem leftInv_zeta [DecidableLE α] :
    leftInv (IncidenceAlgebra.zeta 𝕜 : IncidenceAlgebra 𝕜 α) = IncidenceAlgebra.mu 𝕜 := by
  have h : ∀ x, IsUnit ((IncidenceAlgebra.zeta 𝕜 : IncidenceAlgebra 𝕜 α) x x) := fun x => by
    simp
  exact left_inv_eq_right_inv (leftInv_mul h) IncidenceAlgebra.zeta_mul_mu

end IncidenceInverse

end
