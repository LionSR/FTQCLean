/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Preparation

/-!
# Viewing the retained wires of a larger circuit

An observable on the visible outputs acts by the identity on the
remaining wires. The elementary identities below include empty
wire sets and arbitrary changes of port names.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

def HiddenEq (i : A → B) (x y : Wire B Q) : Prop :=
  ∀ b, (∀ a, i a ≠ b) → x b = y b

open Classical in
def expose (i : A → B) : Act Q A A →ₗ[ℂ] Act Q B B where
  toFun M := Matrix.of fun x y => if HiddenEq i x y then M (x ∘ i) (y ∘ i) else 0
  map_add' M N := by
    ext x y
    simp only [Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  map_smul' z M := by
    ext x y
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]
    split <;> simp

open Classical in
theorem expose_apply (i : A → B) (M : Act Q A A) (x y : Wire B Q) :
    expose i M x y = if HiddenEq i x y then M (x ∘ i) (y ∘ i) else 0 := rfl

theorem HiddenEq.eq {i : A → B} {x y : Wire B Q}
    (h : HiddenEq i x y) (he : x ∘ i = y ∘ i) : x = y := by
  funext b
  by_cases hb : ∃ a, i a = b
  · obtain ⟨a, rfl⟩ := hb
    exact congrFun he a
  exact h b (not_exists.mp hb)

theorem expose_id (M : Act Q A A) : expose (id : A → A) M = M := by
  ext x y
  rw [expose_apply, ite_eq_left (show HiddenEq (id : A → A) x y from
    fun b h => False.elim (h b rfl))]
  rfl

theorem expose_diagonal (i : A → B) (f : Wire A Q → ℂ) :
    expose i (Matrix.diagonal f) = Matrix.diagonal (fun x => f (x ∘ i)) := by
  ext x y
  rw [expose_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left (show HiddenEq i x x from fun _ _ => rfl), Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ he]
  split
  · next h => exact Matrix.diagonal_apply_ne _ (fun hxy => he (h.eq hxy))
  rfl

theorem expose_one (i : A → B) : expose i (1 : Act Q A A) = 1 := by
  have h := expose_diagonal i (fun _ : Wire A Q => (1 : ℂ))
  simpa only [Matrix.diagonal_one] using h

theorem expose_sink (i : A → B) (h : IsEmpty A) (M : Act Q A A) :
    ∃ c : ℂ, expose i M = c • 1 ∧ M = c • 1 := by
  let r : Wire A Q := fun a => (h.false a).elim
  have he : M = M r r • 1 := by
    ext x y
    rw [Subsingleton.elim x r, Subsingleton.elim y r,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  refine ⟨_, ?_, he⟩
  exact (congrArg (expose i) he).trans (by rw [map_smul, expose_one])

end

end FTQCLean.AharonovBenOr.LevelReduction
