/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replacement.Packed

/-!
# Exchanging clean ports against a fresh register

Feed the damaged ports of a joint layer the actual input. On the
other ports exchange with a second copy of the layer. Keep only the
chosen output and discard the rest. This is a channel even when the
first copy contains an arbitrary simultaneous fault.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

namespace Switch

def pick (a : A → Bool) (x y : Wire A Q) : Wire A Q := fun i => if a i then x i else y i

def route (a : A → Bool) (Q : Ports) :
    Wire (side A A) Q ≃ (Wire A Q × Wire A Q) :=
  (split A A Q).trans
    { toFun := fun p => (pick a p.1 p.2, pick a p.2 p.1)
      invFun := fun p => (pick a p.1 p.2, pick a p.2 p.1)
      left_inv := by
        rintro ⟨x,y⟩
        ext i <;> cases he : a i <;> simp [pick, he]
      right_inv := by
        rintro ⟨x,y⟩
        ext i <;> cases he : a i <;> simp [pick, he] }

def enter (a : A → Bool) (x : Wire A Q) : Wire A Q ↪ Wire (side A A) Q :=
  (Function.Embedding.sectL (Wire A Q) x).trans (route a Q).symm.toEmbedding

def leave (b : B → Bool) (Q : Ports) : Device Q (side B B) B :=
  (KrausFamily.traceRight (Wire B Q) (Wire B Q)).reindex (route b Q) (Equiv.refl _)

theorem leave_tp (b : B → Bool) (Q : Ports) : (leave b Q).IsTP :=
  KrausFamily.isTP_traceRight.reindex _ _

def swapIn (a : A → Bool) (b : B → Bool) (x : Wire A Q)
    (L R : Device Q A B) : Device Q A B :=
  (leave b Q).comp ((tensorDevice L R).comp (KrausFamily.embed (enter a x)))

theorem swapIn_tp (a : A → Bool) (b : B → Bool) (x : Wire A Q)
    {L R : Device Q A B} (hl : L.IsTP) (hr : R.IsTP) : (swapIn a b x L R).IsTP :=
  (leave_tp b Q).comp (((hl.prod hr).reindex _ _).comp (KrausFamily.isTP_embed _))

theorem trace_pull {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (X : Matrix U U ℂ) :
    (KrausFamily.traceRight U V).adjoint.map X = X ⊗ₖ (1 : Matrix V V ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change (∑ t : V, ((Matrix.basisInclusion (Function.Embedding.sectL U t))ᴴ)ᴴ * X *
    (((Matrix.basisInclusion (Function.Embedding.sectL U t))ᴴ)ᴴ)ᴴ) (i,j) (k,l) = _
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single j]
  · rw [show ((i,j) : U × V) = Function.Embedding.sectL U j i from rfl,
      Matrix.mul_assoc, Matrix.basisInclusion_mul_apply_self]
    simp [Matrix.mul_apply, ite_and, Matrix.basisInclusion, Matrix.one_apply,
      eq_comm]
  · intro t _ ht
    rw [Matrix.mul_assoc]
    exact Matrix.basisInclusion_mul_apply_of_notMem _ _ (by simpa using ht) _
  · simp

def send (b : B → Bool) (X : Act Q B B) : Act Q (side B B) (side B B) :=
  (X ⊗ₖ (1 : Act Q B B)).submatrix (route b Q) (route b Q)

theorem leave_pull (b : B → Bool) (X : Act Q B B) :
    (leave b Q).adjoint.map X = send b X := by
  have e := pull_reindex (KrausFamily.traceRight (Wire B Q) (Wire B Q)) (route b Q)
    (Equiv.refl _) X
  rw [trace_pull] at e
  exact e

theorem enter_pull (a : A → Bool) (x : Wire A Q) (X : Act Q (side A A) (side A A)) :
    (KrausFamily.embed (enter a x)).adjoint.map X = X.submatrix (enter a x) (enter a x) := by
  ext i j
  change (∑ _ : Unit, (Matrix.basisInclusion (enter a x))ᴴ * X *
    ((Matrix.basisInclusion (enter a x))ᴴ)ᴴ) i j = _
  simp only [Fintype.sum_unique, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

end Switch

end

end FTQCLean.AharonovBenOr.LevelReduction
