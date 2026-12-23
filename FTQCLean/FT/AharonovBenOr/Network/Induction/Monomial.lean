/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.ReversibleArithmetic
import FTQCLean.FT.AharonovBenOr.Network.Induction.ColumnSpread

/-!
# Column action on computational basis fibers

Two tests for the clean intertwining equation. Permutations pull
back the input labels. A diagonal gate must have constant phase on
each product fiber with nonzero amplitude.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open ReversibleArithmetic

variable {S : Ports}

theorem forward_entry {Z : Type} [DecidableEq Z] (e : Equiv.Perm Z) (x y : Z) :
    forwardMatrix e x y = if e.symm x = y then 1 else 0 := by
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]

theorem forward_gram {Z : Type} [DecidableEq Z] [Fintype Z] (e : Equiv.Perm Z) :
    (forwardMatrix e)ᴴ * forwardMatrix e = 1 := by
  simp only [forwardMatrix, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, Matrix.permMatrix_one]

def byColumn (f : S → Wire A Q → Wire A Q) (x : Wire A (words S Q)) :
    Wire A (words S Q) := fun a i => f i (fun b => x b i) a

theorem weave_forward (e : S → Equiv.Perm (Wire A Q)) (x y : Wire A (words S Q)) :
    blocks (weave fun i => forwardMatrix (e i)) x y =
      if byColumn (fun i => (e i).symm) x = y then 1 else 0 := by
  rw [blocks, Matrix.submatrix_apply, weave_entry]
  change (∏ i : S, forwardMatrix (e i) (fun a => x a i) (fun a => y a i)) = _
  have he : byColumn (fun i => (e i).symm) x = y ↔
      ∀ i, (e i).symm (fun a => x a i) = fun a => y a i :=
    ⟨fun h i => congrArg (fun w : Wire A (words S Q) => fun a => w a i) h,
      fun h => funext fun a => funext fun i => congrFun (h i) a⟩
  split
  · rename_i h
    exact prod_eq_one fun i _ => (forward_entry _ _ _).trans (ite_eq_left (he.mp h i))
  rename_i h
  obtain ⟨i, hi⟩ := not_forall.mp (mt he.mpr h)
  exact prod_eq_zero (mem_univ i) ((forward_entry _ _ _).trans (ite_eq_right hi))

theorem encodes_forward (c : Coding Q S) (e : S → Equiv.Perm (Wire A Q))
    (g : Equiv.Perm (Wire A Q))
    (h : ∀ x y, cleanBank c.encode A (byColumn (fun i => (e i).symm) x) y =
      cleanBank c.encode A x (g y)) :
    Encodes c (fun i => forwardMatrix (e i)) (forwardMatrix g) := by
  refine ⟨fun _ => forward_gram _, ?_⟩
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [weave_forward, forward_entry, g.symm_apply_eq, ite_mul, mul_ite,
    one_mul, mul_one, zero_mul, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  exact h x y

theorem weave_diagonal (d : S → Wire A Q → ℂ) :
    blocks (weave fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x => ∏ i : S, d i (fun a => x a i)) := by
  ext x y
  rw [blocks, Matrix.submatrix_apply, weave_entry]
  change (∏ i : S, Matrix.diagonal (d i) (fun a => x a i) (fun a => y a i)) = _
  by_cases h : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ h]
  have h' : ¬∀ i : S, (fun a => x a i) = fun a => y a i :=
    fun ha => h (funext fun a => funext fun i => congrFun (ha i) a)
  obtain ⟨i, hi⟩ := not_forall.mp h'
  exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem phase_gram {Z : Type} [DecidableEq Z] [Fintype Z] {d : Z → ℂ}
    (h : ∀ x, star (d x) * d x = 1) : (Matrix.diagonal d)ᴴ * Matrix.diagonal d = 1 := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  by_cases he : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, h]
  rw [Matrix.diagonal_apply_ne _ (Ne.symm he), star_zero, zero_mul, Matrix.one_apply_ne he]

theorem encodes_diagonal (c : Coding Q S) (d : S → Wire A Q → ℂ) (g : Wire A Q → ℂ)
    (hd : ∀ i x, star (d i x) * d i x = 1)
    (h : ∀ (x : Wire A (words S Q)) (y : Wire A Q), (∀ a, c.encode (x a) (y a) ≠ 0) →
      (∏ i : S, d i (fun a => x a i)) = g y) :
    Encodes c (fun i => Matrix.diagonal (d i)) (Matrix.diagonal g) := by
  refine ⟨fun i => phase_gram (hd i), ?_⟩
  rw [weave_diagonal]
  ext x y
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  by_cases he : ∀ a, c.encode (x a) (y a) ≠ 0
  · rw [h x y he]
  obtain ⟨a, ha⟩ := not_forall.mp he
  have hz : cleanBank c.encode A x y = 0 :=
    prod_eq_zero (mem_univ a) (not_not.mp ha)
  rw [hz, zero_mul, zero_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction
