/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# The isotropy floor: the linear-algebra core

Let `Y : J → D → ZMod 2` be a binary matrix with rows indexed by a finite set `J` (the odd
`T` gates of a circuit) and columns indexed by the data qubits `D`. Suppose that

* the columns are pairwise orthogonal and of even weight: `∑ j, Y j a * Y j b = 0` for all
  `a, b` (including `a = b`);
* the triple products `∑ j, Y j a * Y j b * Y j c` are the entries of a trilinear form `T`
  whose radical `{w | ∀ b c, ∑ a, w a * T a b c = 0}` is zero.

Then `2 |D| + 1 ≤ |J|`. This is the argument of Mazumder, *Exact `T`-counts of `CCZ` layers
from an isotropy bound* (arXiv:2610.01024v3), Section 2.1 and Lemma 13 (`lem:allones`): the
column space is self-orthogonal, so `|J| ≥ 2 rank Y`; a vanishing combination of columns lies
in the radical, so `rank Y = |D|`; and if `|J| = 2 |D|` the all-ones vector would be a
combination of the columns, which again lies in the radical.
-/

open Module Matrix

namespace TCount

variable {J D : Type*} [Fintype J] [Fintype D]

/-- **The isotropy floor for a non-degenerate pure-cubic moment form**
(arXiv:2610.01024v3, Section 2.1, Theorem 14 with `d = 0` and Corollary 16).
A binary matrix whose columns are self-orthogonal, and whose triple column products
form a trilinear form with zero radical, has at least `2 |D| + 1` rows. -/
theorem isotropy_floor (Y : J → D → ZMod 2) (T : D → D → D → ZMod 2)
    (hA : ∀ a b, ∑ j, Y j a * Y j b = 0)
    (hT : ∀ a b c, ∑ j, Y j a * Y j b * Y j c = T a b c)
    (hrad : ∀ w : D → ZMod 2, (∀ b c, ∑ a, w a * T a b c = 0) → w = 0)
    (hD : Nonempty D) :
    2 * Fintype.card D + 1 ≤ Fintype.card J := by
  classical
  let M : Matrix J D (ZMod 2) := Matrix.of Y
  -- a combination of columns, paired against two columns, is a slice of `T`
  have slice : ∀ (w : D → ZMod 2) b c,
      ∑ a, w a * T a b c = ∑ j, (M.mulVec w) j * Y j b * Y j c := by
    intro w b c
    simp only [← hT, Finset.mul_sum, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  -- the columns are independent
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply hrad
    intro b c
    rw [slice]
    have : M.mulVec w = 0 := hw
    simp [this]
  -- self-orthogonality: `Mᵀ M = 0`
  have hself : LinearMap.range M.mulVecLin ≤ LinearMap.ker Mᵀ.mulVecLin := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
    have : Mᵀ * M = 0 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
        Matrix.zero_apply]
      exact hA a b
    simp [this]
  have hrange : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = Fintype.card D := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fintype_fun_eq_card]
  have hrankT : finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = Fintype.card D := by
    have h1 : Mᵀ.rank = M.rank := Matrix.rank_transpose M
    rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin] at h1
    rw [h1, hrange]
  have hker : finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) + Fintype.card D =
      Fintype.card J := by
    have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hrankT, finrank_fintype_fun_eq_card] at this
    omega
  have hle : Fintype.card D ≤ finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
    rw [← hrange]; exact Submodule.finrank_mono hself
  by_contra hlt
  -- equality case: the column space is its own orthogonal complement
  have heq : LinearMap.range M.mulVecLin = LinearMap.ker Mᵀ.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le hself (by rw [hrange]; omega)
  -- the all-ones vector is orthogonal to every column
  have hone : (fun _ => (1 : ZMod 2)) ∈ LinearMap.ker Mᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext a
    have := hA a a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      mul_one, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize Y j a = z
    fin_cases z <;> rfl
  rw [← heq] at hone
  obtain ⟨w, hw⟩ := hone
  have hw' : M.mulVec w = fun _ => 1 := hw
  have hw0 : w = 0 := by
    apply hrad
    intro b c
    rw [slice, hw']
    simpa using hA b c
  have hJ : Nonempty J := by
    have : 0 < Fintype.card J := by
      have := Fintype.card_pos (α := D); omega
    exact Fintype.card_pos_iff.mp this
  obtain ⟨j⟩ := hJ
  have := congrFun hw' j
  simp [hw0] at this

end TCount
