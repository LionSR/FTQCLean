/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.SyndromeMass
import FTQCLean.Quantum.Channel.UnitaryTransfer
import FTQCLean.Classical.TensorCodes.Puncturing

/-!
# Reading the output energy of a channel

A final simultaneous measurement of a commuting family gives a law on check
defects. The checks may be redundant. Restriction to any subset is an exact
marginal, so an upper bound on a decreasing function of the number of defects
can use a different subset for every conditional channel.
-/

open Matrix Pauli Finset
open scoped InnerProductSpace

namespace KrausFamily

variable {ι B I : Type} [Fintype ι] [DecidableEq ι]
  {G : B → Pauli ι} {S : StabCode ι} (K : KrausFamily I (ι → F2))

/-- Joint output syndrome law on basis input `x`, including every Kraus outcome. -/
noncomputable def syndromeLaw (G : B → Pauli ι) (x : I) (s : B → F2) : ℝ :=
  ∑ j, syndromeMass G (WithLp.toLp 2 ((K.op j).col x)) s

theorem syndromeLaw_nonneg (G : B → Pauli ι) (x : I) (s : B → F2) :
    0 ≤ K.syndromeLaw G x s :=
  sum_nonneg fun _ _ => syndromeMass_nonneg ..

private theorem col_energy (X : Matrix (ι → F2) I ℂ) (x : I) :
    ‖(WithLp.toLp 2 (X.col x) : EuclideanSpace ℂ (ι → F2))‖ ^ 2 = ((Xᴴ * X) x x).re := by
  let v : EuclideanSpace ℂ (ι → F2) := WithLp.toLp 2 (X.col x)
  have he : (Xᴴ * X) x x = inner ℂ v v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [he, inner_self_eq_norm_sq_to_K]
  change ‖v‖ ^ 2 = ((↑‖v‖ : ℂ) ^ 2).re
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem syndromeLaw_eq (G : B → Pauli ι) (x : I) (s : B → F2) :
    K.syndromeLaw G x s = (K.adjoint.map (syndromeSpace G s).projMatrix x x).re := by
  simp only [syndromeLaw, map_apply, adjoint, Matrix.sum_apply, Complex.re_sum,
    conjTranspose_conjTranspose]
  refine sum_congr rfl fun i _ => ?_
  let U := syndromeSpace G s
  rw [syndromeMass_eq]
  change ‖(WithLp.toLp 2 (U.projMatrix *ᵥ (K.op i).col x) :
    EuclideanSpace ℂ (ι → F2))‖ ^ 2 = _
  rw [← col_mul_eq_mulVec_col, col_energy, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc U.projMatrix, Submodule.projMatrix_mul_self,
    ← Matrix.mul_assoc]

variable [Fintype B] [DecidableEq B]

theorem sum_syndromeLaw (hG : S.IsGeneratedBy G) (x : I) :
    ∑ s, K.syndromeLaw G x s = (K.adjoint.map 1 x x).re := by
  simp only [syndromeLaw, map_apply, adjoint, Matrix.sum_apply, Complex.re_sum,
    conjTranspose_conjTranspose, Matrix.mul_one]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ =>
    (sum_syndromeMass hG.isHermitian hG.commute _).trans (col_energy ..)

/-- Forgetting outcomes is the same as measuring only the retained checks. -/
theorem syndromeLaw_marginal (hG : S.IsGeneratedBy G) (x : I) (J : Finset B) (t : J → F2) :
    ∑ s : B → F2 with (fun j : J => s j) = t, K.syndromeLaw G x s =
      K.syndromeLaw (fun j : J => G j) x t := by
  let r (s : B → F2) (j : J) := s j
  let M (j : J) := G j
  have hle (u : J → F2) (_ : u ∈ univ) :
      ∑ s with r s = u, K.syndromeLaw G x s ≤ K.syndromeLaw M x u := by
    unfold syndromeLaw
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    refine (sum_syndromeMass_le_restrict hG.isHermitian hG.commute _ _ J).trans ?_
    rw [← sum_singleton (fun y => syndromeMass M (WithLp.toLp 2 ((K.op i).col x)) y) u]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => syndromeMass_nonneg ..
    rintro y hy
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hy
    exact mem_singleton.mpr (mem_filter.mp hs).2
  apply (sum_eq_sum_iff_of_le hle).mp _ t (mem_univ _)
  rw [sum_fiberwise]
  simp only [syndromeLaw]
  rw [sum_comm, sum_comm (s := univ) (f := fun s i =>
    syndromeMass M (WithLp.toLp 2 ((K.op i).col x)) s)]
  exact sum_congr rfl fun _ _ => (sum_syndromeMass hG.isHermitian hG.commute _).trans
    (sum_syndromeMass (G := M) (fun j => hG.isHermitian j) (fun i j => hG.commute i j) _).symm

/-- The expectation of any function of the stabilizer Hamiltonian's energy.
Each violated check contributes one unit. -/
noncomputable def defects (G : B → Pauli ι) (x : I) (u : ℕ → ℝ) : ℝ :=
  ∑ s, u (hammingNorm s) * K.syndromeLaw G x s

theorem defects_le_restrict (hG : S.IsGeneratedBy G) (x : I) (J : Finset B)
    {u : ℕ → ℝ} (hu : Antitone u) :
    K.defects G x u ≤ K.defects (fun j : J => G j) x u := by
  let r (s : B → F2) (j : J) := s j
  unfold defects
  rw [← sum_fiberwise univ r]
  refine sum_le_sum fun t _ => ?_
  rw [← K.syndromeLaw_marginal hG x J, mul_sum]
  refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right (hu ?_) (syndromeLaw_nonneg ..)
  rw [← (mem_filter.mp hs).2]
  exact LinearCode.hammingNorm_restrict_le J s

end KrausFamily
