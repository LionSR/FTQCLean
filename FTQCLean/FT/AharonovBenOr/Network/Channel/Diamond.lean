/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Align
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Channel.Dilation.KrausFamilyTraceNorm

/-!
# Stabilized trace-norm bounds for the physical noise model

The bound in (2.4) is tested on every matrix with every finite
reference. We only need upper bounds. There is no choice of a
maximizing state or assumption of positivity for a difference.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}


variable {q a b : ℝ}
abbrev Process (X Y : Type) := Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ

/-- The complete trace norm of the complex-linear map is at most `q`. -/
def Diamond [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (L : Process X Y) (q : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (X × R) (X × R) ℂ),
    rectangularTraceNorm (tensorMapIdLM L M) ≤ q * rectangularTraceNorm M

theorem product_ext [Finite X] [Finite Y]
    {L H : Process (X × Y) Z} (h : ∀ (M : Matrix X X ℂ) (N : Matrix Y Y ℂ),
      L (M ⊗ₖ N) = H (M ⊗ₖ N)) : L = H := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  apply LinearMap.ext
  intro U
  rw [Matrix.matrix_eq_sum_single U]
  simp only [map_sum]
  refine sum_congr rfl fun ⟨i,j⟩ _ => sum_congr rfl fun ⟨k,l⟩ _ => ?_
  simpa only [Matrix.single_kronecker_single, mul_one] using
    h (Matrix.single i k (U (i,j) (k,l))) (Matrix.single j l 1)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {L : Process X Y}

theorem Diamond.comp [Fintype Z] [DecidableEq Z] {H : Process Y Z}
    (h : Diamond H a) (g : Diamond L b) (ha : 0 ≤ a) :
    Diamond (H.comp L) (a * b) := by
  intro R _ _ M
  rw [tensorMapIdLM_comp, LinearMap.comp_apply, mul_assoc]
  exact (h R _).trans (mul_le_mul_of_nonneg_left (g R M) ha)

theorem Diamond.mono (h : Diamond L a) (hab : a ≤ b) : Diamond L b := by
  intro R _ _ M
  exact (h R M).trans (mul_le_mul_of_nonneg_right hab (rectangularTraceNorm_nonneg M))

theorem Diamond.tp {D : KrausFamily X Y} (h : D.IsTP) : Diamond D.map 1 := by
  intro R _ _ M
  have he : tensorMapIdLM (δ := R) D.map = (D.tensorRight R).map := by
    apply product_ext
    intro U V
    rw [tensorMapIdLM_apply, tensorMapId_kronecker, KrausFamily.tensorRight,
      KrausFamily.map_prod, KrausFamily.map_single, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one]
  rw [he, one_mul]
  exact (h.tensorRight R).rectangularTraceNorm_map_le M

theorem norm_ports (e : Y ≃ X) (M : Matrix X X ℂ) :
    rectangularTraceNorm (M.submatrix e e) = rectangularTraceNorm M :=
  rectangularTraceNorm_reindex e.symm e.symm M

theorem Diamond.plain (h : Diamond L q) (M : Matrix X X ℂ) :
    rectangularTraceNorm (L M) ≤ q * rectangularTraceNorm M := by
  let i := Equiv.prodPUnit X
  let o := Equiv.prodPUnit Y
  have he : tensorMapIdLM L (M.submatrix i i) = (L M).submatrix o o := by
    ext x y
    rfl
  have ht := h PUnit (M.submatrix i i)
  rw [he, norm_ports, norm_ports] at ht
  exact ht

end

end FTQCLean.AharonovBenOr.LevelReduction
