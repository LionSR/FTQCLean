/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Gram

/-!
# Deviation on a specified set of physical outputs

Keep the full input reference. Equality outside the damaged sites
is an equality of partial traces, tested on the matrix units. The
factorization theorem recovers the support of every unobserved
Kraus branch from this single marginal equality.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section


variable {I Y D C : Type} [Fintype I] [DecidableEq I]
    [Fintype D] (e : Y ≃ D × C)

def omitRows (K : KrausFamily I Y) : KrausFamily I C where
  Index := K.Index × D
  op i := (K.op i.1).submatrix (fun x => e.symm (i.2, x)) id

/-- The output marginal with the input reference retained. This is
the corresponding block of the unnormalized Choi matrix. -/
def marginal (K : KrausFamily I Y) (a b : I) (x y : C) : ℂ :=
  ∑ d, K.map (Matrix.single a b 1) (e.symm (d, x)) (e.symm (d, y))

def SameOutside (K J : KrausFamily I Y) : Prop :=
  ∀ a b x y, marginal e K a b x y = marginal e J a b x y

theorem omitRows_entry (K : KrausFamily I Y) (a b : I) (x y : C) :
    (omitRows e K).map (Matrix.single a b 1) x y = marginal e K a b x y := by
  rw [KrausFamily.map_matrixUnit_apply, marginal]
  simp_rw [KrausFamily.map_matrixUnit_apply]
  change (∑ z : K.Index × D, K.op z.1 (e.symm (z.2, x)) a *
    star (K.op z.1 (e.symm (z.2, y)) b)) = _
  rw [Fintype.sum_prod_type, sum_comm]

theorem omitRows_map {K J : KrausFamily I Y} (h : SameOutside e K J) :
    (omitRows e K).map = (omitRows e J).map := by
  apply LinearMap.ext
  intro M
  rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun b _ => ?_
  have h₀ : (omitRows e K).map (Matrix.single a b 1) =
      (omitRows e J).map (Matrix.single a b 1) := by
    ext x y
    rw [omitRows_entry, omitRows_entry, h a b x y]
  have hs : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h₀]

variable [DecidableEq D]

/-- The operator obtained by applying the matrix unit |d⟩⟨b| to the
damaged tensor factor, leaving its complement unchanged. -/
def patch (d b : D) (M : Matrix Y I ℂ) : Matrix Y I ℂ :=
  fun x a => if (e x).1 = d then M (e.symm (b, (e x).2)) a else 0

theorem marginal_expansion [Finite C] {K J : KrausFamily I Y}
    (h : SameOutside e K J) (i : K.Index) :
    ∃ L : D → J.Index × D → ℂ, K.op i =
      ∑ d, ∑ j : J.Index × D, L d j • patch e d j.2 (J.op j.1) := by
  obtain ⟨T, ht⟩ := channel_factor (omitRows_map e h)
  refine ⟨fun d j => T (i, d) j, ?_⟩
  ext x a
  rw [Matrix.sum_apply, sum_eq_single (e x).1]
  · have he := congrFun (congrFun (ht (i, (e x).1)) (e x).2) a
    simp only [Matrix.sum_apply, Matrix.smul_apply, patch, ite_true, omitRows,
      Matrix.submatrix_apply, id_eq, Prod.mk.eta, Equiv.symm_apply_apply] at he ⊢
    exact he
  · intro d _ hd
    simp [Matrix.sum_apply, patch, Ne.symm hd]
  · simp

theorem marginal_support [Finite C] {K J : KrausFamily I Y}
    (h : SameOutside e K J) {U : Submodule ℂ (Matrix Y I ℂ)}
    (hu : ∀ d b j, patch e d b (J.op j) ∈ U) (i : K.Index) : K.op i ∈ U := by
  obtain ⟨L, hL⟩ := marginal_expansion e h i
  rw [hL]
  exact U.sum_mem fun _ _ => U.sum_mem fun _ _ => U.smul_mem _ (hu _ _ _)

end

end FTQCLean.AharonovBenOr.LevelReduction
