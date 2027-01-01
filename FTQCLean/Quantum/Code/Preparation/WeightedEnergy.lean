/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.WeightedBall
import FTQCLean.Quantum.Code.Preparation.HammingOperator
import FTQCLean.Quantum.Code.Preparation.DiagonalConverse

/-!
# Logical dimension and weighted input energy

Any additive cost on input discrepancies is a sum of one-site
operators. After transport its compression commutes with the
protected actions. A strictly positive eigenspace of the compressed
shortfall would have to fit in the exceptional set of low-cost words.
-/

open Matrix Finset

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {s t K : ℕ} {U : Matrix (ι → X) (ι → X) ℂ}
    {g : ℝ} {c : ι → ℝ}

/-- A lower bound on weighted input energy, uniform over the output
subspace and the reference product word. -/
def InputGap (Q : QCode (ι → X)) (U : Matrix (ι → X) (ι → X) ℂ) (g : ℝ) (c : ι → ℝ) : Prop :=
  ∀ (x : ι → X) (v : (ι → X) → ℂ), v ∈ Q →
    g * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ∑ y, ‖(Uᴴ *ᵥ v) y‖ ^ 2 * weightedHammingDist c x y

private theorem diagonal_cost_mem (x : ι → X) (g : ℝ) (c : ι → ℝ) :
    diagonal (fun y => ((g - weightedHammingDist c x y : ℝ) : ℂ)) ∈
      siteErrors (fun _ => X) 1 := by
  have he : diagonal (fun y => ((g - weightedHammingDist c x y : ℝ) : ℂ)) =
      (g : ℂ) • 1 - ∑ i, (c i : ℂ) • (1 - basisProjector x {i}) := by
    ext y z
    by_cases h : y = z
    · subst z
      simp only [diagonal_apply_eq, weightedHammingDist, Complex.ofReal_sub, Complex.ofReal_sum,
        Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : x i = y i
      · simp [basisProjector, hi]
      · simp [basisProjector, hi, Ne.symm hi]
    · simp [Matrix.sum_apply, h, basisProjector]
  rw [he]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_siteErrors _))
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.sub_mem _
      (one_mem_siteErrors _) ((basisProjector_supported x {i}).mem_siteErrors (by simp))))

/-- **Weighted input gap.** Each open ball must have cardinality
strictly below the protected dimension. -/
theorem LogicalDimensionGE.weighted_energy {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    (hp : Q.LogicalDimensionGE L K) (h : Spread U s t)
    (hc : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hk : ∀ x : ι → X, #{y | weightedHammingDist c x y < g} < K) :
    Q.InputGap U g c := by
  intro x v hv
  let f (y : ι → X) := g - weightedHammingDist c x y
  have he := h.conjugate_mem_siteErrors (diagonal_cost_mem x g c)
  rw [mul_one] at he
  have hh := hp.sum_nonpos_of_exceptions U f
    (fun B hB => commute_compress_of_siteErrors (fun E hE => hc E hE B hB) he)
    _ (hk x) (fun y hy => sub_nonpos.2 (by simpa using hy)) v hv
  simp only [f, mul_sub, sum_sub_distrib, ← sum_mul, sub_nonpos] at hh
  have hn : ‖WithLp.toLp 2 (Uᴴ *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ :=
    Matrix.norm_eq_of_mulVec_eq (Unitary.star_mem h.unitary) rfl
  rw [← hn, EuclideanSpace.norm_sq_eq, mul_comm]
  exact hh

end QCode
