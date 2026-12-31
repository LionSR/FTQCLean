/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageBlockGain

/-!
# Entropy and logical distinguishability

The difference of entropy and a nonnegative multiple of total
variation is concave in the input frame law. This makes it possible
to price a complete trajectory by the sum of individual block costs.
-/

open Real Finset Module

namespace DephasingStorageClifford

variable {V : Type*} [AddCommGroup V] [Fintype V]
  {p L a : ℝ} {n T : ℕ} {P : V → ℝ}

theorem FrameLaw.tv_le_one (hP : FrameLaw P) (t : V) : tv t P ≤ 1 := by
  rw [tv_eq_one_sub_two_lam hP.total]
  have h : 0 ≤ lam t P := mul_nonneg (by norm_num)
    (sum_nonneg fun _ _ => le_min (hP.nonneg _) (hP.nonneg _))
  linarith

private theorem split_entropy (hp : 0 ≤ p) (hp' : 2 * p ≤ 1) (hP : FrameLaw P) (c : V) :
    (1 - 2 * p) * DiscreteEntropy.H P + 2 * p * DiscreteEntropy.H (colNoise (1 / 2) c P) ≤
      DiscreteEntropy.H (colNoise p c P) := by
  simp only [DiscreteEntropy.H, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hu := concaveOn_negMulLog.2 (hP.nonneg x)
    ((hP.column (p := 1 / 2) (by norm_num) (by norm_num) c).nonneg x)
    (sub_nonneg.mpr hp') (by positivity : 0 ≤ 2 * p) (by ring)
  simp only [smul_eq_mul] at hu
  refine hu.trans_eq (congrArg negMulLog ?_)
  unfold colNoise
  ring

private theorem split_tv (hp : 0 ≤ p) (hp' : 2 * p ≤ 1) (t c : V) (P : V → ℝ) :
    tv t (colNoise p c P) ≤
      (1 - 2 * p) * tv t P + 2 * p * tv t (colNoise (1 / 2) c P) := by
  simp only [tv]
  rw [mul_left_comm (1 - 2 * p), mul_left_comm (2 * p), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← abs_of_nonneg (sub_nonneg.mpr hp'), ← abs_of_nonneg (by positivity : 0 ≤ 2 * p),
    ← abs_mul, ← abs_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) (abs_add_le _ _)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * p)]
  unfold colNoise
  ring

omit [Fintype V] in
private theorem run_column (p q : ℝ) (M : Fin T → Fin n → V) (c : V) (P : V → ℝ) :
    runSteps p T M (colNoise q c P) = colNoise q c (runSteps p T M P) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [runSteps, ih, runSteps, stepNoise, listNoise_column]; rfl

omit [Fintype V] in
theorem run_list (p : ℝ) (M : Fin T → Fin n → V) (cs : List V) (P : V → ℝ) :
    runSteps p T M (listNoise p cs P) = listNoise p cs (runSteps p T M P) := by
  induction cs generalizing P with
  | nil => rfl
  | cons c cs ih => rw [listNoise, ih, run_column, listNoise]

/-- Concave test of the frame law at the end of a schedule. -/
noncomputable def reward (t : V) (L a : ℝ) (P : V → ℝ) : ℝ :=
  DiscreteEntropy.H P + L - a * tv t P

theorem reward_split (t : V) (L : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hp' : 2 * p ≤ 1)
    (M : Fin T → Fin n → V) (P : V → ℝ) (hP : FrameLaw P) (c : V) :
    (1 - 2 * p) * reward t L a (runSteps p T M P) +
      2 * p * reward t L a (runSteps p T M (colNoise (1 / 2) c P)) ≤
      reward t L a (runSteps p T M (colNoise p c P)) := by
  rw [run_column, run_column]
  unfold reward
  linarith only [split_entropy hp hp' (hP.run hp (by linarith) M) c,
    mul_le_mul_of_nonneg_left (split_tv hp hp' t c (runSteps p T M P)) ha]

variable [Module F2 V] {W : Submodule F2 V}

omit [Fintype V] in
theorem UniformAlong.run (hu : UniformAlong P W) (p : ℝ) (M : Fin T → Fin n → V) :
    UniformAlong (runSteps p T M P) W := by
  intro x c hc
  have ht : colNoise 1 c P = P := by funext y; simp [colNoise, hu y c hc]
  simpa [colNoise] using congrFun ((run_column p 1 M c P).symm.trans
    (congrArg (runSteps p T M) ht)) x

theorem UniformAlong.tv_eq_zero (hu : UniformAlong P W) {t : V} (ht : t ∈ W) :
    tv t P = 0 := by simp [tv, fun x => hu x t ht]

end DephasingStorageClifford
