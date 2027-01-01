/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.BlockDeletion
import FTQCLean.ForMathlib.Probability.ThresholdDeficit
import FTQCLean.Quantum.Code.Preparation.CheckVariation

/-!
# Shallow circuits and protected sublevel sets of commuting checks

If the sublevel space for a maximum of additive violation scores
protects one qubit, its threshold is at most the mean score plus
the square root of that mean times the spread and sparsity factors.
There is no loss for the number of scores in the maximum.
-/

open Matrix Finset

namespace QCode.CheckBand

variable {ι X κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] [Fintype Ω] {Q : QCode (ι → X)} {P : JointTests κ (ι → X)}
    {V : Ω → QCode (ι → X)} {F : Ω → Finset κ} {U : Matrix (ι → X) (ι → X) ℂ}
    {s t w δ : ℕ} {g : ℝ} {c : Finset κ → ℝ} {b : ℝ}

/-- **Threshold estimate for any protected sublevel set.**
The weighted Hamming energy gap `g` divides the variance coefficient. -/
theorem threshold (hP : (⊤ : QCode (ι → X)).CheckBand P univ V F)
    (T : κ → Finset ι) (hs : ∀ k, (P.joint {k}).IsSupportedOn (T k))
    (hw : ∀ k, (T k).card ≤ w) (hδ : ∀ i, #{k | i ∈ T k} ≤ δ)
    (hc : IsUnitXOS c) (hQ : ∀ y, c (F y) < b → V y ≤ Q)
    {u : ι → ℝ} (hp : Q.InputGap U g u) (hu : ∀ i, 0 ≤ u i)
    (h : Spread U s t) (hg : 0 < g) (x : ι → X)
    (hu' : ∀ i, u i * (P.affected (inputTests h.unitary x) i).card ≤ ↑(s * δ)) :
    let p := fun y => ‖WithLp.toLp 2 ((V y).projMatrix *ᵥ U.col x)‖ ^ 2
    DeficitBound p (fun y => c (F y))
      (↑(s * δ) * ↑(t * w) / g) ↑(s * δ) b := by
  intro p
  refine ⟨fun _ => sq_nonneg _, fun _ => hc.nonneg _, by positivity,
    Nat.cast_nonneg _, fun z hz hz' => ?_⟩
  let f := fun B => z - min (c B) z
  have hf (y) (hy : f (F y) ≠ 0) : V y ≤ Q := by
    apply hQ
    by_contra! hn
    exact hy (sub_eq_zero.2 (min_eq_right (hz'.trans hn)).symm)
  let D := P.affected (inputTests h.unitary x)
  obtain ⟨ha, hb'⟩ := h.affected_bounds T hs hδ x
  have hb (k) := (hb' k).trans (Nat.mul_le_mul_left t (hw k))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀' hg).2
  refine (hP.variation hp hu h f hf x).trans ?_
  rw [sum_filter, mul_sum]
  refine sum_le_sum fun y _ => (mul_le_mul_of_nonneg_left
    (hc.sum_sq_threshold_le (F y) D hu hu' ha hb hz) (sq_nonneg _)).trans ?_
  change p y * _ ≤ _
  split
  · exact le_of_eq (mul_left_comm _ _ _)
  · simp

end QCode.CheckBand
