/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Sample

/-!
# Sparse codes achieve the fixed-width stabilizer capacity

The finite stabilizer scores converge. An arbitrarily late good sample
is enough to build sparse codes at every sufficiently large length.
This gives the full supremum of stabilizer rates even if check weight
and degree must be bounded uniformly in length, with distance and
negative log failure both of order at least the square root of length.
The bounds may depend on the gap to capacity.
-/

open Finset Filter PatternLoss Real
open scoped Topology

namespace HazardLoss.Line

section Varying

variable {w : ℕ → ℕ} {p : ℕ → ℝ} {δ Q : ℝ}

/-- Sublinear width makes both finite-sample costs negligible, for any
fixed margin. This holds along arbitrary subsequences of array sizes. -/
theorem ample_samples (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hδ : 0 < δ) :
    ∃ r : ℕ, 14 ≤ r ∧ 28 < δ * r ∧ ∀ᶠ m : ℕ in atTop,
      1 + 4 * ((w m - 1 : ℕ) : ℝ) ≤ δ * m ∧
      9 * w m * log (2 / blockBudget r) ≤ 4 * δ ^ 2 * m := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max (14 : ℝ) (28 / δ))
  obtain ⟨hr, hd⟩ := max_lt_iff.mp hr
  rw [div_lt_iff₀ hδ, mul_comm] at hd
  refine ⟨r, by exact_mod_cast hr.le, hd, ?_⟩
  have h₁ := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add (hsize.const_mul 4)
  have h₂ := hsize.const_mul (9 * log (2 / blockBudget r))
  rw [mul_zero, add_zero] at h₁
  rw [mul_zero] at h₂
  filter_upwards [h₁.eventually_lt_const hδ,
    h₂.eventually_lt_const (by positivity : 0 < 4 * δ ^ 2), eventually_gt_atTop 0] with m ha hb hm
  change 1 / (m : ℝ) + 4 * ((w m : ℝ) / m) < δ at ha
  change 9 * log (2 / blockBudget r) * ((w m : ℝ) / m) < 4 * δ ^ 2 at hb
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by positivity)] at ha
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at hb
  have hle : ((w m - 1 : ℕ) : ℝ) ≤ w m := Nat.cast_le.mpr (Nat.sub_le _ _)
  constructor <;> linarith only [ha, hb, hle]

/-- Variational capacity for sublinear line windows. -/
theorem capacity_score (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0)) :
    IsGreatest {R : ℝ | StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight (fun _ => p n)) R}
      (liminf (fun n => score n (w n) (p n)) atTop) := by
  refine stabilizer_capacity_of_reads (H := fun n => window n (w n))
    (b := fun n _ => w n) (fun n _ => hp n) (fun n _ => hp' n)
    (Eventually.of_forall fun _ => lost_mono _)
    (hw.mono fun _ h => reads _ h fun j => (card_window j).le) ?_
  refine hsize.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  field_simp

/-- A sparse construction up to an upper limit of finite scores proves
convergence and identifies the operational capacity simultaneously. -/
theorem limit_from_sparse (hw : ∀ᶠ n in atTop, 0 < w n)
    (hp : ∀ n, 0 ≤ p n) (hp' : ∀ n, p n ≤ 1)
    (hsize : Tendsto (fun n : ℕ => (w n : ℝ) / n) atTop (𝓝 0))
    (hQ : limsup (fun n => score n (w n) (p n)) atTop ≤ Q)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (hs : ∀ R : ℝ, 0 ≤ R → R < Q → ∃ W,
      SparseRate (fun n => lost (window n (w n))) (fun n => faultWeight fun _ => p n) W x R) :
    Tendsto (fun n => score n (w n) (p n)) atTop (𝓝 Q) ∧
    IsGreatest {R : ℝ | StabilizerAchievable (fun n => lost (window n (w n)))
      (fun n => faultWeight fun _ => p n) R} Q := by
  let f := fun n => score n (w n) (p n)
  have hu : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => score_le n _ (hp n) (hp' n))
  have hl : IsBoundedUnder (· ≥ ·) atTop f :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => score_nonneg _ _ _)
  have h₀ : 0 ≤ liminf f atTop := le_liminf_of_le hu.isCoboundedUnder_ge
    (Eventually.of_forall fun _ => score_nonneg _ _ _)
  have hc := capacity_score hw hp hp' hsize
  have he : liminf f atTop = Q := by
    refine le_antisymm ((liminf_le_limsup hu hl).trans hQ) (le_of_not_gt fun h => ?_)
    obtain ⟨R, hR, hR'⟩ := exists_between h
    obtain ⟨W, hW⟩ := hs R (h₀.trans hR.le) hR'
    exact hR.not_ge (hc.2 (hW.stabilizerAchievable
      (fun n => faultWeight_nonneg (fun _ => hp n) (fun _ => hp' n))
      (fun _ => sum_faultWeight _) hx))
  refine ⟨tendsto_of_le_liminf_of_limsup_le he.ge hQ hu hl, ?_⟩
  rw [← he]
  exact hc

end Varying

variable {w : ℕ} {p R : ℝ}

/-- The upper limit is convenient when using one good sample. The theorem
below proves that this is an ordinary limit. -/
noncomputable def stabilizerRate (w : ℕ) (p : ℝ) : ℝ :=
  limsup (fun n => score n w p) atTop

/-- The two boundary strips may be erased on every block, including the
final array. No convergence of the finite optimizers is assumed. -/
theorem sparse_buffered (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hR : 0 ≤ R) (h : R < stabilizerRate w p) :
    ∃ W, SparseRate (fun n => buffered n w) (fun _ => faultWeight fun _ => p)
      W (fun n => √n) R := by
  let δ := (stabilizerRate w p - R) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨r, hr, hrδ, hbudget⟩ := ample_samples (w := fun _ => w)
    (tendsto_const_div_atTop_nhds_zero_nat _) hδ
  have h' : R + 3 * δ < stabilizerRate w p := by unfold δ; linarith
  have hf : ∃ᶠ m : ℕ in atTop, R + 3 * δ < score m w p :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (fun _ => score_nonneg _ _ _)) h'
  obtain ⟨m, hs, ⟨hedge, herr⟩, hm⟩ :=
    (hf.and_eventually (hbudget.and (eventually_gt_atTop 0))).exists
  exact ⟨_, sparse_of_sample hw hp hp' hr hm hR hδ hrδ hedge herr hs.le⟩

/-- **Every interior stabilizer rate has bounded checks**, at all large
lengths and with distance and failure exponent at least c√n. -/
theorem sparse_below (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hR : 0 ≤ R) (h : R < stabilizerRate w p) :
    ∃ W, SparseRate (fun n => lost (window n w)) (fun _ => faultWeight fun _ => p)
      W (fun n => √n) R := by
  obtain ⟨W, hW⟩ := sparse_buffered hw hp hp' hR h
  exact ⟨W, hW.of_subset (fun _ => faultWeight_nonneg (fun _ => hp) (fun _ => hp'))
    (fun _ _ => subset_union_left)⟩

/-- **Fixed-width variational limit and stabilizer capacity.** The sparse
supremum reaches this same number by the interior-rate theorem. -/
theorem stabilizer_limit (hw : 0 < w) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Tendsto (fun n => score n w p) atTop (𝓝 (stabilizerRate w p)) ∧
    IsGreatest {R : ℝ | StabilizerAchievable (fun n => lost (window n w))
      (fun _ => faultWeight fun _ => p) R} (stabilizerRate w p) :=
  limit_from_sparse (w := fun _ => w) (p := fun _ => p)
    (Eventually.of_forall fun _ => hw) (fun _ => hp) (fun _ => hp')
    (tendsto_const_div_atTop_nhds_zero_nat _) le_rfl
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) (fun _ => sparse_below hw hp hp')

end HazardLoss.Line
