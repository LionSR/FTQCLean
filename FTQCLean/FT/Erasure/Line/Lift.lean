/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Cells
import FTQCLean.FT.Erasure.Line.Robustness

/-!
# Uniform resource estimates after changing the cell size

A code certified at all large coarse lengths can be used at every
fine length exceeding a constant times the fine pulse width. The
distance and the failure exponent retain the square-root scale in
the number of pulse widths. Rounding costs less than one coarse row.
-/

open Filter Finset Real PatternLoss
open scoped Topology

namespace HazardLoss.Line

/-- A finite sparse code with a common distance and reliability constant.
Even the two end strips are declared erased. -/
def Supply (n w : ℕ) (p : ℝ) (W : ℕ) (c R : ℝ) : Prop :=
  ∃ S : StabCode (Fin n), S.HasBoundedChecks W W ∧ R * n ≤ S.numLogical ∧
    (∃ D : ℕ, c * √((n : ℝ) / w) ≤ D ∧ S.DistGE D) ∧
    erasureFailure (buffered n w) S (faultWeight fun _ => p) ≤ exp (-(c * √((n : ℝ) / w)))

variable {W W' n w d ℓ : ℕ} {p u c c' R T : ℝ}

theorem Supply.weaken (hs : Supply n w p W c R) (hW : W ≤ W') (hc : c' ≤ c)
    (hr : T ≤ R) : Supply n w p W' c' T := by
  obtain ⟨S, hw, hk, ⟨D, hl, hd⟩, he⟩ := hs
  have h := mul_le_mul_of_nonneg_right hc (sqrt_nonneg ((n : ℝ) / w))
  exact ⟨S, hw.mono hW hW, (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n)).trans hk,
    ⟨D, h.trans hl, hd⟩, he.trans (exp_le_exp.mpr (neg_le_neg h))⟩

/-- **Width-uniform lifting.** The check bound, constant c and length
threshold K are chosen before the fine width, trigger rate and cell size. -/
theorem supply_of_coarse (hd : 0 < d) (hu : u ≤ 1) (hr : 0 ≤ R) (hrt : R < T)
    (hs : SparseRate (fun m => buffered m d) (fun _ => faultWeight fun _ => u)
      W (fun m => √m) T) :
    ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n w ℓ : ℕ) (p : ℝ),
      0 < ℓ → ℓ ≤ w → w ≤ (d - 1) * ℓ + 1 → K * w ≤ n →
      0 ≤ p → p ≤ 1 → 1 - (1 - p) ^ ℓ ≤ u → Supply n w p (max W 1) c R := by
  obtain ⟨c, hc, hs⟩ := hs
  have hR : ∀ᶠ m : ℕ in atTop, R / (T - R) ≤ (m : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hs.and (hR.and (eventually_ge_atTop 1)))
  refine ⟨K, c / 2, by positivity, ?_⟩
  intro n w ℓ p hl hlw hspan hfit hp hp' hpu
  let m := n / ℓ
  have hkm : K ≤ m :=
    (Nat.le_div_iff_mul_le hl).mpr ((Nat.mul_le_mul_left K hlw).trans hfit)
  obtain ⟨⟨S, hW, hk, ⟨D, hD, hdist⟩, he⟩, hrate, hm⟩ := hK m hkm
  have hcells : Cells n w m d ℓ := ⟨Nat.div_mul_le_self _ _, hl, hd, hspan⟩
  obtain ⟨V, hv, hvk, hvd, hve⟩ := hcells.lift hp hp' hpu hu hW hdist
  have hnm : n < (m + 1) * ℓ := by rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hl
  have hmw : (n : ℝ) / w ≤ 2 * m := by
    rw [div_le_iff₀ (by exact_mod_cast hl.trans_le hlw : (0 : ℝ) < w)]
    exact_mod_cast hnm.le.trans (Nat.mul_le_mul (show m + 1 ≤ 2 * m by omega) hlw)
  have hsqrt : √((n : ℝ) / w) ≤ 2 * √m := by
    rw [sqrt_le_iff]
    refine ⟨by positivity, hmw.trans ?_⟩
    rw [mul_pow, sq_sqrt (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have hscale : c / 2 * √((n : ℝ) / w) ≤ c * √m := by
    linarith only [mul_le_mul_of_nonneg_left hsqrt hc.le]
  refine ⟨V, hv, ?_, ⟨D, hscale.trans hD, hvd⟩, hve.trans
    (he.trans (exp_le_exp.mpr (neg_le_neg hscale)))⟩
  have hrate' := (div_le_iff₀ (sub_pos.mpr hrt)).mp hrate
  rw [hvk, Nat.cast_mul, mul_comm (ℓ : ℝ)]
  calc
    _ ≤ R * ((m + (1 : ℝ)) * ℓ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hnm.le) hr
    _ = (R * (m + (1 : ℝ))) * ℓ := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hrate', hk]) (by positivity)

/-- One choice of code parameters for an entire region of widths,
trigger probabilities and requested rates. -/
def Uniform (P : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ W K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ (n w : ℕ) (p R : ℝ), 0 < w → 0 ≤ p → p ≤ 1 →
    K * w ≤ n → P w p R → Supply n w p W c R

namespace Uniform

variable {P Q : ℕ → ℝ → ℝ → Prop}

theorem subset (h : Uniform P)
    (hs : ∀ {w p R}, 0 < w → 0 ≤ p → p ≤ 1 → Q w p R → P w p R) : Uniform Q := by
  obtain ⟨W, K, c, hc, h⟩ := h
  exact ⟨W, K, c, hc, fun n w p R hw hp hp' hK hQ =>
    h n w p R hw hp hp' hK (hs hw hp hp' hQ)⟩

theorem union (hP : Uniform P) (hQ : Uniform Q) :
    Uniform fun w p R => P w p R ∨ Q w p R := by
  obtain ⟨W, K, c, hc, h⟩ := hP
  obtain ⟨W', K', c', hc', h'⟩ := hQ
  refine ⟨max W W', max K K', min c c', lt_min hc hc', ?_⟩
  intro n w p R hw hp hp' hn hPQ
  rcases hPQ with hP | hQ
  · have hk := (Nat.mul_le_mul_right w (le_max_left K K')).trans hn
    exact (h _ _ _ _ hw hp hp' hk hP).weaken (le_max_left _ _) (min_le_left _ _) le_rfl
  have hk := (Nat.mul_le_mul_right w (le_max_right K K')).trans hn
  exact (h' _ _ _ _ hw hp hp' hk hQ).weaken (le_max_right _ _) (min_le_right _ _) le_rfl

theorem finite {P : ℕ → ℕ → ℝ → ℝ → Prop} {N : ℕ}
    (h : ∀ i < N, Uniform (P i)) :
    Uniform fun w p R => ∃ i < N, P i w p R := by
  induction N with
  | zero => exact ⟨0, 0, 1, zero_lt_one, by simp⟩
  | succ N ih =>
    refine ((ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).union (h N (by omega))).subset ?_
    rintro w p R _ _ _ ⟨i, hi, hP⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h' | rfl
    · exact Or.inl ⟨i, h', hP⟩
    exact Or.inr hP

/-- A single reliable coarse process covers all widths for which there
exists a compatible choice of cell size. -/
theorem of_coarse (hd : 0 < d) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hR : 0 ≤ R) (h : R < stabilizerRate d u) :
    Uniform fun w p t => t ≤ R ∧
      ∃ ℓ : ℕ, 0 < ℓ ∧ ℓ ≤ w ∧ w ≤ (d - 1) * ℓ + 1 ∧ 1 - (1 - p) ^ ℓ ≤ u := by
  obtain ⟨T, ht, ht'⟩ := exists_between h
  obtain ⟨W, hs⟩ := sparse_buffered hd hu hu' (hR.trans ht.le) ht'
  obtain ⟨K, c, hc, hK⟩ := supply_of_coarse hd hu' hR ht hs
  refine ⟨max W 1, K, c, hc, ?_⟩
  rintro n w p t _ hp hp' hn ⟨hr, ℓ, hl, hlw, hspan, hpu⟩
  exact (hK _ _ _ _ hl hlw hspan hn hp hp' hpu).weaken le_rfl le_rfl hr

end Uniform

end HazardLoss.Line
