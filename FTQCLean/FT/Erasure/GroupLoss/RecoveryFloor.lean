/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.CommutationProfile
import FTQCLean.FT.Erasure.GroupLoss.ProjectedLoss

/-!
# A recovery correction for every erasure profile

The rank missing from the commutation code is paid for by the local rank
defects. The short-row inequality at weight two is exactly what is needed
to absorb this correction. The result only refers to the original check
weight, rank and group sizes.
-/

open Finset Module Submodule binomialExcess

namespace GroupLoss

variable {p : ℝ} {w : ℕ}

theorem recoveryGain_eq (hp : p ≤ 1 / 2) (w : ℕ) :
    recoveryGain p w = (1 - 2 * p) / (1 - p) +
      p / (1 - p) * ((1 - 2 * p) / (1 - p)) ^ (w - 1) := by
  have he : 1 - p / (1 - p) = (1 - 2 * p) / (1 - p) := by
    have : 0 < 1 - p := by linarith
    field_simp
    ring
  dsimp only [recoveryGain]
  rw [he, mul_sub, mul_one, ← sub_add, he]

theorem recoveryGain_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (w : ℕ) :
    0 ≤ recoveryGain p w := by
  have : 0 ≤ 1 - 2 * p := by linarith
  have : 0 < 1 - p := by linarith
  rw [recoveryGain_eq hp']
  positivity

theorem recoveryGain_strict (hp : 0 < p) (hp' : p < 1 / 2) (w : ℕ) :
    (1 - 2 * p) / (1 - p) < recoveryGain p w := by
  have : 0 < 1 - 2 * p := by linarith
  have : 0 < 1 - p := by linarith
  rw [recoveryGain_eq hp'.le]
  exact lt_add_of_pos_right _ (by positivity)

theorem recoveryGain_lt_one (hp : 0 < p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) :
    recoveryGain p w < 1 := by
  have h : 0 < p / (1 - p) := div_pos hp (by linarith)
  have h' : p / (1 - p) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have he := pow_lt_one₀ (sub_nonneg.2 h') (sub_lt_self 1 h) (by omega : w - 1 ≠ 0)
  exact sub_lt_self 1 (mul_pos h (sub_pos.2 he))

/-- Local recovery does not overcount the contribution available at two flags. -/
theorem recoveryGain_mul_sq_le (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w) :
    recoveryGain p w * (1 - p) ^ 2 ≤ 1 - 2 * p := by
  have hq : 0 < 1 - p := by linarith
  have h₀ : 0 ≤ (1 - 2 * p) / (1 - p) := div_nonneg (by linarith) hq.le
  have h₁ : (1 - 2 * p) / (1 - p) ≤ 1 := (div_le_one hq).2 (by linarith)
  have h := pow_le_pow_of_le_one h₀ h₁ (by omega : 1 ≤ w - 1)
  rw [pow_one] at h
  rw [recoveryGain_eq hp']
  refine le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (div_nonneg hp hq.le))) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp; ring)

private theorem absorb_hidden (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (a t : ℕ) {r m ν : ℝ} (hν : 0 ≤ ν) :
    recoveryGain p w * checkFloor p w a t (r + ν) m ≤
      recoveryGain p w * (checkFloor p w a t r m +
        p * slope t a ((1 - p) ^ (w - 1)) * (2 * ν)) + (1 - 2 * p) * ν := by
  have hp₁ : p ≤ 1 := by linarith
  have hz := (slope_mem (z := (1 - p) ^ (w - 1)) (pow_nonneg (sub_nonneg.2 hp₁) _)
    (pow_le_one₀ (sub_nonneg.2 hp₁) (sub_le_self _ hp)) t a).2
  have h := (mul_le_mul_of_nonneg_left (short_row_bonus hp hp₁ hw hz)
    (recoveryGain_nonneg hp hp' w)).trans (recoveryGain_mul_sq_le hp hp' hw)
  norm_num only [Nat.cast_ofNat] at h
  unfold checkFloor
  linarith only [mul_le_mul_of_nonneg_right h hν]

variable {ι β κ : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
  (b : ι → β) (S : StabCode ι)

/-- **Finite leakage inequality with local recovery.** An arbitrary generating
family suffices. The right side is the mean leakage if every single group is
correctable, and twice the mean leakage in complete generality. -/
theorem meanLogical_ge_recovery {M : κ → Pauli ι} (hM : S.IsGeneratedBy M)
    (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hw : 2 ≤ w)
    (hg : ∀ k, (blocks b (M k).toSymp).card ≤ w) {a : ℕ}
    (ha : ∀ j, 2 * (Fintype.preimage b {j}).card ≤ a) (t : ℕ) :
    2 * p * Fintype.card ι - S.rank +
      recoveryGain p w * checkFloor p w a t S.rank (Fintype.card β) ≤
        lossFactor b S * meanLogical b S (fun _ => p) := by
  classical
  obtain ⟨u, he, _⟩ := hM.exists_hat_basis
  let g (i : Fin S.rank) := (M (u i)).toSymp
  have hG (i) : (blocks b (g i)).card ≤ w := hg _
  have h₁ := meanLogical_ge_comm b S g he hG hp hp'
  have h₂ := meanPart_comm_ge b S g he hp (by linarith) hG ha t
  have hr : (finrank F2 (commCode b g S) : ℝ) + finrank F2 (hidden b S g) = S.rank := by
    exact_mod_cast commCode_rank b S g
  have h₃ := absorb_hidden hp hp' hw a t (r := finrank F2 (commCode b g S))
    (m := Fintype.card β) (Nat.cast_nonneg (finrank F2 (hidden b S g)))
  rw [hr] at h₃
  linarith only [h₁, h₃, mul_le_mul_of_nonneg_left h₂ (recoveryGain_nonneg hp hp' w)]

end GroupLoss
