/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.CayleyBilinear
import FTQCLean.ForMathlib.GroupTheory.FixedDegreeCayley
import FTQCLean.Stabilizer.Expander.QuantumTanner.Stall

/-!
# Weighted mixing for the line decomposition of a quantum Tanner code

A new argument using the line decomposition of Leverrier and Zémor.
At a vertex the weight of the opposite column word is at most the sum
of the numbers of nonzero columns at the row neighbours. The transpose
holds for rows. Weight these two estimates by the number of lines at
the original vertex. The spectral error now involves the same quadratic
quantity as local product expansion. This allows a fixed singular value
ratio, independent of the degree. No square-graph estimate is needed.
-/

open Finset LinearCode CayleyFamily

namespace QuantumTanner

open SingleShot (ov)

variable {G : Type*} [Group G] [Fintype G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}
variable {Δ : ℕ} {c ρ ε α : ℝ}

/-- Equal positive degree and singular value ratio at most `c` on both sides.
The sets may coincide. Neither has to be inverse closed. -/
structure RatioBound (A B : Finset G) (Δ : ℕ) (c : ℝ) : Prop where
  degreeA : A.card = Δ
  degreeB : B.card = Δ
  degree_pos : 0 < Δ
  pos : 0 < c
  left : LeftSpectralBound (fun a : A => a.val) ((c * Δ) ^ 2)
  right : SpectralBound (fun b : B => b.val) ((c * Δ) ^ 2)

namespace RatioBound

variable (H : RatioBound A B Δ c) (τ : Bool × Bool)

include H in
theorem row (f g : G → ℝ) :
    ∑ x, f x * (∑ a : A, g (rowNbr τ x a)) ≤
      Δ * (∑ x, f x) * (∑ x, g x) / Fintype.card G +
        c * Δ / 2 * ((∑ x, f x ^ 2) + ∑ x, g x ^ 2) := by
  have hd : 0 < c * (Δ : ℝ) := mul_pos H.pos (by exact_mod_cast H.degree_pos)
  rw [← show Fintype.card A = Δ by simp [H.degreeA]] at hd ⊢
  apply bilinear_le _ hd
  rw [show Fintype.card A = Δ by simp [H.degreeA]]
  rcases τ with ⟨_ | _, j⟩
  · exact H.left
  · exact (leftSpectralBound_iff.mp H.left).toLeft (sq_nonneg _)

include H in
theorem col (f g : G → ℝ) :
    ∑ x, f x * (∑ b : B, g (colNbr τ x b)) ≤
      Δ * (∑ x, f x) * (∑ x, g x) / Fintype.card G +
        c * Δ / 2 * ((∑ x, f x ^ 2) + ∑ x, g x ^ 2) := by
  have hd : 0 < c * (Δ : ℝ) := mul_pos H.pos (by exact_mod_cast H.degree_pos)
  rw [← show Fintype.card B = Δ by simp [H.degreeB]] at hd ⊢
  apply bilinear_le _ hd
  rw [show Fintype.card B = Δ by simp [H.degreeB]]
  rcases τ with ⟨i, _ | _⟩
  · exact H.right
  · exact H.right.inverse (sq_nonneg _)

end RatioBound

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W)

noncomputable def cols (τ : Bool × Bool) (x : G) : ℝ := #(colSupp (D.cl τ x))
noncomputable def rows (τ : Bool × Bool) (x : G) : ℝ := #(rowSupp (D.rl τ x))
noncomputable def load (τ : Bool × Bool) (x : G) : ℝ := D.lnorm τ x
noncomputable def energy (τ : Bool × Bool) : ℝ := ∑ x, D.load τ x ^ 2
noncomputable def mass (τ : Bool × Bool) : ℝ := ∑ x, D.load τ x

omit [Fintype G] in
theorem load_eq (τ : Bool × Bool) (x : G) : D.load τ x = D.cols τ x + D.rows τ x := by
  simp only [load, lnorm, Nat.cast_add, cols, rows]

omit [Fintype G] in
/-- Across a row count the neighbouring columns, across a column the
neighbouring rows. In particular a neighbour with many active lines
contributes proportionally to that number. -/
theorem oth_le_neighbours (τ : Bool × Bool) (x : G) :
    (hammingNorm (D.oth τ x) : ℝ) ≤
      (∑ a : A, D.cols (flip1 τ) (rowNbr τ x a)) +
        ∑ b : B, D.rows (flip2 τ) (colNbr τ x b) := by
  rw [oth, vw_add]
  unfold cols rows
  norm_cast
  refine (_root_.hammingNorm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
  · rw [hammingNorm_eq_sum_rows]
    refine sum_le_sum fun a _ => ?_
    rw [row_vw]
    refine card_le_card fun b hb => ?_
    by_contra h
    exact (mem_filter.mp hb).2 (eq_zero_of_not_mem_colSupp h a)
  · rw [hammingNorm_eq_sum_cols]
    refine sum_le_sum fun b _ => ?_
    rw [col_vw]
    refine card_le_card fun a ha => ?_
    by_contra h
    exact (mem_filter.mp ha).2 (eq_zero_of_not_mem_rowSupp h b)

theorem mass_eq (τ : Bool × Bool) :
    D.mass τ = colCnt τ.1 (D.C τ.1) + (rowCnt τ.2 (D.R τ.2) : ℝ) := by
  unfold mass load
  rw [← Nat.cast_sum, sum_lnorm, Nat.cast_add]

theorem mass_add_diag (τ : Bool × Bool) : D.mass τ + D.mass (diag τ) = D.norm := by
  rw [mass_eq, mass_eq]
  rcases τ with ⟨_ | _, _ | _⟩ <;>
    (simp only [diag, Bool.not_true, Bool.not_false, norm, Nat.cast_add]; ring)

theorem sum_cols_rows (τ : Bool × Bool) :
    (∑ x, D.cols (flip1 τ) x) + (∑ x, D.rows (flip2 τ) x) = D.mass (diag τ) := by
  rw [mass_eq]
  unfold cols rows cl rl
  rw [← Nat.cast_sum, ← Nat.cast_sum, colCnt_eq (diag τ).1 τ.2, rowCnt_eq τ.1 (diag τ).2]
  rfl

theorem mass_le_energy (τ : Bool × Bool) : D.mass τ ≤ D.energy τ := by
  refine sum_le_sum fun x _ => ?_
  unfold load
  exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) (D.lnorm τ x))

theorem sum_sq_le_energy (τ : Bool × Bool) :
    (∑ x, D.cols τ x ^ 2) + (∑ x, D.rows τ x ^ 2) ≤ D.energy τ := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [load_eq]
  have h : 0 ≤ D.cols τ x * D.rows τ x := by unfold cols rows; positivity
  nlinarith

/-- The weighted energy inequality at one type. The additive noise term
counts squares and has no factor depending on the degree. -/
theorem energy_le (H : RatioBound A B Δ c) (τ : Bool × Bool)
    (hw : ∀ x, α * Δ * D.load τ x ≤
      (hammingNorm (D.oth τ x) : ℝ) + hammingNorm (vw τ x N)) :
    α * D.energy τ ≤ D.mass τ * D.mass (diag τ) / Fintype.card G +
      c / 2 * (2 * D.energy τ + (∑ x, D.cols (flip1 τ) x ^ 2) +
        ∑ x, D.rows (flip2 τ) x ^ 2) + 2 * hammingNorm N := by
  have hd : 0 < (Δ : ℝ) := by exact_mod_cast H.degree_pos
  have hu (x : G) : D.load τ x ≤ 2 * Δ := by
    have ha : #(colSupp (D.cl τ x)) ≤ Δ :=
      (card_le_univ _).trans_eq (by simp [H.degreeB])
    have hb : #(rowSupp (D.rl τ x)) ≤ Δ :=
      (card_le_univ _).trans_eq (by simp [H.degreeA])
    unfold load lnorm
    exact_mod_cast (show #(colSupp (D.cl τ x)) + #(rowSupp (D.rl τ x)) ≤ 2 * Δ by omega)
  have hn : (∑ x, (hammingNorm (vw τ x N) : ℝ)) = hammingNorm N := by
    rw [← Nat.cast_sum]
    exact_mod_cast sum_univ_hammingNorm_view (isChart_chart τ) N
  apply le_of_mul_le_mul_left _ hd
  calc
    (Δ : ℝ) * (α * D.energy τ) = ∑ x, D.load τ x * (α * Δ * D.load τ x) := by
      rw [energy, mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ x, (D.load τ x * (∑ a : A, D.cols (flip1 τ) (rowNbr τ x a)) +
        D.load τ x * (∑ b : B, D.rows (flip2 τ) (colNbr τ x b)) +
        2 * Δ * (hammingNorm (vw τ x N) : ℝ)) := by
      refine sum_le_sum fun x _ => ?_
      have h := mul_le_mul_of_nonneg_left
        ((hw x).trans (add_le_add_left (D.oth_le_neighbours τ x) _))
        (show 0 ≤ D.load τ x from Nat.cast_nonneg _)
      rw [mul_add, mul_add] at h
      exact h.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (hu x) (Nat.cast_nonneg _)) _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hn]
      refine (add_le_add_left (add_le_add (H.row τ (D.load τ) (D.cols (flip1 τ)))
        (H.col τ (D.load τ) (D.rows (flip2 τ)))) _).trans_eq ?_
      rw [← D.sum_cols_rows]
      unfold mass energy
      ring

/-- Pair opposite types. The two numbers of lines sum to `D.norm`.
The product of the two numbers is largest at an even split. -/
theorem pair_energy_le (H : RatioBound A B Δ c) (τ : Bool × Bool)
    (hw : ∀ σ x, α * Δ * D.load σ x ≤
      (hammingNorm (D.oth σ x) : ℝ) + hammingNorm (vw σ x N)) :
    α * (D.energy τ + D.energy (diag τ)) ≤
      (D.norm : ℝ) ^ 2 / (2 * Fintype.card G) +
      c / 2 * (2 * (D.energy τ + D.energy (diag τ)) +
        (D.energy (flip1 τ) + D.energy (flip2 τ))) + 4 * hammingNorm N := by
  have h1 := D.energy_le H τ (hw τ)
  have h2 := D.energy_le H (diag τ) (hw _)
  rw [show diag (diag τ) = τ by simp [diag], show flip1 (diag τ) = flip2 τ by
    simp [diag, flip1, flip2], show flip2 (diag τ) = flip1 τ by simp [diag, flip1, flip2]] at h2
  have hm : D.mass τ * D.mass (diag τ) / Fintype.card G +
      D.mass (diag τ) * D.mass τ / Fintype.card G ≤ (D.norm : ℝ) ^ 2 / (2 * Fintype.card G) := by
    rw [← D.mass_add_diag τ, ← add_div, ← div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith [sq_nonneg (D.mass τ - D.mass (diag τ))]
  have hs := mul_le_mul_of_nonneg_left
    (add_le_add (D.sum_sq_le_energy (flip1 τ)) (D.sum_sq_le_energy (flip2 τ))) H.pos.le
  linarith only [h1, h2, hm, hs]

/-- **Weighted mixing bound for four types.** It is enough to make `3 c / 2`
smaller than the local gain `α`. -/
theorem norm_inequality (H : RatioBound A B Δ c)
    (hw : ∀ τ x, α * Δ * D.load τ x ≤
      (hammingNorm (D.oth τ x) : ℝ) + hammingNorm (vw τ x N)) :
    (2 * α - 3 * c - (D.norm : ℝ) / Fintype.card G) * D.norm ≤ 8 * hammingNorm N := by
  by_cases h : 2 * α - 3 * c ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h.trans (by positivity)))
      (Nat.cast_nonneg _)).trans (by positivity)
  have hl (τ : Bool × Bool) : (D.norm : ℝ) ≤ D.energy τ + D.energy (diag τ) :=
    (D.mass_add_diag τ).symm.le.trans (add_le_add (D.mass_le_energy _) (D.mass_le_energy _))
  have h1 := D.pair_energy_le H (false, false) hw
  have h2 := D.pair_energy_le H (true, false) hw
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (hl (false, false)) (hl (true, false)))
    (le_of_not_ge h)
  simp only [diag, flip1, flip2, Bool.not_false, Bool.not_true] at h1 h2 h3
  rw [sub_mul, div_mul_eq_mul_div, ← sq, div_eq_mul_inv]
  rw [div_eq_mul_inv, mul_inv] at h1 h2
  linarith only [h1, h2, h3]

/-- A locally minimal relation with a nonzero line has line count at
least `(2ρ - 3c)|G|`. -/
theorem relation_bound (D : Decomp CA CB 0) (H : RatioBound A B Δ c)
    (hD : D.IsLocMin) (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hne : D.norm ≠ 0) : (2 * ρ - 3 * c) * Fintype.card G ≤ D.norm := by
  have h : (2 * ρ - 3 * c - (D.norm : ℝ) / Fintype.card G) * D.norm ≤ 0 := by
    have h : hammingNorm (0 : Sq A B → F2) = 0 := hammingNorm_zero
    rw [← show 8 * (hammingNorm (0 : Sq A B → F2) : ℝ) = 0 by simp [h]]
    refine D.norm_inequality H fun τ x => ?_
    have he : D.own τ x = D.oth τ x := by
      have hw := (D.vw_eq τ x).symm
      rw [vw_zero] at hw
      rw [← zero_add (D.oth τ x), ← hw, add_assoc, F2.vec_add_self, add_zero]
    rw [← he, vw_zero, hammingNorm_zero, Nat.cast_zero, add_zero]
    exact D.mul_lnorm_le hD hρ hpe H.degreeA H.degreeB τ x
  have ht : 0 < (D.norm : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  have hg : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (le_div_iff₀ hg).mp (sub_nonpos.mp (nonpos_of_mul_nonpos_left h ht))

/-- **Noisy stall bound.** The noisy contribution is linear in the
weight of the perturbation. The spectral ratio can stay fixed as the
degree is chosen, with no lower bound on the local minimum distances. -/
theorem norm_of_stalled [DecidableEq G] (H : RatioBound A B Δ c)
    (hD : D.IsLocMin) (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hε : 0 ≤ ε) (hs : Stalled CA CB (W + N) ε) :
    (ε * ρ - 3 * c - (D.norm : ℝ) / Fintype.card G) * D.norm ≤ 8 * hammingNorm N := by
  rw [← show 2 * (ε * ρ / 2) = ε * ρ by ring]
  refine D.norm_inequality H fun τ x => ?_
  by_cases h0 : D.own τ x = 0
  · rw [load, D.lnorm_eq_zero_of_own hD h0, Nat.cast_zero, mul_zero]
    positivity
  have hs' := D.stall_ov (r := 0) hs (D.own_mem τ x) h0 fun _ _ => by rw [add_zero]
  have hr : ov (D.own τ x) 0 = 0 :=
    Nat.le_zero.mp ((SingleShot.ov_le_hammingNorm_right _ _).trans_eq hammingNorm_zero)
  rw [hr, Nat.cast_zero, zero_add] at hs'
  have hu := mul_le_mul_of_nonneg_left (D.mul_lnorm_le hD hρ hpe H.degreeA H.degreeB τ x) hε
  have ht : (ov (D.own τ x) (D.oth τ x) : ℝ) + ov (D.own τ x) (vw τ x N) ≤
      (hammingNorm (D.oth τ x) : ℝ) + hammingNorm (vw τ x N) := by
    exact_mod_cast Nat.add_le_add (SingleShot.ov_le_hammingNorm_right _ _)
        (SingleShot.ov_le_hammingNorm_right _ _)
  unfold load
  linarith only [hu, hs', ht]

theorem norm_zero_of_stalled [DecidableEq G] (H : RatioBound A B Δ c)
    (hD : D.IsLocMin) (hρ : 0 ≤ ρ) (hpe : IsProductExpanding CA CB ρ)
    (hε : 0 ≤ ε) (hs : Stalled CA CB W ε)
    (hm : (D.norm : ℝ) < (ε * ρ - 3 * c) * Fintype.card G) : D.norm = 0 := by
  have h := D.norm_of_stalled (N := 0) H hD hρ hpe hε (by simpa)
  rw [hammingNorm_zero, Nat.cast_zero, mul_zero] at h
  have hg : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have ht := sub_pos.mpr ((div_lt_iff₀ hg).mpr hm)
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast nonpos_of_mul_nonpos_right h ht)

end Decomp

end QuantumTanner
