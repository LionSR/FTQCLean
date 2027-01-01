/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.QuantumTanner.Stall

/-!
# The stalled decoder with noise

Theorem 12 of Leverrier–Zémor, with noise: the decoder is stalled on `W + N`, where `W` has a
line decomposition of small norm and `N` is arbitrary. Then the minimum norm of a decomposition
of `W` is `O(|N|)`. This is the step behind single-shot decoding: noisy syndromes produce a noisy
mismatch, and the decoder stops with a residual mismatch whose line part is controlled by the
noise.

The counting is `QuantumTanner.Decomp.mul_card_act_le_of_stalled`. The noise enters it only
through the number of **noisy vertices**, whose view of `N` has weight above `w` (at most
`|N| / w` per type), and of **noisy columns and rows**, meeting `N` in more than `κ` places (at
most `|N| / κ` per type).

## Main results

* `QuantumTanner.Decomp.norm_le_of_stalled_noisy`: the noisy Theorem 12.
* `QuantumTanner.Decomp.norm_le_of_stalled_noisy_large_degree`: for large degree the residual
  norm is at most `(96 / (ε ρ α) + 128 / (ε δ)) |N|`.
-/

open Finset LinearCode

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W) {ε ρ α : ℝ} {Δ : ℕ}

omit [DecidableEq G] in
/-- A minimum-norm decomposition has at most `2 Δ` lines at each active vertex of types `00` and
`11`, and none elsewhere. -/
theorem norm_le_card_act (hD : D.IsLocMin) (hA : A.card = Δ) (hB : B.card = Δ) :
    D.norm ≤ 2 * Δ * (#(D.act (false, false)) + #(D.act (true, true))) := by
  have hl : ∀ τ, ∑ h, D.lnorm τ h ≤ 2 * Δ * #(D.act τ) := fun τ => by
    calc ∑ h, D.lnorm τ h = ∑ h ∈ D.act τ, D.lnorm τ h :=
          (Finset.sum_subset (Finset.subset_univ _) fun h _ hh =>
            D.lnorm_eq_zero_of_own hD (by simpa [act] using hh)).symm
      _ ≤ ∑ _h ∈ D.act τ, 2 * Δ := Finset.sum_le_sum fun h _ => by
          have hc : #(colSupp (D.cl τ h)) ≤ Δ := by
            calc _ ≤ Fintype.card B := Finset.card_le_univ _
              _ = Δ := by rw [Fintype.card_coe, hB]
          have hr : #(rowSupp (D.rl τ h)) ≤ Δ := by
            calc _ ≤ Fintype.card A := Finset.card_le_univ _
              _ = Δ := by rw [Fintype.card_coe, hA]
          simp only [lnorm]
          omega
      _ = 2 * Δ * #(D.act τ) := by rw [Finset.sum_const, smul_eq_mul]; ring
  have h0 := hl (false, false)
  have h1 := hl (true, true)
  rw [D.sum_lnorm] at h0 h1
  simp only [norm]
  dsimp only at h0 h1
  nlinarith

variable {lamA lamB : ℝ}

/-- **Leverrier–Zémor, Theorem 12, with noise, in norm form**: the minimum norm of a decomposition
of `W` is at most `4 Δ C |N| / (w² m² - K)`. Here `w = ε ρ α Δ² / 4` bounds the heavy and the noisy
vertices, `κ` the noisy columns and rows, and `m ≤ ε d / 2 - α Δ - κ`. -/
theorem norm_le_of_stalled_noisy (hD : D.IsLocMin) (hs : Stalled CA CB (W + N) ε)
    (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ)
    (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ} (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {κ m : ℝ} (hκ : 0 < κ) (hm0 : 0 ≤ m) (hm : m ≤ ε * d / 2 - α * Δ - κ)
    (hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 4)
    (hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m) :
    ((ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2)) * D.norm ≤
      4 * Δ * (((1 + 2 * Δ) * (ε * ρ * α * Δ ^ 2 / 4) * m ^ 2 +
        2 * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * m ^ 2 / κ) * hammingNorm N) := by
  obtain ⟨w, hw⟩ : ∃ w, w = ε * ρ * α * Δ ^ 2 / 4 := ⟨_, rfl⟩
  have hwp : 0 < w := by rw [hw]; positivity
  rw [← hw] at hNw ⊢
  set K := w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
    4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)
  set R := ((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * hammingNorm N with hRdef
  have h : ∀ σ, K * #(D.act σ) ≤ R := fun σ =>
    (D.mul_card_act_le_of_stalled hD hs hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB hspA hspB hwp
      (by rw [hw]; linarith) hm0 hm
      (fun σ => (le_div_iff₀' hwp).2 (card_noisyV_le N w σ))
      (fun σ => (le_div_iff₀' hκ).2 (card_noisyCol_le N κ σ))
      (fun σ => (le_div_iff₀' hκ).2 (card_noisyRow_le N κ σ)) hNw hNm σ).trans_eq
      (by rw [hRdef]; field_simp)
  have h0 := h (false, false)
  have h1 := h (true, true)
  have hn : (D.norm : ℝ) ≤ 2 * Δ * (#(D.act (false, false)) + #(D.act (true, true))) := by
    exact_mod_cast D.norm_le_card_act hD hA hB
  have hR : 0 ≤ R := by positivity
  by_cases hK : 0 ≤ K
  · calc K * D.norm ≤ K * (2 * Δ * (#(D.act (false, false)) + #(D.act (true, true)))) :=
          mul_le_mul_of_nonneg_left hn hK
      _ = 2 * Δ * (K * #(D.act (false, false)) + K * #(D.act (true, true))) := by ring
      _ ≤ 2 * Δ * (R + R) := by gcongr
      _ = 4 * Δ * R := by ring
  · push Not at hK
    have : K * D.norm ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK.le (Nat.cast_nonneg _)
    have : 0 ≤ 4 * Δ * R := by positivity
    linarith

end Decomp

/-! ### Explicit constants for large degree -/

/-- The mixing condition of the noisy Theorem 12 for large degree, with a factor-two gap. -/
theorem gap_of_large_degree {ε ρ α δ L lamA lamB : ℝ} {Δ : ℕ} (hε : 0 < ε) (hρ : 0 < ρ)
    (hα : 0 < α) (hδ : 0 < δ) (hΔ : 0 < Δ) (hL : 0 ≤ L) (hlA : lamA ^ 2 ≤ L * Δ)
    (hlB : lamB ^ 2 ≤ L * Δ) (hαL : 512 * L * α ≤ (ε * δ) ^ 2)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ) :
    4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * (ε * δ * Δ / 4) ^ 2 +
        4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * (ε * ρ * α * Δ ^ 2 / 4) ^ 2 ≤
      (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * (ε * δ * Δ / 4) ^ 2 / 2 := by
  have h1 := sq_term_le hΔ hL hlA hlB
  have h2 := line_term_le (Δ := Δ) hα hlA hlB hαL
  have h3 : 12 * L ^ 2 * Δ ^ 3 ≤ (ε * ρ * α * Δ ^ 2 / 4) ^ 2 / 4 := by
    linear_combination (Δ ^ 3 / 64 : ℝ) * hbig
  linear_combination (ε * δ * Δ / 4) ^ 2 * (h1.trans h3) + (ε * ρ * α * Δ ^ 2 / 4) ^ 2 * h2

namespace Decomp

variable {W N : Sq A B → F2} (D : Decomp CA CB W) {ε ρ α : ℝ} {Δ : ℕ}

/-- **Single-shot form of Theorem 12.** For large degree, if the decoder is stalled on `W + N` and
the minimum norm of a decomposition of `W` is below a constant fraction of `|G|`, then it is at
most `(96 / (ε ρ α) + 128 / (ε δ)) |N|`, independently of the degree. -/
theorem norm_le_of_stalled_noisy_large_degree {δ L lamA lamB : ℝ} (hD : D.IsLocMin)
    (hs : Stalled CA CB (W + N) ε) (hε : 0 < ε) (hρ : 0 < ρ) (hα : 0 < α) (hδ : 0 < δ)
    (hpe : IsProductExpanding CA CB ρ) (hA : A.card = Δ) (hB : B.card = Δ) (hΔ : 0 < Δ) {d : ℕ}
    (hδd : δ * Δ ≤ d) (hdA : ∀ x ∈ CA, x ≠ 0 → d ≤ hammingNorm x)
    (hdB : ∀ x ∈ CB, x ≠ 0 → d ≤ hammingNorm x) (hL : 0 ≤ L) (hlamA : 0 ≤ lamA)
    (hlamB : 0 ≤ lamB) (hlA : lamA ^ 2 ≤ L * Δ) (hlB : lamB ^ 2 ≤ L * Δ)
    (hspA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hspB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    (hαL : 512 * L * α ≤ (ε * δ) ^ 2) (hαδ : 8 * α ≤ ε * δ)
    (hbig : 768 * L ^ 2 ≤ (ε * ρ * α) ^ 2 * Δ)
    (hn1 : 8 * D.norm ≤ ε * ρ * α * Fintype.card G) (hn2 : 8 * D.norm ≤ ε * δ * Fintype.card G) :
    (D.norm : ℝ) ≤ (96 / (ε * ρ * α) + 128 / (ε * δ)) * hammingNorm N := by
  have hΔr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = ε * ρ * α * Δ ^ 2 / 4 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ε * δ * Δ / 4 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ε * δ * Δ / 8 := ⟨_, rfl⟩
  have hwp : 0 < w := by rw [hw]; positivity
  have hmp : 0 < m := by rw [hm]; positivity
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hmd : m ≤ ε * d / 2 - α * Δ - κ := by
    have h1 : ε * (δ * Δ) ≤ ε * d := mul_le_mul_of_nonneg_left hδd hε.le
    have h2 : 8 * α * Δ ≤ ε * δ * Δ := mul_le_mul_of_nonneg_right hαδ hΔ0.le
    rw [hm, hκ]
    nlinarith
  have hNw : 2 * (Δ ^ 2 / Fintype.card G) * D.norm ≤ ε * ρ * α * Δ ^ 2 / 4 := by
    rw [show 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * D.norm =
      Δ ^ 2 * (8 * D.norm) / (4 * Fintype.card G) by ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ Δ ^ 2)]
  have hNm : 2 * (Δ / Fintype.card G) * D.norm ≤ m := by
    rw [hm, show 2 * ((Δ : ℝ) / Fintype.card G) * D.norm =
      Δ * (8 * D.norm) / (4 * Fintype.card G) by ring, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn2 hΔ0.le]
  have hmain := D.norm_le_of_stalled_noisy hD hs hε hρ hα hpe hA hB hΔ hdA hdB hlamA hlamB hspA
    hspB hκp hmp.le hmd hNw hNm
  have hgap := gap_of_large_degree hε hρ hα hδ hΔ hL hlA hlB hαL hbig
  rw [← hw] at hmain hgap
  rw [← hm] at hgap
  set n := (hammingNorm N : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ D.norm := Nat.cast_nonneg _
  have hP : 0 < w ^ 2 * m ^ 2 / 2 := by positivity
  -- the coefficient of `|N|`
  have r1 : w ^ 2 * m ^ 2 / 2 * (96 / (ε * ρ * α)) = 12 * Δ ^ 2 * (w * m ^ 2) := by
    rw [hw]; field_simp; ring
  have r2 : w ^ 2 * m ^ 2 / 2 * (128 / (ε * δ)) = 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) := by
    rw [hκ, hm]; field_simp; ring
  have r3 : 4 * (Δ : ℝ) * (1 + 2 * Δ) ≤ 12 * Δ ^ 2 := by nlinarith
  have hwm : 0 ≤ w * m ^ 2 * n := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  calc w ^ 2 * m ^ 2 / 2 * D.norm
      ≤ (w ^ 2 * m ^ 2 - (4 * (lamA * lamB) ^ 2 * (1 + 2 * Δ) * m ^ 2 +
          4 * α * Δ * (lamA ^ 2 + lamB ^ 2) * w ^ 2)) * D.norm :=
        mul_le_mul_of_nonneg_right (by linarith) hX0
    _ ≤ 4 * Δ * (((1 + 2 * Δ) * w * m ^ 2 + 2 * w ^ 2 * m ^ 2 / κ) * n) := hmain
    _ = 4 * Δ * (1 + 2 * Δ) * (w * m ^ 2 * n) + 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) * n := by ring
    _ ≤ 12 * Δ ^ 2 * (w * m ^ 2 * n) + 4 * Δ * (2 * w ^ 2 * m ^ 2 / κ) * n := by gcongr
    _ = w ^ 2 * m ^ 2 / 2 * ((96 / (ε * ρ * α) + 128 / (ε * δ)) * n) := by
        linear_combination (-n) * r1 + (-n) * r2

end Decomp

end QuantumTanner
