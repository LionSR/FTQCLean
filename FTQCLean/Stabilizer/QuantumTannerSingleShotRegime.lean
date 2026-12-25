/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerAsymptotic
import FTQCLean.Stabilizer.QuantumTannerSingleShotRounds

/-!
# Single-shot decoding of quantum Tanner codes in the linear-distance regime

This file combines the linear-distance regime of `QuantumTanner.distGE_linear` with repeated
rounds of single-shot decoding (`QuantumTanner.singleShot_rounds`). In the regime (`Δ = s⁸`
generators per side, `λ ≤ 2 s⁴`, local distance `d ≥ s⁸ / D`, robust and puncture-robust dual
tensor codes, `s ≥ 2¹⁵ D³`), add product expansion `ρ` and a small `α`. Then the accumulated
error stays equivalent to a word of weight at most `b` in every round, for every `b` that is a
small enough constant multiple of `|G|`, provided each round's syndrome noise and fresh data
errors satisfy `(1 + s⁸ K) |η t| + |f t| ≤ b` with `K = 96 / (ε ρ α) + 128 D / ε`.

## Main results

* `QuantumTanner.singleShot_rounds_regime`.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **Single-shot decoding of quantum Tanner codes in the linear-distance regime.** -/
theorem singleShot_rounds_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
    (hs : 32768 * D ^ 3 ≤ s) (hd : s ^ 8 ≤ D * d) (hΔA : A.card = s ^ 8) (hΔB : B.card = s ^ 8)
    (hlam : 0 ≤ lam) (hlamS : lam ≤ 2 * s ^ 4)
    (hA : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, leftOp A v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lam ^ 2 * ∑ g, v g ^ 2)
    (hdA : ∀ a ∈ CA, a ≠ 0 → d ≤ hammingNorm a) (hdB : ∀ b ∈ CB, b ≠ 0 → d ≤ hammingNorm b)
    (hdA' : ∀ a ∈ CA.dual, a ≠ 0 → d ≤ hammingNorm a)
    (hdB' : ∀ b ∈ CB.dual, b ≠ 0 → d ≤ hammingNorm b)
    (hrob : IsRobust CA CB d d (s ^ 10)) (hrob' : IsRobust CA.dual CB.dual d d (s ^ 10))
    (hpunct : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.puncture A') (CB.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hpunct' : ∀ (A' : Finset A) (B' : Finset B), A'ᶜ.card + B'ᶜ.card ≤ s ^ 7 →
      IsRobust (CA.dual.puncture A') (CB.dual.puncture B') (d - s ^ 7) (d - s ^ 7) (s ^ 11))
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α) (hpe : IsProductExpanding CA CB ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA CB)
    (hreach : ∀ t, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ) (Lines.zero CA CB) (Lf t))
    (hfinal : ∀ t L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t, x (t + 1) = x t + output CA CB (noisySyn CA CB (x t) (η t)) (Lf t) + f t)
    {b : ℝ} (hx0 : (hammingNorm (x 0) : ℝ) ≤ b)
    (hb : ∀ t, (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * noiseWt (η t) +
      hammingNorm (f t) ≤ b)
    (hn1 : ∀ t, 8 * ((4 * b + 2 * noiseWt (η t)) / (ρ * (s ^ 8 : ℕ)) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : ∀ t, 8 * D * ((4 * b + 2 * noiseWt (η t)) / (ρ * (s ^ 8 : ℕ)) +
        (2 * b + noiseWt (η t)) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * Fintype.card G)
    (hX : ∀ t, 2 * b + noiseWt (η t) + 2 * (2 * b + noiseWt (η t)) / ((1 - ε) * ρ) +
        (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * noiseWt (η t) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    ∀ t, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  -- the distance
  have hdist := (CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct')).1
  have hdist' : ∀ x ∈ (code CA CB).C_Z.dual,
      (hammingNorm x : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      x ∈ (code CA CB).C_X := fun x hx hlt => hdist x hx (by exact_mod_cast hlt)
  -- the spectral bound `λ² ≤ 4 Δ`
  have hl2 : lam ^ 2 ≤ 4 * ((s ^ 8 : ℕ) : ℝ) := by
    push_cast
    have : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    linarith [show (2 * (s : ℝ) ^ 4) ^ 2 = 4 * (s : ℝ) ^ 8 by ring]
  -- the relative distance `1 / D`
  have hδd : 1 / (D : ℝ) * ((s ^ 8 : ℕ) : ℝ) ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((s ^ 8 : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith
  have hK : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  refine singleShot_rounds (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα (by positivity) hpe hΔA hΔB
    (pow_pos hs0 8) hδd hdA hdB (by norm_num) hlam hlam hl2 hl2 hA hB ?_ ?_ ?_ hdist' x η f Lf
    hreach hfinal hx hx0 (fun t => by rw [hK]; exact hb t) hn1 (fun t => ?_)
    (fun t => by rw [hK]; exact hX t)
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · have := hn2 t
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

end QuantumTanner
