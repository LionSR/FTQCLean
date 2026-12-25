/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerAsymptotic
import FTQCLean.Stabilizer.QuantumTannerDecoderRadius

/-!
# Quantum Tanner codes are decodable up to a linear radius

This file combines the linear-distance regime of `QuantumTanner.distGE_linear` with the
decoding radius of `QuantumTanner.decoder_correct_of_large_degree`. In the regime (`Δ = s⁸`
generators per side, `λ ≤ 2 s⁴`, local distance `d ≥ s⁸ / D`, robust and puncture-robust dual
tensor codes, `s ≥ 2¹⁵ D³`), add product expansion `ρ` of the local codes and a small `α`.
Then the sequential decoder corrects every error of weight up to a constant times `|G|`, that
is, a constant fraction of the `n = s¹⁶ |G|` qubits.

The distance theorem gives `X`-distance above `W = s² |G| / (4 D)`: every word of `C_Z^⊥` of
weight at most `W` lies in `C_X`. This is the last hypothesis of the decoder theorem.

## Main results

* `QuantumTanner.decoder_correct_regime`.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **Quantum Tanner codes with product-expanding local codes are decodable up to a linear
radius.** In the regime of `distGE_linear`, with product expansion `ρ` and `α` small
(`2048 α ≤ (ε / D)²`, `4 α ≤ ε / D`, `1024 < (ε ρ α)² s⁸`), the sequential decoder stops on the
local syndromes of every error `e` with

* `32 |e| ≤ ε (1 - ε) ρ² α s⁸ |G|`,
* `64 D |e| ≤ ε (1 - ε) ρ s⁸ |G|`,
* `(2 + 8 / ((1 - ε) ρ)) |e| < s² |G| / (4 D) + 1`,

and at every state where it stops, its output `ê` has `e + ê ∈ C_X`. -/
theorem decoder_correct_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 4 * α ≤ ε / D)
    (hbig : 1024 < (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (e : Sq A B → F2)
    (he1 : 32 * hammingNorm e ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (he2 : 64 * D * hammingNorm e ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    (∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB e)) ε ρ L L') →
      e + output CA CB (locSyn CA CB e) L ∈ (code CA CB).C_X := by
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
  refine decoder_correct_of_large_degree (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα
    (by positivity) hpe hΔA hΔB (pow_pos hs0 8) hδd hdA hdB (by norm_num) hlam hlam hl2 hl2 hA
    hB ?_ ?_ ?_ hdist' e he1 ?_ hX
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · have : (64 : ℝ) * 4 ^ 2 = 1024 := by norm_num
    linarith
  · rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

end QuantumTanner
