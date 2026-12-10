/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerSingleShotRegime
import FTQCLean.Stabilizer.QuantumTannerSingleShotZ

/-!
# Single-shot decoding of Pauli errors on quantum Tanner codes

In the linear-distance regime of `QuantumTanner.distGE_linear`, with product-expanding local
codes and duals, repeated rounds of single-shot decoding keep both the accumulated bit-flip error
and the accumulated phase-flip error equivalent, modulo `C_X` and `C_Z` respectively, to words of
weight at most `b`, for every number of rounds, provided each round's syndrome noise and fresh
errors satisfy `(1 + s⁸ K) |η t| + |f t| ≤ b` in both sectors.

## Main results

* `QuantumTanner.singleShot_rounds_Z_regime`: phase flips in the regime.
* `QuantumTanner.singleShot_pauli_regime`: both sectors.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

/-- **Single-shot decoding of phase flips in the linear-distance regime.** -/
theorem singleShot_rounds_Z_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
    (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (x : ℕ → Sq A B → F2) (η : ℕ → Bool × G → A × B → F2) (f : ℕ → Sq A B → F2)
    (Lf : ℕ → Lines CA.dual CB.dual)
    (hreach : ∀ t, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (Lf t))
    (hfinal : ∀ t L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t))) ε ρ (Lf t) L')
    (hx : ∀ t, x (t + 1) = x t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (x t) (η t)) (Lf t) + f t)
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
    ∀ t, ∃ y : Sq A B → F2, x t + y ∈ (code CA CB).C_Z ∧ (hammingNorm y : ℝ) ≤ b := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  -- the `Z`-distance
  have hdist := (CSSCode.distGE_toStabCode_iff.1
    (distGE_linear hD hs hd hΔA.le hΔB.le hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct')).2
  have hdist' : ∀ z ∈ (code CA CB).C_X.dual,
      (hammingNorm z : ℝ) < ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ) →
      z ∈ (code CA CB).C_Z := fun z hz hlt => hdist z hz (by exact_mod_cast hlt)
  have hl2 : lam ^ 2 ≤ 4 * ((s ^ 8 : ℕ) : ℝ) := by
    push_cast
    have : lam ^ 2 ≤ (2 * (s : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hlam hlamS 2
    linarith [show (2 * (s : ℝ) ^ 4) ^ 2 = 4 * (s : ℝ) ^ 8 by ring]
  have hδd : 1 / (D : ℝ) * ((s ^ 8 : ℕ) : ℝ) ≤ d := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hDr]
    have : ((s ^ 8 : ℕ) : ℝ) ≤ (D * d : ℕ) := by exact_mod_cast hd
    push_cast at this ⊢
    linarith
  have hK : 128 / (ε * (1 / (D : ℝ))) = 128 * D / ε := by field_simp
  refine singleShot_rounds_Z (δ := 1 / (D : ℝ)) (L := 4) hε hε1 hρ hα (by positivity) hpe' hΔA
    hΔB (pow_pos hs0 8) hδd hdA' hdB' (by norm_num) hlam hlam hl2 hl2 hA hB ?_ ?_ ?_ hdist' x η
    f Lf hreach hfinal hx hx0 (fun t => by rw [hK]; exact hb t) hn1 (fun t => ?_)
    (fun t => by rw [hK]; exact hX t)
  · rw [mul_one_div]; linarith
  · rw [mul_one_div]; exact hαδ
  · linarith
  · have := hn2 t
    rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith

/-- **Single-shot decoding of Pauli errors in the linear-distance regime.** The bit-flip rounds
(`singleShot_rounds_regime`) and the phase-flip rounds (`singleShot_rounds_Z_regime`) run side
by side: in every round the accumulated bit-flip error is equivalent modulo `C_X`, and the
accumulated phase-flip error modulo `C_Z`, to a word of weight at most `b`. -/
theorem singleShot_pauli_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ) (hα : 0 < α)
    (hpe : IsProductExpanding CA CB ρ) (hpe' : IsProductExpanding CA.dual CB.dual ρ)
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 8 * α ≤ ε / D)
    (hbig : 12288 ≤ (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (xX xZ : ℕ → Sq A B → F2) (ηX ηZ : ℕ → Bool × G → A × B → F2) (fX fZ : ℕ → Sq A B → F2)
    (LX : ℕ → Lines CA CB) (LZ : ℕ → Lines CA.dual CB.dual)
    (hreachX : ∀ t, Relation.ReflTransGen
      (Step CA CB (mismatch CA CB (noisySyn CA CB (xX t) (ηX t))) ε ρ) (Lines.zero CA CB) (LX t))
    (hfinalX : ∀ t L', ¬ Step CA CB (mismatch CA CB (noisySyn CA CB (xX t) (ηX t))) ε ρ (LX t) L')
    (hxX : ∀ t, xX (t + 1) = xX t + output CA CB (noisySyn CA CB (xX t) (ηX t)) (LX t) + fX t)
    (hreachZ : ∀ t, Relation.ReflTransGen (Step CA.dual CB.dual (mismatchU CA.dual CB.dual
      (false, false) (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t))) ε ρ)
      (Lines.zero CA.dual CB.dual) (LZ t))
    (hfinalZ : ∀ t L', ¬ Step CA.dual CB.dual (mismatchU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t))) ε ρ (LZ t) L')
    (hxZ : ∀ t, xZ (t + 1) = xZ t + outputU CA.dual CB.dual (false, false)
      (noisySynU CA.dual CB.dual (false, false) (xZ t) (ηZ t)) (LZ t) + fZ t)
    {b : ℝ} (hX0 : (hammingNorm (xX 0) : ℝ) ≤ b) (hZ0 : (hammingNorm (xZ 0) : ℝ) ≤ b)
    (hbX : ∀ t, (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * noiseWt (ηX t) +
      hammingNorm (fX t) ≤ b)
    (hbZ : ∀ t, (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * noiseWt (ηZ t) +
      hammingNorm (fZ t) ≤ b)
    (hn1 : ∀ η : Bool × G → A × B → F2, (η ∈ Set.range ηX ∨ η ∈ Set.range ηZ) →
      8 * ((4 * b + 2 * noiseWt η) / (ρ * (s ^ 8 : ℕ)) +
        (2 * b + noiseWt η) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * ρ * α * Fintype.card G)
    (hn2 : ∀ η : Bool × G → A × B → F2, (η ∈ Set.range ηX ∨ η ∈ Set.range ηZ) →
      8 * D * ((4 * b + 2 * noiseWt η) / (ρ * (s ^ 8 : ℕ)) +
        (2 * b + noiseWt η) / ((1 - ε) * ρ * (s ^ 8 : ℕ))) ≤ ε * Fintype.card G)
    (hX : ∀ η : Bool × G → A × B → F2, (η ∈ Set.range ηX ∨ η ∈ Set.range ηZ) →
      2 * b + noiseWt η + 2 * (2 * b + noiseWt η) / ((1 - ε) * ρ) +
        (1 + (s ^ 8 : ℕ) * (96 / (ε * ρ * α) + 128 * D / ε)) * noiseWt η <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    (∀ t, ∃ y : Sq A B → F2, xX t + y ∈ (code CA CB).C_X ∧ (hammingNorm y : ℝ) ≤ b) ∧
    (∀ t, ∃ y : Sq A B → F2, xZ t + y ∈ (code CA CB).C_Z ∧ (hammingNorm y : ℝ) ≤ b) :=
  ⟨singleShot_rounds_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob'
      hpunct hpunct' hε hε1 hρ hα hpe hαL hαδ hbig xX ηX fX LX hreachX hfinalX hxX hX0 hbX
      (fun t => hn1 _ (Or.inl ⟨t, rfl⟩)) (fun t => hn2 _ (Or.inl ⟨t, rfl⟩))
      (fun t => hX _ (Or.inl ⟨t, rfl⟩)),
    singleShot_rounds_Z_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob'
      hpunct hpunct' hε hε1 hρ hα hpe' hαL hαδ hbig xZ ηZ fZ LZ hreachZ hfinalZ hxZ hZ0 hbZ
      (fun t => hn1 _ (Or.inr ⟨t, rfl⟩)) (fun t => hn2 _ (Or.inr ⟨t, rfl⟩))
      (fun t => hX _ (Or.inr ⟨t, rfl⟩))⟩

end QuantumTanner
