/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerDecoderRegime
import FTQCLean.Stabilizer.QuantumTannerDecoderZ

/-!
# Quantum Tanner codes correct Pauli errors of linear weight

A Pauli error on the qubits of a CSS code is a pair `(e_X, e_Z)` of bit-flip and phase-flip
patterns. The bit-flip decoder (`QuantumTanner.decoder_correct`) reads the `Z`-checks, and the
phase-flip decoder (`QuantumTanner.decoder_correct_Z`) reads the `X`-checks. In the explicit
regime of `QuantumTanner.distGE_linear`, with product-expanding local codes and duals, both
decoders correct errors of weight up to a constant times `|G|`. After both corrections the
residual is a stabilizer: `e_X + ê_X ∈ C_X` and `e_Z + ê_Z ∈ C_Z`.

## Main results

* `QuantumTanner.small_error_hyps`: the smallness conditions of Theorem 13 from `|e| = O(|G|)`.
* `QuantumTanner.decoder_correct_Z_regime`: the phase-flip decoder in the regime.
* `QuantumTanner.pauli_decoding_regime`: both sectors together.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}
variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

omit [DecidableEq G] in
/-- The two norm conditions of Theorem 13 for an error of weight `E = O(Δ |G|)`. -/
theorem small_error_hyps {ε ρ α δ E : ℝ} {Δ : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hρ : 0 < ρ)
    (hΔ : 0 < Δ) (hE0 : 0 ≤ E)
    (he1 : 32 * E ≤ ε * (1 - ε) * ρ ^ 2 * α * Δ * Fintype.card G)
    (he2 : 64 * E ≤ ε * (1 - ε) * ρ * δ * Δ * Fintype.card G) :
    2 * (Δ ^ 2 / Fintype.card G) * (4 * E / (ρ * Δ) + 4 * E / ((1 - ε) * ρ * Δ)) ≤
        ε * ρ * α * Δ ^ 2 / 2 ∧
      2 * (Δ / Fintype.card G) * (4 * E / (ρ * Δ) + 4 * E / ((1 - ε) * ρ * Δ)) ≤
        ε * δ * Δ / 4 := by
  have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1ε : 0 < 1 - ε := by linarith
  have hN : 4 * E / (ρ * Δ) + 4 * E / ((1 - ε) * ρ * Δ) =
      4 * E * (2 - ε) / ((1 - ε) * ρ * Δ) := by
    field_simp
    ring
  constructor
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) ^ 2 / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * Δ * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ Δ / 2)
    have h4 : 0 ≤ Δ * E * ε := by positivity
    nlinarith
  · rw [hN]
    have e1 : 2 * ((Δ : ℝ) / Fintype.card G) * (4 * E * (2 - ε) / ((1 - ε) * ρ * Δ)) =
        8 * E * (2 - ε) / ((1 - ε) * ρ * Fintype.card G) := by
      field_simp
      ring
    rw [e1, div_le_iff₀ (by positivity)]
    have h4 : 0 ≤ E * ε := by positivity
    nlinarith

/-- **The phase-flip decoder corrects errors of linear weight** in the regime of
`distGE_linear`, with product-expanding dual local codes. -/
theorem decoder_correct_Z_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 4 * α ≤ ε / D)
    (hbig : 1024 < (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (e : Sq A B → F2)
    (he1 : 32 * hammingNorm e ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (he2 : 64 * D * hammingNorm e ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hX : 2 * hammingNorm e + 8 * hammingNorm e / ((1 - ε) * ρ) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    (∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) e))
        ε ρ L L') →
      e + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) e) L ∈ (code CA CB).C_Z := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hs0 : 0 < s := by
    have : 0 < 32768 * D ^ 3 := by positivity
    omega
  have hΔ : 0 < s ^ 8 := pow_pos hs0 8
  have hΔr : (0 : ℝ) < (s ^ 8 : ℕ) := by exact_mod_cast hΔ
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
  have he2' : 64 * (hammingNorm e : ℝ) ≤
      ε * (1 - ε) * ρ * (1 / (D : ℝ)) * (s ^ 8 : ℕ) * Fintype.card G := by
    rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hDr]
    linarith
  obtain ⟨hNw, hNm⟩ := small_error_hyps hε hε1 hρ hΔ (Nat.cast_nonneg _) he1 he2'
  have hK := hK_of_large_degree (δ := 1 / (D : ℝ)) (L := 4) hε hρ hα (by positivity) hΔ
    (by norm_num) hl2 hl2 (by rw [mul_one_div]; linarith)
    (by have : (64 : ℝ) * 4 ^ 2 = 1024 := by norm_num
        linarith)
  refine decoder_correct_Z (m := ε * (1 / (D : ℝ)) * (s ^ 8 : ℕ) / 4) hε hε1 hρ hα hpe' hΔA
    hΔB hΔ hdA' hdB' hlam hlam hA hB (by positivity) ?_ hK hdist' e hNw hNm hX
  have h1 : ε * (1 / (D : ℝ) * (s ^ 8 : ℕ)) ≤ ε * d := mul_le_mul_of_nonneg_left hδd hε.le
  have h2 : 4 * α * (s ^ 8 : ℕ) ≤ ε * (1 / (D : ℝ)) * (s ^ 8 : ℕ) :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div]; exact hαδ) hΔr.le
  nlinarith

/-- **Quantum Tanner codes correct Pauli errors of linear weight.** In the regime of
`distGE_linear`, with product expansion `ρ` of both the local codes and their duals, a Pauli error
`(e_X, e_Z)` whose two parts each satisfy the smallness conditions is corrected: both decoders
stop, and at any states where they stop, `e_X + ê_X ∈ C_X` and `e_Z + ê_Z ∈ C_Z`, so the residual
error is a stabilizer. -/
theorem pauli_decoding_regime {s D d : ℕ} {lam ε ρ α : ℝ} (hD : 1 ≤ D)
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
    (hαL : 2048 * α ≤ (ε / D) ^ 2) (hαδ : 4 * α ≤ ε / D)
    (hbig : 1024 < (ε * ρ * α) ^ 2 * (s ^ 8 : ℕ))
    (eX eZ : Sq A B → F2)
    (hX1 : 32 * hammingNorm eX ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (hX2 : 64 * D * hammingNorm eX ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hX3 : 2 * hammingNorm eX + 8 * hammingNorm eX / ((1 - ε) * ρ) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ))
    (hZ1 : 32 * hammingNorm eZ ≤ ε * (1 - ε) * ρ ^ 2 * α * (s ^ 8 : ℕ) * Fintype.card G)
    (hZ2 : 64 * D * hammingNorm eZ ≤ ε * (1 - ε) * ρ * (s ^ 8 : ℕ) * Fintype.card G)
    (hZ3 : 2 * hammingNorm eZ + 8 * hammingNorm eZ / ((1 - ε) * ρ) <
      ((s ^ 2 * Fintype.card G / (4 * D) + 1 : ℕ) : ℝ)) :
    ((∃ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB eX)) ε ρ)
        (Lines.zero CA CB) L ∧
      ∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB eX)) ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA CB (mismatch CA CB (locSyn CA CB eX)) ε ρ)
        (Lines.zero CA CB) L →
      (∀ L', ¬ Step CA CB (mismatch CA CB (locSyn CA CB eX)) ε ρ L L') →
      eX + output CA CB (locSyn CA CB eX) L ∈ (code CA CB).C_X) ∧
    ((∃ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) eZ))
        ε ρ) (Lines.zero CA.dual CB.dual) L ∧
      ∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) eZ))
        ε ρ L L') ∧
    ∀ L, Relation.ReflTransGen (Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) eZ))
        ε ρ) (Lines.zero CA.dual CB.dual) L →
      (∀ L', ¬ Step CA.dual CB.dual
        (mismatchU CA.dual CB.dual (false, false) (locSynU CA.dual CB.dual (false, false) eZ))
        ε ρ L L') →
      eZ + outputU CA.dual CB.dual (false, false)
        (locSynU CA.dual CB.dual (false, false) eZ) L ∈ (code CA CB).C_Z) :=
  ⟨decoder_correct_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob' hpunct
      hpunct' hε hε1 hρ hα hpe hαL hαδ hbig eX hX1 hX2 hX3,
    decoder_correct_Z_regime hD hs hd hΔA hΔB hlam hlamS hA hB hdA hdB hdA' hdB' hrob hrob'
      hpunct hpunct' hε hε1 hρ hα hpe' hαL hαδ hbig eZ hZ1 hZ2 hZ3⟩

end QuantumTanner
