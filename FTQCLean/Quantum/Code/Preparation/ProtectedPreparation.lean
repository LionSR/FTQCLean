/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.DistanceConverse
import FTQCLean.Quantum.Code.Preparation.ProtectedSubcode

/-!
# Shallow preparation with coherent input and output errors

Only a protected dimension of two is needed for the quadratic distance
exponent. The protected subcode supplies the necessary width inequality.
The test accepts the *whole* protected space, with arbitrary discarded
workspace, including when the accepted space is a coherent error ball.
-/

open Matrix Module

namespace QCode

variable {ι η X : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype X] [DecidableEq X] {Q : QCode (ι → X)} {s t ℓ K e r : ℕ}
    {U : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

private theorem norm_data_le (Q : QCode (ι → X)) (φ : EuclideanSpace ℂ (ι ⊕ η → X)) :
    ‖toEuclideanLin (dataOp η Q.projMatrix) φ‖ ≤ ‖φ‖ := by
  rw [← projMatrix_withWorkspace, Submodule.projMatrix, LinearEquiv.apply_symm_apply]
  exact Submodule.norm_starProjection_apply_le _ _

omit [DecidableEq η] in
private theorem width_of_protected (hp : Q.Protects (s * ℓ) K) (hn : Q ≠ ⊥)
    (hk : 2 ≤ K) (hs : 0 < s) (ht : 0 < t) (hl : 0 < ℓ) :
    1 < activeWidth ι η t ∧ ℓ ≤ activeWidth ι η t := by
  have h₁ := (hp.two_mul_add_one_le_card hn hk).trans (card_le_activeWidth ι η ht)
  have h₂ := Nat.le_mul_of_pos_left ℓ hs
  omega

/-- The protected-dimension test on the data alone, with a basis input. -/
theorem Protects.prepared_overlap (hp : Q.Protects (s * ℓ) K) (h : Spread U s t)
    (hk : 2 ≤ K) (hs : 0 < s) (ht : 0 < t) (x : ι ⊕ η → X) :
    Real.exp ((ℓ : ℝ) ^ 2 / (8 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared U x)‖ ^ 2 ≤ 1 := by
  by_cases hn : Q = ⊥
  · simp [hn]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hl
  · have hh := (norm_data_le Q (prepared U x)).trans_eq (norm_prepared h.unitary x)
    simpa using pow_le_pow_left₀ (norm_nonneg _) hh 2
  obtain ⟨hw, hw'⟩ := width_of_protected (η := η) hp hn hk hs ht hl
  exact hp.exp_mul_prepared_dataOp_le h hk (fun E he _ hb => hb E he) hw hw' x

/-- The input may be any coherent superposition in a Hamming ball,
including correlations with an unbounded number of workspace sites. -/
theorem Protects.ball_overlap (hp : Q.Protects (s * ℓ) K) (h : Spread U s t)
    (hk : 2 ≤ K) (hs : 0 < s) (ht : 0 < t) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((ℓ : ℝ) ^ 2 / (16 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin U ψ)‖ ^ 2 ≤
        2 ^ (6 * r) * ‖ψ‖ ^ 2 := by
  by_cases hn : Q = ⊥
  · simp only [hn, Submodule.projMatrix_bot, dataOp_zero, map_zero, LinearMap.zero_apply,
      norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  rcases Nat.eq_zero_or_pos ℓ with rfl | hl
  · have hu : ‖toEuclideanLin U ψ‖ = ‖ψ‖ := Matrix.norm_eq_of_mulVec_eq h.unitary rfl
    have hh := (norm_data_le Q (toEuclideanLin U ψ)).trans_eq hu
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by norm_num)))
  obtain ⟨hw, hw'⟩ := width_of_protected (η := η) hp hn hk hs ht hl
  exact hp.exp_mul_ball_dataOp_le h hk (fun E he _ hb => hb E he) hw hw' x ψ hψ

/-- **Two-sided coherent preparation bound for arbitrary quantum codes.**
A radius-`r` input and up to `e` output errors are allowed simultaneously.
There is no locality or nondegeneracy assumption on the target code. -/
theorem DistGE.noisy_overlap (hd : Q.DistGE (2 * e + s * ℓ + 1)) (h : Spread U s t)
    (hk : 2 ≤ finrank ℂ Q) (hs : 0 < s) (ht : 0 < t) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((ℓ : ℝ) ^ 2 / (16 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η (Q.noiseBall e).projMatrix) (toEuclideanLin U ψ)‖ ^ 2 ≤
        2 ^ (6 * r) * ‖ψ‖ ^ 2 :=
  Protects.ball_overlap (Protects.noiseBall hd.protects) h hk hs ht x ψ hψ

end QCode
