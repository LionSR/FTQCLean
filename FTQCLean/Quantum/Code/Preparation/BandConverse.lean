/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.BandMoment
import FTQCLean.Quantum.Code.Preparation.LocalBallConverse
import FTQCLean.Quantum.Code.Locality.LocalDistanceConverse

/-!
# Distance converse for coherent bands of commuting checks

If the whole accepted band protects a single qubit at weight `s*ℓ`,
the projection probability has a linear exponent in `ℓ` at bounded
degree and spread. An allowed check violation costs a fixed factor.
There is no dependence on the number of accepted outcomes. Extra
unprotected degrees of freedom are allowed.
-/

open Finset Matrix Real

namespace QCode.CheckBand

variable {ι X κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype κ] [DecidableEq κ] {Q : QCode (ι → X)} {P : JointTests κ (ι → X)}
    {A : Finset Ω} {V : Ω → QCode (ι → X)} {F : Ω → Finset κ}
    {U : Matrix (ι → X) (ι → X) ℂ} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {a : ℝ} {s t w δ b q ℓ K R : ℕ}

private theorem q_pos (hq : 2 ≤ (1 + a / 2) ^ q) : 0 < q := by
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hq
  norm_num at hq

/-- **Linear exponent on the entire band.** For example `a = 5/6`,
`q = 2` costs a factor six per violated check. -/
theorem exp_mul_prepared_le (hQ : Q.CheckBand P A V F)
    (T : κ → Finset ι) (hs : ∀ k, (P.joint {k}).IsSupportedOn (T k))
    (hw : ∀ k, (T k).card ≤ w) (hδ : ∀ i, #{k | i ∈ T k} ≤ δ) (h : Spread U s t)
    (ha : 0 < a) (ha' : a < 1) (hq : 2 ≤ (1 + a / 2) ^ q) (hb : ∀ y ∈ A, (F y).card ≤ b)
    (hL : Q.LogicalDimensionGE L K) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (80 * (↑(q * D) : ℝ))) * ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤
      (1 - a)⁻¹ ^ b := by
  intro D
  have hD : 0 < D := by unfold D; omega
  have h1 : 0 < 1 - a := by linarith
  apply hL.exp_mul_prepared_of_moment hk h hd x (by positivity) (Nat.mul_pos (q_pos hq) hD)
  have ht := hQ.weighted_hammingDist_le T hs hw hδ h ha ha' hq hb x (Pi.single x 1)
  rw [mulVec_single_one, sum_eq_single x, Pi.single_eq_same, hammingDist_self,
    norm_one, one_pow, pow_zero, mul_one, mul_one] at ht
  · exact ht
  · intro y _ hy
    simp [Pi.single_eq_of_ne hy]
  · simp

/-- **Coherent input and coherent output bands.** The input cost
depends only on the radius, without a ball-volume penalty. -/
theorem exp_mul_ball_le (hQ : Q.CheckBand P A V F)
    (T : κ → Finset ι) (hs : ∀ k, (P.joint {k}).IsSupportedOn (T k))
    (hw : ∀ k, (T k).card ≤ w) (hδ : ∀ i, #{k | i ∈ T k} ≤ δ) (h : Spread U s t)
    (ha : 0 < a) (ha' : a < 1) (hq : 2 ≤ (1 + a / 2) ^ q) (hb : ∀ y ∈ A, (F y).card ≤ b)
    (hL : Q.LogicalDimensionGE L K) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X) (ψ : EuclideanSpace ℂ (ι → X))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (320 * (↑(q * D) : ℝ))) *
      ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
        (1 - a)⁻¹ ^ b * 2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro D
  have hD : 0 < D := by unfold D; omega
  have h1 : 0 < 1 - a := by linarith
  exact hL.exp_mul_ball_of_moment hk h hd x ψ hψ (by positivity) (Nat.mul_pos (q_pos hq) hD)
    (hQ.weighted_hammingDist_le T hs hw hδ h ha ha' hq hb x ψ.ofLp)

end QCode.CheckBand
