/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.BallTest
import FTQCLean.Quantum.Code.Preparation.SpreadMoment

/-!
# Coherent input errors in shallow preparation of a sparse code

An arbitrary coherent superposition on a Hamming ball of radius `R`
loses at most three bits per error in the linear distance exponent
below. Only protection of one qubit is needed. There is no dependence
on the number of active inputs, workspace sites or check operators.

The projected state cannot have much weight back on the original
ball compared to its exponential moment. Local commutation controls
that moment by the input moment. Cauchy–Schwarz turns the return
probability into a bound on the full projection.
-/

open Finset Matrix Real Module

namespace QCode

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    [Fintype κ] {U : Matrix (ι → X) (ι → X) ℂ}
    {Q : QCode (ι → X)} {L : Set (Matrix (ι → X) (ι → X) ℂ)}
    {C : κ → Matrix (ι → X) (ι → X) ℂ} {s t ℓ K R w δ : ℕ}

/-- Convert a weighted moment bound into a coherent input ball
estimate. The square root of the moment penalty enters. -/
theorem LogicalDimensionGE.exp_mul_ball_of_moment (hL : Q.LogicalDimensionGE L K)
    (hk : 2 ≤ K) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R)
    {c : ℝ} {D : ℕ} (hc : 0 ≤ c) (hD : 0 < D)
    (ht : ∑ y, ‖(Uᴴ *ᵥ (Q.projMatrix *ᵥ (U *ᵥ ψ.ofLp))) y‖ ^ 2 * 2 ^ (hammingDist x y / D) ≤
      c ^ 2 * ∑ y, ‖ψ y‖ ^ 2 * 2 ^ hammingDist x y) :
    exp ((ℓ : ℝ) / (320 * D)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      c * 2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  let v := Q.projMatrix *ᵥ (U *ᵥ ψ.ofLp)
  let p := ‖WithLp.toLp 2 v‖ ^ 2
  let T := univ.filter fun y => hammingDist x y ≤ R
  let m := ∑ y ∈ T, ‖(Uᴴ *ᵥ v) y‖ ^ 2
  have hp : p ^ 2 ≤ m * ‖ψ‖ ^ 2 :=
    Q.projector_sq_le_support U ψ T fun y hy => mem_filter.mpr ⟨mem_univ _, hψ y hy⟩
  have hv : v ∈ Q := Q.projMatrix_mulVec_mem _
  have hu := hL.exp_mul_ball_le_moment (R := R) h hk hd
    hD x hv
  have hm : exp ((ℓ : ℝ) / (160 * D)) * m ≤
      2 ^ (5 * R) * (c ^ 2 * (2 ^ R * ‖ψ‖ ^ 2)) := by
    refine hu.trans (mul_le_mul_of_nonneg_left (ht.trans ?_) (by positivity))
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : ψ y = 0
    · simp [hy]
    rw [mul_comm ((2 : ℝ) ^ R)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (hψ y hy)) (sq_nonneg _)
  have he : (exp ((ℓ : ℝ) / (320 * D)) * p) ^ 2 ≤ (c * 2 ^ (3 * R) * ‖ψ‖ ^ 2) ^ 2 := by
    rw [mul_pow, ← exp_natCast_mul,
      show (↑(2 : ℕ) : ℝ) * ((ℓ : ℝ) / (320 * D)) = ℓ / (160 * D) by push_cast; ring]
    refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq ?_
    rw [mul_pow, mul_pow, ← pow_mul, show 3 * R * 2 = 5 * R + R by omega, pow_add]
    ring
  exact le_of_sq_le_sq he (by positivity)

/-- **Sparse subsystem test for coherent inputs.** All errors of weight
through `sℓ` must commute with protected actions after compression.
Arbitrary action on unprotected degrees of freedom is allowed. -/
theorem CheckedBy.exp_mul_ball_le_of_logicalDimensionGE (hQ : Q.CheckedBy C)
    (hL : Q.LogicalDimensionGE L K) (hk : 2 ≤ K) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix)) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro D
  have hD : 0 < D := by unfold D; omega
  have ht := hQ.weighted_hammingDist_le A hs hw hδ h x (a := 1 / 2) (q := 2)
    (by norm_num) (by norm_num) (by norm_num) ψ.ofLp
  have hh := hL.exp_mul_ball_of_moment hk h hd x ψ hψ (c := 1) (D := 2 * D) zero_le_one
    (by positivity) (by simpa only [one_div, inv_inv, one_pow, one_mul] using ht)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (320 : ℝ) * 2 = 640 by norm_num,
    one_mul] using hh

/-- **Dimension two suffices.** No counting of the input support or the
output checks enters this estimate. -/
theorem CheckedBy.exp_mul_ball_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread U s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) * ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 :=
  hQ.exp_mul_ball_le_of_logicalDimensionGE Q.logicalDimensionGE_self hk A hs hw hδ h
    hd.commute_logical x ψ hψ

variable {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- **Coherent input errors and arbitrary discarded workspace.**
The dimension of the workspace is absent from both exponents. -/
theorem CheckedBy.exp_mul_ball_dataOp_le (hQ : Q.CheckedBy C) (A : κ → Finset ι)
    (hs : ∀ a, (C a).IsSupportedOn (A a)) (hw : ∀ a, (A a).card ≤ w)
    (hδ : ∀ i, #{a | i ∈ A a} ≤ δ) (h : Spread W s t)
    (hd : Q.DistGE (s * ℓ + 1)) (hk : 2 ≤ finrank ℂ Q) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let D := 1 + s * δ * (t * w - 1)
    exp ((ℓ : ℝ) / (640 * D)) * ‖toEuclideanLin (dataOp η Q.projMatrix)
      (toEuclideanLin W ψ)‖ ^ 2 ≤ 2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  obtain ⟨A', hs', hw', hδ', _⟩ := exists_dataOp_supports η A hs hw hδ
  rw [← projMatrix_withWorkspace]
  exact hQ.withWorkspace.exp_mul_ball_le_of_logicalDimensionGE
    Q.logicalDimensionGE_withWorkspace hk A' hs' hw' hδ' h hd.commute_withWorkspace x ψ hψ

end QCode
