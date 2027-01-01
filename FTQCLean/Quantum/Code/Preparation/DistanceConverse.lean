/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.BallTest
import FTQCLean.Quantum.Code.Enumerators.Singleton
import FTQCLean.ForMathlib.Coding.QuadraticFilter

/-!
# Distance versus product overlap for arbitrary quantum codes

For distance at least `d+1` and forward spread `s`, let `ℓ = ⌊d/s⌋`.
Every nontrivial code on `n` sites accepts a prepared basis word with
probability at most `exp(−ℓ²/(8n))`. With arbitrary discarded workspace
use the smaller of total width and `t n` for backward spread `t`.
A presentation by checks and a positive asymptotic rate are unnecessary.

Coherent superpositions in a Hamming ball cost six bits per allowed
error with a halved exponent, even at logical dimension two. A larger
logical dimension can instead pay for a ball by its volume. Compare the arbitrary-code rate bound in
Bravyi, Lee, Li and Yoshida (arXiv:2405.01332, Theorem 3(i)).
-/

open Matrix Module Polynomial.HammingFilter

namespace QCode

variable {ι η X : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype X] [DecidableEq X] {Q : QCode (ι → X)} {s t d b r ℓ : ℕ}
    {U : Matrix (ι → X) (ι → X) ℂ} {W : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ}

/-- Separation for a coherent input of radius `r`. The gain is the larger
of `exp(ℓ²/(8(n−b)))` and `cosh²(ℓ artanh √((b+1−r)/(n−r)))`. -/
theorem DistGE.mul_projector_le_separation (hd : Q.DistGE (s * ℓ + 1))
    (h : Spread U s t)
    (hvol : hammingBallCard (Fintype.card X) (Fintype.card ι) b < finrank ℂ Q)
    (hr : r ≤ b) (hb : b + 1 < Fintype.card ι) (hl : ℓ ≤ Fintype.card ι - b)
    (x : ι → X) (ψ : EuclideanSpace ℂ (ι → X))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    separation (Fintype.card ι) b r ℓ *
      ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  obtain ⟨F⟩ := exists_separation hr hb hl
  simpa only [one_mul] using hd.mul_projector_le_filter h hvol F x ψ hψ

/-- Separation with unbounded discarded workspace. The filter length
is the maximum number of input sites influencing the data. -/
theorem DistGE.mul_dataOp_le_separation (hd : Q.DistGE (s * ℓ + 1))
    (h : Spread W s t)
    (hvol : hammingBallCard (Fintype.card X) (activeWidth ι η t) b < finrank ℂ Q)
    (hr : r ≤ b) (hb : b + 1 < activeWidth ι η t) (hl : ℓ ≤ activeWidth ι η t - b)
    (x : ι ⊕ η → X) (ψ : EuclideanSpace ℂ (ι ⊕ η → X))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    separation (activeWidth ι η t) b r ℓ *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  obtain ⟨F⟩ := exists_separation hr hb hl
  simpa only [one_mul] using hd.mul_dataOp_le_filter h hvol F x ψ hψ

/-- **Quadratic distance exponent.** Applies even to dimension two.
For a product input there is no rate, alphabet or check locality factor
in the exponent. -/
theorem DistGE.exp_mul_prepared_le (hd : Q.DistGE (d + 1)) (h : Spread U s t)
    (hk : 2 ≤ finrank ℂ Q) (hd₀ : 0 < d) (x : ι → X) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (8 * (Fintype.card ι : ℝ))) *
      ‖toEuclideanLin Q.projMatrix (prepared U x)‖ ^ 2 ≤ 1 := by
  have hn := two_mul_add_one_le_card_of_distGE hk hd
  have hℓ := Nat.div_le_self d s
  obtain ⟨F⟩ := quadratic (b := 0) (N := Fintype.card ι) (ℓ := d / s) (by omega) (by omega)
  have hd' := hd.mono (Nat.succ_le_succ (Nat.mul_div_le d s))
  exact hd'.mul_prepared_le_filter h (by rw [hammingBallCard_zero]; exact hk) F x

variable {K : ℕ} {L : Set (Matrix (ι → X) (ι → X) ℂ)}

/-- The distance exponent only needs protected logical actions.
It is valid for a direct sum of sectors whose local transitions
respect those actions. -/
theorem LogicalDimensionGE.exp_mul_prepared_dataOp_le (hL : Q.LogicalDimensionGE L K)
    (h : Spread W s t) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hn : 1 < activeWidth ι η t) (hl : ℓ ≤ activeWidth ι η t) (x : ι ⊕ η → X) :
    Real.exp ((ℓ : ℝ) ^ 2 / (8 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ 1 := by
  obtain ⟨F⟩ := quadratic (b := 0) hn hl
  exact prepared_le_of_radius_zero _ x
    (hL.mul_dataOp_le_filter h hd (by rw [hammingBallCard_zero]; exact hk) F x)

/-- Protected logical actions suffice for the coherent ball version
as well, with six bits charged per input error. -/
theorem LogicalDimensionGE.exp_mul_ball_dataOp_le (hL : Q.LogicalDimensionGE L K)
    (h : Spread W s t) (hk : 2 ≤ K)
    (hd : ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ s * ℓ → ∀ B ∈ L,
      Commute B (Q.projMatrix * E * Q.projMatrix))
    (hn : 1 < activeWidth ι η t) (hl : ℓ ≤ activeWidth ι η t) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((ℓ : ℝ) ^ 2 / (16 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤
        2 ^ (6 * r) * ‖ψ‖ ^ 2 := by
  obtain ⟨V, hv, hq, ha⟩ := h.data_support Q L
  rw [← projMatrix_withWorkspace]
  exact hL.withWorkspace.exp_mul_ball_le h hq ha hk (commute_dataOp_compress hd) hv hn hl x ψ
    (fun y hy => (hammingOn_le_dist _ _ _).trans (hψ y hy))

/-- **Quadratic distance exponent with arbitrary discarded workspace.**
Only the backward cone of the data contributes to the length. -/
theorem DistGE.exp_mul_prepared_dataOp_le (hd : Q.DistGE (d + 1)) (h : Spread W s t)
    (hk : 2 ≤ finrank ℂ Q) (hd₀ : 0 < d) (ht : 0 < t) (x : ι ⊕ η → X) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (8 * (↑(activeWidth ι η t) : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ 1 := by
  have hn := (two_mul_add_one_le_card_of_distGE hk hd).trans
    (card_le_activeWidth ι η ht)
  have hℓ := Nat.div_le_self d s
  exact Q.logicalDimensionGE_self.exp_mul_prepared_dataOp_le h hk
    (hd.mono (Nat.succ_le_succ (Nat.mul_div_le d s))).commute_logical (by omega) (by omega) x

/-- **Arbitrary coherent ball, even at dimension two.** Every allowed
input error costs at most six bits of the quadratic exponent. There
is no radius or ball volume hypothesis. -/
theorem DistGE.exp_mul_ball_le (hd : Q.DistGE (d + 1)) (h : Spread U s t)
    (hk : 2 ≤ finrank ℂ Q) (hd₀ : 0 < d) (x : ι → X)
    (ψ : EuclideanSpace ℂ (ι → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (16 * (Fintype.card ι : ℝ))) *
      ‖toEuclideanLin Q.projMatrix (toEuclideanLin U ψ)‖ ^ 2 ≤ 2 ^ (6 * r) * ‖ψ‖ ^ 2 := by
  have hn := two_mul_add_one_le_card_of_distGE hk hd
  have hd' := hd.mono (Nat.succ_le_succ (Nat.mul_div_le d s))
  exact Q.logicalDimensionGE_self.exp_mul_ball_le h (isSupportedOn_univ _)
    (fun _ _ => isSupportedOn_univ _) hk hd'.commute_logical Finset.card_univ.le
    (by omega) ((Nat.div_le_self d s).trans (by omega)) x ψ
    (fun y hy => (hammingOn_le_dist _ _ _).trans (hψ y hy))

/-- **Coherent ball with arbitrary discarded workspace.** The exponent
uses the smaller of total width and backward spread times data width.
Neither entanglement within the input ball nor the number of its
nonzero amplitudes enters the estimate. -/
theorem DistGE.exp_mul_ball_dataOp_le (hd : Q.DistGE (d + 1)) (h : Spread W s t)
    (hk : 2 ≤ finrank ℂ Q) (hd₀ : 0 < d) (ht : 0 < t) (x : ι ⊕ η → X)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (16 * (activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤
        2 ^ (6 * r) * ‖ψ‖ ^ 2 := by
  have hn := (two_mul_add_one_le_card_of_distGE hk hd).trans (card_le_activeWidth ι η ht)
  have hd' := hd.mono (Nat.succ_le_succ (Nat.mul_div_le d s))
  exact Q.logicalDimensionGE_self.exp_mul_ball_dataOp_le h hk hd'.commute_logical
    (by omega) ((Nat.div_le_self d s).trans (by omega)) x ψ hψ

end QCode
