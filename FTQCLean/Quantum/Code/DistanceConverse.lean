/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingFilter
import FTQCLean.Quantum.Code.Singleton
import FTQCLean.ForMathlib.Coding.QuadraticFilter

/-!
# Distance versus product overlap for arbitrary quantum codes

For distance at least `d+1` and forward spread `s`, let `ℓ = ⌊d/s⌋`.
Every nontrivial code on `n` sites accepts a prepared basis word with
probability at most `exp(−ℓ²/(8n))`. With arbitrary discarded workspace
the same bound holds with `n` replaced by `t n` for backward spread `t`.
A presentation by checks and a positive asymptotic rate are unnecessary.

The more general bounds apply to coherent superpositions in a Hamming
ball and combine the quadratic exponent with the Chebyshev exponent
from the logical dimension. Compare the arbitrary-code rate bound in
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
    (hvol : hammingBallCard (Fintype.card X) (t * Fintype.card ι) b < finrank ℂ Q)
    (hr : r ≤ b) (hb : b + 1 < t * Fintype.card ι) (hl : ℓ ≤ t * Fintype.card ι - b)
    (x : ι ⊕ η → X) (ψ : EuclideanSpace ℂ (ι ⊕ η → X))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    separation (t * Fintype.card ι) b r ℓ *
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

/-- **Quadratic distance exponent with arbitrary discarded workspace.**
Only the backward cone of the data contributes to the length. -/
theorem DistGE.exp_mul_prepared_dataOp_le (hd : Q.DistGE (d + 1)) (h : Spread W s t)
    (hk : 2 ≤ finrank ℂ Q) (hd₀ : 0 < d) (ht : 0 < t) (x : ι ⊕ η → X) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (8 * (↑(t * Fintype.card ι) : ℝ))) *
      ‖toEuclideanLin (dataOp η Q.projMatrix) (prepared W x)‖ ^ 2 ≤ 1 := by
  have hn := (two_mul_add_one_le_card_of_distGE hk hd).trans
    (Nat.le_mul_of_pos_left (Fintype.card ι) ht)
  have hℓ := Nat.div_le_self d s
  obtain ⟨F⟩ := quadratic (b := 0) (N := t * Fintype.card ι) (ℓ := d / s) (by omega) (by omega)
  have hd' := hd.mono (Nat.succ_le_succ (Nat.mul_div_le d s))
  exact hd'.mul_prepared_dataOp_le_filter h (by rw [hammingBallCard_zero]; exact hk) F x

end QCode
