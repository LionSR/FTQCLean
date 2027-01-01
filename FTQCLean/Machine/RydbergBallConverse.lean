/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergEnergy
import FTQCLean.Quantum.Code.Preparation.DistanceConverse
import FTQCLean.Stabilizer.Hilbert.SyndromeBand

/-!
# Coherent Hamming-ball bounds on arbitrary syndrome bands

Combines `Pauli.sum_syndromeMass_inl_eq` (`Stabilizer/Hilbert/SyndromeBand.lean`) with the
single-sector coherent-ball bounds (`WorkspaceEnergy.lean`, `RydbergEnergy.lean`, and
`DistanceConverse.lean`) to bound coherent acceptance onto **any** finite syndrome band
`A : Finset (κ → F2)` under arbitrary coherent Hamming-ball inputs `ψ` and unlimited discarded
workspace `η`:

* `StabCode.IsGeneratedBy.exp_mul_ball_data_syndromeBand_le`: LDPC linear distance exponent
  `exp (ℓ / (640 * D)) * ‖dataOp η (syndromeBand G A).projMatrix (U ψ)‖²`
  `≤ A.card * 2 ^ (3 * R) * ‖ψ‖²` (independent of block length `n` and workspace `|η|`).
* `StabCode.IsGeneratedBy.exp_mul_ball_data_syndromeBand_quadratic_le`: quadratic distance
  exponent `exp (⌊d / s⌋² / (16 * activeWidth ι η t))` requiring **no** check-weight or
  check-degree bounds.
* `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_le` and
  `AtomArray.Preparation.exp_mul_ball_data_syndromeBand_quadratic_le`: the `h`-pulse Rydberg
  specializations.
-/

open Finset Matrix Pauli

namespace StabCode

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype κ] {S : StabCode ι} {G : κ → Pauli ι} {s t w δ ℓ R : ℕ}
  {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- **Coherent Hamming-ball acceptance onto an arbitrary syndrome band `A`**, with unlimited
discarded workspace and no block-length, rate, or ball-volume hypothesis. -/
theorem IsGeneratedBy.exp_mul_ball_data_syndromeBand_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s * ℓ + 1)) (hk : 0 < S.numLogical)
    (x : ι ⊕ η → F2) (ψ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) (A : Finset (κ → F2)) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (640 * D)) *
      ‖toEuclideanLin (dataOp η (syndromeBand G A).projMatrix) (toEuclideanLin U ψ)‖ ^ 2 ≤
      (A.card : ℝ) * (2 ^ (3 * R) * ‖ψ‖ ^ 2) := by
  intro D
  rw [← sum_syndromeMass_inl_eq hG.isHermitian A (toEuclideanLin U ψ), Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := A) fun z _ =>
    hG.exp_mul_ball_data_syndromeMass_le hw hδ h hd hk x z ψ hψ
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

omit [Fintype κ] in
/-- **Quadratic-exponent coherent Hamming-ball bound on any syndrome band `A`**, with unlimited
discarded workspace and **no** check-weight or check-degree restriction. -/
theorem IsGeneratedBy.exp_mul_ball_data_syndromeBand_quadratic_le (hG : S.IsGeneratedBy G)
    (h : QCode.Spread U s t) {d : ℕ} (hd : S.DistGE (d + 1)) (hk : 0 < S.numLogical)
    (hd₀ : 0 < d) (ht : 0 < t) (x : ι ⊕ η → F2) (ψ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) (A : Finset (κ → F2)) :
    Real.exp ((↑(d / s) : ℝ) ^ 2 / (16 * (QCode.activeWidth ι η t : ℝ))) *
      ‖toEuclideanLin (dataOp η (syndromeBand G A).projMatrix) (toEuclideanLin U ψ)‖ ^ 2 ≤
      (A.card : ℝ) * (2 ^ (6 * R) * ‖ψ‖ ^ 2) := by
  rw [← sum_syndromeMass_inl_eq hG.isHermitian A (toEuclideanLin U ψ), Finset.mul_sum]
  calc
    ∑ z ∈ A, Real.exp ((↑(d / s) : ℝ) ^ 2 / (16 * (QCode.activeWidth ι η t : ℝ))) *
        syndromeMass (fun i => GenPauli.inl (G i)) (toEuclideanLin U ψ) z
      ≤ ∑ _z ∈ A, (2 ^ (6 * R) * ‖ψ‖ ^ 2) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [syndromeMass_inl]
        by_cases hn : syndromeSpace G z = ⊥
        · simp [hn, Submodule.projMatrix_bot]
        · obtain ⟨hm, hd'⟩ := hG.sector_parameters hd z hn
          exact hd'.exp_mul_ball_dataOp_le h (by rw [hm]; exact Nat.le_self_pow (by omega) _)
            hd₀ ht x ψ hψ
    _ = (A.card : ℝ) * (2 ^ (6 * R) * ‖ψ‖ ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul]

end StabCode

namespace AtomArray

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype κ] {S : StabCode ι} {G : κ → Pauli ι} {h w δ d R : ℕ}
  {W : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- **Rydberg `h`-pulse coherent Hamming-ball acceptance onto an arbitrary syndrome band `A`**,
with unlimited discarded workspace. -/
theorem Preparation.exp_mul_ball_data_syndromeBand_le (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE (d + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R)
    (A : Finset (κ → F2)) :
    let B := max 1 (4 ^ h * w * δ)
    Real.exp (((d / 2 ^ h : ℕ) : ℝ) / (640 * B)) *
      ‖toEuclideanLin (dataOp η (syndromeBand G A).projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤
      (A.card : ℝ) * (2 ^ (3 * R) * ‖ψ‖ ^ 2) := by
  intro B
  rw [← sum_syndromeMass_inl_eq hG.isHermitian A (toEuclideanLin W ψ), Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := A) fun z _ =>
    prep.exp_mul_ball_data_syndromeMass_le hG hw hδ hd hk x z ψ hψ
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

omit [Fintype κ] in
/-- **Rydberg `h`-pulse quadratic-exponent coherent Hamming-ball bound on any syndrome band `A`**,
with unlimited discarded workspace and **no** check-locality hypothesis. -/
theorem Preparation.exp_mul_ball_data_syndromeBand_quadratic_le (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hd : S.DistGE (d + 1)) (hk : 0 < S.numLogical) (hd₀ : 0 < d)
    (x : ι ⊕ η → F2) (ψ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) (A : Finset (κ → F2)) :
    Real.exp ((↑(d / 2 ^ h) : ℝ) ^ 2 / (16 * (QCode.activeWidth ι η (2 ^ h) : ℝ))) *
      ‖toEuclideanLin (dataOp η (syndromeBand G A).projMatrix) (toEuclideanLin W ψ)‖ ^ 2 ≤
      (A.card : ℝ) * (2 ^ (6 * R) * ‖ψ‖ ^ 2) :=
  hG.exp_mul_ball_data_syndromeBand_quadratic_le prep.spread hd hk hd₀ (by positivity) x ψ hψ A

end AtomArray
