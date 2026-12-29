/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergEnergy
import FTQCLean.Quantum.Code.LocalBallConverse

/-!
# Linear distance exponent for coherent Hamming balls in sparse stabilizer and Rydberg preparations

Lifts `QCode.CheckedBy.exp_mul_ball_dataOp_le` (`Quantum/Code/LocalBallConverse.lean`) to:

* `StabCode.IsGeneratedBy.exp_mul_data_syndromeMass_ball_le`: for any sparse stabilizer code
  (`k ≥ 1`, distance `≥ s * ℓ + 1`, check weight `≤ w`, check degree `≤ δ`), any bounded-spread
  unitary `U` on data plus unlimited discarded workspace `η`, any target syndrome `z : κ → F2`,
  and any coherent superposition `ψ` supported on a Hamming ball of radius `R` around `x`,
  `exp (ℓ / (640 * D)) * syndromeMass (inl ∘ G) (U ψ) z ≤ 2 ^ (3 * R) * ‖ψ‖ ^ 2`.
* `AtomArray.Preparation.exp_mul_data_syndromeMass_ball_le`: the direct `h`-pulse Rydberg
  specialization (`B = max 1 (4 ^ h * w * δ)`, `ℓ = ⌊d / 2^h⌋`), strengthening
  `AtomArray.Preparation.exp_mul_data_syndromeMass_le` from single computational basis inputs
  to arbitrary coherent Hamming-ball inputs with no block-length, rate, or workspace penalty.
-/

open Finset Matrix Pauli

namespace StabCode

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype κ] {S : StabCode ι} {G : κ → Pauli ι} {s t w δ ℓ R : ℕ}
  {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- **Linear distance exponent for coherent Hamming balls on any stabilizer syndrome sector**,
with unlimited discarded workspace and no block-length, rate, or ball-volume hypothesis. -/
theorem IsGeneratedBy.exp_mul_data_syndromeMass_ball_le (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (h : QCode.Spread U s t) (hd : S.DistGE (s * ℓ + 1)) (hk : 0 < S.numLogical)
    (x : ι ⊕ η → F2) (ψ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) (z : κ → F2) :
    let D := 1 + s * δ * (t * w - 1)
    Real.exp ((ℓ : ℝ) / (640 * D)) *
      syndromeMass (fun j => GenPauli.inl (G j)) (toEuclideanLin U ψ) z ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro D
  rw [syndromeMass_inl]
  by_cases hn : syndromeSpace G z = ⊥
  · simp [hn, Submodule.projMatrix_bot]
  obtain ⟨hm, hd'⟩ := hG.sector_parameters hd z hn
  have hs (j : κ) : (measProj (G j) (z j)).IsSupportedOn (G j).support :=
    isSupportedOn_measProj _ _
  refine (hG.syndrome_checkedBy z).exp_mul_ball_dataOp_le
    (fun j => (G j).support) hs hw hδ h hd' ?_ x ψ hψ
  rw [hm]
  exact Nat.le_self_pow (by omega) _

end StabCode

namespace AtomArray

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  [Fintype κ] {S : StabCode ι} {G : κ → Pauli ι} {h w δ d R : ℕ}
  {W : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

private theorem pulse_ball_neighborhood_le (h w δ : ℕ) :
    1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ max 1 (4 ^ h * w * δ) := by
  have he : 2 ^ h * δ * (2 ^ h * w) = 4 ^ h * w * δ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring
  rw [Nat.mul_sub, Nat.mul_one, ← he]
  rcases Nat.eq_zero_or_pos (2 ^ h * δ) with h0 | hp
  · simp [h0]
  · omega

/-- **Rydberg `h`-pulse linear distance exponent for arbitrary coherent Hamming-ball inputs**
on any prescribed stabilizer syndrome `z`, with unlimited discarded workspace. -/
theorem Preparation.exp_mul_data_syndromeMass_ball_le (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE (d + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2)
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R)
    (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    Real.exp (((d / 2 ^ h : ℕ) : ℝ) / (640 * B)) *
      syndromeMass (fun j => GenPauli.inl (G j)) (toEuclideanLin W ψ) z ≤
      2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro B
  have he := hG.exp_mul_data_syndromeMass_ball_le hw hδ prep.spread
    (hd.anti (Nat.succ_le_succ (Nat.mul_div_le d (2 ^ h)))) hk x ψ hψ z
  refine le_trans ?_ he
  have hD : 1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ B := pulse_ball_neighborhood_le h w δ
  gcongr
  exact syndromeMass_nonneg _ _ _

end AtomArray
