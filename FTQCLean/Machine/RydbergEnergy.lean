/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Stabilizer.Hilbert.SpreadEnergy

/-!
# Pulse depth, energy and rare successful preparations

A unitary atom-array preparation with `h` matching pulses and arbitrary
product layers faces a dichotomy. Either `2^h` reaches the code distance,
or preparing a state with few syndrome defects has exponentially small
probability in the number of logical qubits at fixed depth and sparsity.

For check weight `w` and degree `δ`, both closed conflict neighborhoods
have size at most `max 1 (4^h w δ)`. For the sharper asymmetric constants
see `StabCode.IsGeneratedBy.mul_syndromeBallMass_div_pow_le` and
`StabCode.IsGeneratedBy.log_two_mul_numLogical_le_checkEnergy`.
-/

open Finset Matrix Pauli

namespace AtomArray

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {G : κ → Pauli ι} {U : Matrix (ι → F2) (ι → F2) ℂ} {h w δ d : ℕ}

private theorem neighborhood_le (u v : ℕ) :
    1 + u * (v - 1) ≤ max 1 (u * v) := by
  rw [Nat.mul_sub, Nat.mul_one]
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp
  · omega

private theorem pulse_neighborhood_le (h w δ : ℕ) :
    1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ max 1 (4 ^ h * w * δ) := by
  have he : 2 ^ h * δ * (2 ^ h * w) = 4 ^ h * w * δ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring
  rw [← he]
  exact neighborhood_le _ _

private theorem mul_le_of_power {p : ℝ} {L k b r : ℕ} (hp : 0 ≤ p) (hL : 0 < L)
    (hk : L * (r + b) ≤ k) (h : 2 ^ k * (p / 2 ^ b) ^ L ≤ 1) : 2 ^ r * p ≤ 1 := by
  apply (pow_le_one_iff_of_nonneg (by positivity) hL.ne').1
  calc
    _ = 2 ^ (L * (r + b)) * (p / 2 ^ b) ^ L := by
      rw [Nat.mul_comm, pow_mul, ← mul_pow, pow_add, mul_assoc,
        mul_div_cancel₀ _ (by positivity)]
    _ ≤ 2 ^ k * (p / 2 ^ b) ^ L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ ≤ _ := h

/-- **Pulse-depth dichotomy for a sparse stabilizer Hamiltonian.** If the
distance exceeds the forward cone, the mean number of violations is at
least `k log(2) / (16 B³)`. For `32 B⁴ (r+b) ≤ k`, the probability of
observing at most `b` violations is at most `2^(-r)`. Here `B = max 1 (4^h w δ)`.
Both bounds hold for the original checks, with any target signs. -/
theorem Preparation.distance_or_energy (p : Preparation h U) (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hd : S.DistGE d) (x : ι → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    d ≤ 2 ^ h ∨
      (S.numLogical * Real.log 2 ≤ 16 * (B : ℝ) ^ 3 * checkEnergy G (QCode.prepared U x) z) ∧
      ∀ r b : ℕ, 32 * B ^ 4 * (r + b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass G (QCode.prepared U x) z b ≤ 1 := by
  intro B
  apply or_iff_not_imp_left.2
  intro hlt
  have hd' := hd.anti (show 2 ^ h + 1 ≤ d by omega)
  let D := 1 + 2 ^ h * δ * (2 ^ h * w - 1)
  let M := 1 + 2 ^ h * w * (2 ^ h * δ - 1)
  have hD : D ≤ B := pulse_neighborhood_le h w δ
  have hM : M ≤ B := by
    have he := pulse_neighborhood_le h δ w
    rwa [mul_right_comm (4 ^ h)] at he
  constructor
  · refine (hG.log_two_mul_numLogical_le_checkEnergy hw hδ p.spread hd' x z).trans ?_
    apply mul_le_mul_of_nonneg_right _ (checkEnergy_nonneg _ _ _)
    change 16 * (M : ℝ) * (D : ℝ) ^ 2 ≤ _
    rw [show (B : ℝ) ^ 3 = B * (B : ℝ) ^ 2 by ring, ← mul_assoc]
    gcongr
  · intro r b hk
    apply mul_le_of_power (L := 32 * M ^ 2 * D ^ 2)
      (sum_nonneg fun _ _ => syndromeMass_nonneg _ _ _) (by unfold M D; positivity)
      _ (hG.mul_syndromeBallMass_div_pow_le hw hδ p.spread hd' x z b)
    refine le_trans ?_ hk
    rw [show B ^ 4 = B ^ 2 * B ^ 2 by ring, ← mul_assoc]
    gcongr

end AtomArray
