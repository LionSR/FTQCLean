/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Stabilizer.Hilbert.WorkspaceEnergy
import Mathlib.Data.Nat.Log

/-!
# Pulse depth, energy and rare successful preparations

A unitary atom-array preparation with `h` matching pulses and arbitrary
product layers faces a dichotomy. Either `2^h` reaches the code distance,
or preparing a state with few syndrome defects has exponentially small
probability in the number of logical qubits at fixed depth and sparsity.

For check weight `w` and degree `δ`, both closed conflict neighborhoods
have size at most `B = max 1 (4^h w δ)`. The main statement
`AtomArray.Preparation.distance_or_data_energy` allows arbitrary discarded
workspace. With `p = ⌈log₂(8B)⌉`, the mean energy is at least `k/(6Bp²)`
and even the probability of observing at most `b` violations is at most
`2^(-r)` for `9 B p² (B r + b) ≤ k`. See
`StabCode.IsGeneratedBy.data_energy_converse` for asymmetric constants.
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

/-- **Pulse-depth, energy and postselection with arbitrary discarded qubits.**
An `h`-pulse preparation uses arbitrary local unitaries and can change
configuration freely. Unless the forward cone reaches distance `d`,
the following three conclusions hold on the data alone. They bound the
probability of any prescribed syndrome, the expected number of violations,
and the probability of observing few violations. -/
theorem Preparation.distance_or_data_energy {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ} (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE d)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    let p := Nat.clog 2 (8 * B)
    let C := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared W x
    d ≤ 2 ^ h ∨
      (∀ r : ℕ, 3 * B * p * r ≤ S.numLogical → 2 ^ r * syndromeMass C φ z ≤ 1) ∧
      ((S.numLogical : ℝ) ≤ 6 * B * (p : ℝ) ^ 2 * checkEnergy C φ z) ∧
      ∀ r b : ℕ, 9 * B * p ^ 2 * (B * r + b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass C φ z b ≤ 1 := by
  intro B p C φ
  apply or_iff_not_imp_left.2
  intro hlt
  have hd' := hd.anti (show 2 ^ h + 1 ≤ d by omega)
  let D := 1 + 2 ^ h * δ * (2 ^ h * w - 1)
  let M := 1 + 2 ^ h * w * (2 ^ h * δ - 1)
  have hD : D ≤ B := pulse_neighborhood_le h w δ
  have hM : M ≤ B := by
    have he := pulse_neighborhood_le h δ w
    rwa [mul_right_comm (4 ^ h)] at he
  have hp : 8 * B ≤ 2 ^ p := Nat.le_pow_clog (by norm_num) _
  have hp' : 0 < p := Nat.pos_of_ne_zero fun hz => by
    rw [hz, pow_zero] at hp
    unfold B at hp
    omega
  have hf : 6 * D ≤ 2 ^ p := by omega
  have hb : 8 * M ≤ 2 ^ p := by omega
  obtain ⟨hme, ht⟩ := hG.data_energy_converse hw hδ prep.spread hd' hf hb x z
  refine ⟨?_, hme.trans ?_, ?_⟩
  · intro r hr
    have he := hG.mul_data_syndromeMass_pow_le hw hδ prep.spread hd' hf x z
    apply mul_le_of_power (L := 3 * D * p) (k := S.numLogical) (b := 0)
      (syndromeMass_nonneg _ _ _) (by unfold D; positivity)
    · rw [Nat.add_zero]
      exact le_trans (by gcongr) hr
    · simpa only [pow_zero, div_one] using he
  · apply mul_le_mul_of_nonneg_right _ (checkEnergy_nonneg _ _ _)
    change 6 * (D : ℝ) * p * p ≤ _
    rw [sq, ← mul_assoc (6 * (B : ℝ))]
    gcongr
  · intro r b hr
    apply ht r b
    change 9 * D * p * p * (M * r + b) ≤ _
    refine le_trans ?_ hr
    rw [sq, ← mul_assoc (9 * B)]
    gcongr

end AtomArray
