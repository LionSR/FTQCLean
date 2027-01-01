/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Stabilizer.Hilbert.Preparation.WorkspaceEnergy
import Mathlib.Data.Nat.Log

/-!
# Pulse depth, energy and rare successful preparations

A unitary atom-array preparation with `h` matching pulses and arbitrary
product layers faces a dichotomy. Either `2^h` reaches the code distance,
or preparing a state with few syndrome defects has exponentially small
probability in the number of logical qubits at fixed depth and sparsity.

For check weight `w` and degree `δ`, the input conflict neighborhood
has size at most `B = max 1 (4^h w δ)`. Each check can disturb at most
`2^h w` inputs. Write `p = ⌈log₂(6B)⌉`. Even with unlimited discarded
workspace, the mean energy satisfies `k log 2 ≤ 6 p 2^h w E` and the
probability of observing at most `b` violations is at most `2^(-r)`
for `3 p (B r + 3 · 2^h w b) ≤ k`. The distance exponent applies
independently when the code protects at least one qubit. For
`ℓ = ⌊(d−1)/2^h⌋` and `q = ⌈log₂(8B)⌉`, distance alone forces
`ℓ ≤ 112 B q E` with an exponential tail below the same mean scale.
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

/-- A conflict neighborhood after matching pulses has size at most this coarse bound. -/
theorem pulse_neighborhood_le (h w δ : ℕ) :
    1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ max 1 (4 ^ h * w * δ) := by
  have he : 2 ^ h * δ * (2 ^ h * w) = 4 ^ h * w * δ := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
    ring
  rw [← he]
  exact neighborhood_le _ _

/-- **Pulse-depth dichotomy for a sparse stabilizer Hamiltonian.**
The center need not be a possible syndrome. At zero radius the
probability estimate bounds an individual syndrome. -/
theorem Preparation.distance_or_energy (prep : Preparation h U) (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hd : S.DistGE d) (x : ι → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    let p := Nat.clog 2 (6 * B)
    let φ := QCode.prepared U x
    d ≤ 2 ^ h ∨
      (S.numLogical * Real.log 2 ≤ 6 * (p : ℝ) * (2 ^ h * w : ℕ) * checkEnergy G φ z) ∧
      ∀ r b : ℕ, 3 * p * (B * r + 3 * (2 ^ h * w) * b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass G φ z b ≤ 1 := by
  intro B p φ
  apply or_iff_not_imp_left.2
  intro hlt
  have hD := pulse_neighborhood_le h w δ
  have hp : 6 * B ≤ 2 ^ p := Nat.le_pow_clog (by norm_num) _
  obtain ⟨he, ht⟩ := hG.energy_converse hw hδ prep.spread
    (hd.anti (show 2 ^ h + 1 ≤ d by omega)) ((Nat.mul_le_mul_left _ hD).trans hp) x z
  exact ⟨he, fun r b hk => ht r b (le_trans (by gcongr) hk)⟩

variable {η : Type*} [Fintype η] [DecidableEq η]
    {W : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- **Pulse-depth, energy and postselection with arbitrary discarded qubits.**
An `h`-pulse preparation uses arbitrary local unitaries and can change
configuration freely. Every check acts on data alone. -/
theorem Preparation.distance_or_data_energy (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE d)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    let p := Nat.clog 2 (6 * B)
    let C := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared W x
    d ≤ 2 ^ h ∨
      (S.numLogical * Real.log 2 ≤ 6 * (p : ℝ) * (2 ^ h * w : ℕ) * checkEnergy C φ z) ∧
      ∀ r b : ℕ, 3 * p * (B * r + 3 * (2 ^ h * w) * b) ≤ S.numLogical →
        2 ^ r * syndromeBallMass C φ z b ≤ 1 := by
  intro B p C φ
  apply or_iff_not_imp_left.2
  intro hlt
  have hD := pulse_neighborhood_le h w δ
  have hp : 6 * B ≤ 2 ^ p := Nat.le_pow_clog (by norm_num) _
  obtain ⟨he, ht⟩ := hG.data_energy_converse hw hδ prep.spread
    (hd.anti (show 2 ^ h + 1 ≤ d by omega)) ((Nat.mul_le_mul_left _ hD).trans hp) x z
  exact ⟨he, fun r b hk => ht r b (le_trans (by gcongr) hk)⟩

omit [DecidableEq κ] in
/-- **Distance-only exponential bound for any individual syndrome.**
This applies in particular to constant-dimensional codes with growing
distance, for which the logical-dimension bound alone gives a constant. -/
theorem Preparation.exp_mul_data_syndromeMass_le (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE (d + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    Real.exp (((d / 2 ^ h : ℕ) : ℝ) / (80 * B)) *
      syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared W x) z ≤ 1 := by
  intro B
  have he := hG.exp_mul_data_syndromeMass_le hw hδ prep.spread
    (hd.anti (Nat.succ_le_succ (Nat.mul_div_le d (2 ^ h)))) hk x z
  refine le_trans ?_ he
  have hD : 1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ B := pulse_neighborhood_le h w δ
  gcongr
  exact syndromeMass_nonneg _ _ _

/-- **Distance-only mean and tail.** A single logical qubit suffices.
There are no conditions on the signs, the number of checks, the amount
of workspace or the rate. At fixed depth and sparsity the forced energy
is linear in the distance. -/
theorem Preparation.data_distance_energy (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE (d + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2) (z : κ → F2) :
    let B := max 1 (4 ^ h * w * δ)
    let q := Nat.clog 2 (8 * B)
    let C := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared W x
    ((d / 2 ^ h : ℕ) : ℝ) ≤ 112 * (B : ℝ) * q * checkEnergy C φ z ∧
      ∀ r b : ℕ, 168 * B * q * (B * r + b) ≤ d / 2 ^ h →
        2 ^ r * syndromeBallMass C φ z b ≤ 1 := by
  intro B q C φ
  have hD : 1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ B := pulse_neighborhood_le h w δ
  have hM : 1 + 2 ^ h * w * (2 ^ h * δ - 1) ≤ B := by
    unfold B
    rw [mul_right_comm (4 ^ h)]
    exact pulse_neighborhood_le h δ w
  have hq : 8 * B ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) _
  obtain ⟨he, ht⟩ := hG.data_distance_energy hw hδ prep.spread
    (hd.anti (Nat.succ_le_succ (Nat.mul_div_le d (2 ^ h)))) hk
    ((Nat.mul_le_mul_left _ hM).trans hq) x z
  refine ⟨he.trans ?_, fun r b hr => ht r b (le_trans (by gcongr) hr)⟩
  have h₀ := checkEnergy_nonneg C φ z
  gcongr

omit [DecidableEq κ] in
/-- **Coherent input errors before the first pulse.** An arbitrary
superposition of words within Hamming radius `R` about the reference
word costs three bits per allowed error. The bound is uniform over
syndrome targets and the number of discarded qubits. -/
theorem Preparation.exp_mul_ball_data_syndromeMass_le (prep : Preparation h W)
    (hG : S.IsGeneratedBy G) (hw : ∀ j, (G j).weight ≤ w)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hd : S.DistGE (d + 1))
    (hk : 0 < S.numLogical) (x : ι ⊕ η → F2) (z : κ → F2) {R : ℕ}
    (ψ : EuclideanSpace ℂ (ι ⊕ η → F2)) (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ R) :
    let B := max 1 (4 ^ h * w * δ)
    Real.exp (((d / 2 ^ h : ℕ) : ℝ) / (640 * B)) *
      syndromeMass (fun j => GenPauli.inl (G j)) (toEuclideanLin W ψ) z ≤
        2 ^ (3 * R) * ‖ψ‖ ^ 2 := by
  intro B
  have he := hG.exp_mul_ball_data_syndromeMass_le hw hδ prep.spread
    (hd.anti (Nat.succ_le_succ (Nat.mul_div_le d (2 ^ h)))) hk x z ψ hψ
  refine le_trans ?_ he
  have hD : 1 + 2 ^ h * δ * (2 ^ h * w - 1) ≤ B := pulse_neighborhood_le h w δ
  gcongr
  exact syndromeMass_nonneg _ _ _

end AtomArray
