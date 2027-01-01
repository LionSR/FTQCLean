/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.RydbergPreparation
import FTQCLean.Stabilizer.Hilbert.Preparation.BarrierEnergy
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A logical barrier forces Rydberg pulse depth

Suppose at least one noncommuting pair of logical Paulis commutes
with every closed walk of single-site errors violating at most `b`
checks at each step. After `h` matching pulses the expected number
of wrong checks is at least `b/2 - O(δ * 2^h * √N)`, for check degree
`δ` and active width `N`. A state with mean at most `b/4` requires
`b² ≤ 10 δ² min(8^h n, 4^h m)`, where `m` includes discarded atoms.
For a linear barrier and bounded degree this is logarithmic depth
even with arbitrarily many workspace atoms.
-/

open Matrix Finset Real Pauli

namespace AtomArray

variable {ι η κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype κ] [DecidableEq κ] {S : StabCode ι} {G : κ → Pauli ι}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ} {b δ h : ℕ}

/-- **Barrier energy and exponential tail under matching pulses.**
No minimum code distance, local testability, check weight bound, or
bound on discarded atoms is needed. All rates are allowed. -/
theorem Preparation.barrier_energy (prep : Preparation h U)
    (hG : S.IsGeneratedBy G) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (x : ι ⊕ η → F2) (z : κ → F2) :
    let N := (QCode.activeWidth ι η (2 ^ h) : ℝ)
    let C := fun j => (GenPauli.inl (G j) : Pauli (ι ⊕ η))
    let φ := QCode.prepared U x
    2 * (b : ℝ) ≤ 4 * checkEnergy C φ z + δ * (2 : ℝ) ^ h * (1 + √(π * (8 * N)) / 2) ∧
      ∀ a ℓ : ℕ, 2 * a + δ * (2 ^ h * ℓ / 2) ≤ b →
        exp ((ℓ : ℝ) ^ 2 / (8 * N)) * syndromeBallMass C φ z a ≤ 1 := by
  have hs : 0 < (2 : ℕ) ^ h := by positivity
  exact ⟨by simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      hG.barrier_energy hδ hk prep.spread hs hs x z,
    fun _ _ ha => hG.barrier_mass hδ hk prep.spread hs hs ha x z⟩

private theorem gaussian_cost {N : ℝ} (hn : 3 ≤ N) :
    (1 + √(π * (8 * N)) / 2) ^ 2 ≤ 10 * N := by
  have h₁ := Real.sq_sqrt (show 0 ≤ π * (8 * N) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right Real.pi_lt_d2.le (by linarith : 0 ≤ N)
  linarith only [hn, h₁, h₂, sq_nonneg (√(π * (8 * N)) / 2 - 4)]

/-- **Pulse depth needed for low energy.** With bounded check degree
and linear barrier height, this forces at least `(log₂ n)/3 - O(1)`
pulses at any width, or `(log₂ n)/2 - O(1)` with linear workspace. -/
theorem Preparation.depth_of_barrier (prep : Preparation h U)
    (hG : S.IsGeneratedBy G) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hk : 0 < S.barrierQubits G b) (x : ι ⊕ η → F2) (z : κ → F2)
    (he : 4 * checkEnergy (fun j => GenPauli.inl (G j)) (QCode.prepared U x) z ≤ b) :
    b ^ 2 ≤ 10 * δ ^ 2 * min (8 ^ h * Fintype.card ι) (4 ^ h * Fintype.card (ι ⊕ η)) := by
  let N := QCode.activeWidth ι η (2 ^ h)
  have hn : 3 ≤ N := by
    have h₁ := hG.barrierQubits_singleton hδ hk (r := 0) (by simp)
    exact le_trans (by omega) (QCode.card_le_activeWidth ι η (by positivity : 0 < 2 ^ h))
  have hmean := (prep.barrier_energy hG hδ hk x z).1
  have hb : (b : ℝ) ≤ δ * (2 : ℝ) ^ h * (1 + √(π * (8 * N)) / 2) := by
    linarith only [he, hmean]
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) b) hb 2
  rw [mul_pow] at hsq
  have hb' : (b : ℝ) ^ 2 ≤ 10 * (δ : ℝ) ^ 2 * (4 : ℝ) ^ h * N := by
    refine hsq.trans ((mul_le_mul_of_nonneg_left (gaussian_cost (by exact_mod_cast hn))
      (sq_nonneg _)).trans_eq ?_)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm (2 : ℝ) 2 h]
    ring
  have hm : b ^ 2 ≤ 10 * δ ^ 2 * 4 ^ h * N := by exact_mod_cast hb'
  unfold N QCode.activeWidth at hm
  rw [mul_assoc (10 * δ ^ 2)] at hm
  refine hm.trans (Nat.mul_le_mul_left _ (le_min ?_ (Nat.mul_le_mul_left _ (min_le_left _ _))))
  rw [show (8 : ℕ) = 4 * 2 by rfl, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (min_le_right _ _)

end AtomArray
