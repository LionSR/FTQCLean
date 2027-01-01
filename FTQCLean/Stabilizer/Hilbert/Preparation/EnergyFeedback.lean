/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.SyndromeTest
import FTQCLean.Stabilizer.Hilbert.Preparation.WorkspaceEnergy
import FTQCLean.Quantum.Channel.Control.FeedbackOutput

/-!
# Energy, classical responses and quantum feedback

No confinement assumption is used here. At fixed sparsity and
bounded spread below distance, positive rate forces a linear
feedback cost to achieve a sufficiently small constant energy
density with constant probability. A controller may instead pay
through an exponentially small acceptance probability.
-/

open Finset Matrix Pauli Real DiscreteEntropy
open scoped ComplexOrder

namespace StabCode

variable {ι κ η Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] [Fintype Ω] {G : κ → Pauli ι} {S : StabCode ι}
    {ρ : Matrix (ι → F2) (ι → F2) ℂ}
    {s t w δ p r b : ℕ}

/-- The energy test separates any specified target from every
fixed-command preparation, with a cost exponential in `r`. -/
theorem IsGeneratedBy.test_energy (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hd : S.DistGE (s + 1)) (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p)
    (hk : 3 * p * ((1 + s * δ * (t * w - 1)) * r + 3 * (t * w) * b) ≤ S.numLogical)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (z : κ → F2) :
    TestAgainst ρ (QCode.spreadStates ι η F2 s t)
      (∑ y with b < hammingDist z y, syndromeProb G ρ y) (1 / (2 : ℝ) ^ r) := by
  classical
  refine test_of_syndrome hG.isHermitian hG.commute hρ ht
    (fun y => hammingDist z y ≤ b) ?_ fun U hu x => ?_
  · simp only [not_le, le_refl]
  · rw [le_div_iff₀' (by positivity)]
    exact (hG.data_energy_converse hw hδ hu hd hp x z).2 r b hk

/-- **Expected cost of feedback for sparse code preparation.**
At zero threshold and target signs, `m` lower bounds the probability
of the code space on accepted runs. The input to the test is the
actual output, with no assumption about the state inside the band. -/
theorem IsGeneratedBy.energy_feedback {d : Ω → ℕ} {a m : ℝ}
    {τ : Ω → Matrix (ι → F2) (ι → F2) ℂ} (hG : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w) (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ)
    (hd : S.DistGE (s + 1)) (hp : 6 * (1 + s * δ * (t * w - 1)) ≤ 2 ^ p)
    (hk : 3 * p * ((1 + s * δ * (t * w - 1)) * r + 3 * (t * w) * b) ≤ S.numLogical)
    (out : FeedbackOutput ρ (QCode.spreadStates ι η F2 s t) τ d a)
    (z : κ → F2) (hm : 0 ≤ m) (hm' : m ≤ ∑ y with hammingDist z y ≤ b, syndromeProb G ρ y) :
    m * log (a * m * 2 ^ r) ≤ H (responseProb τ a) +
      2 * ∑ i, responseProb τ a i * log (d i) := by
  have ht := hG.test_energy (η := η) hw hδ hd hp hk out.posSemidef out.normalized z
  rw [show a * m * 2 ^ r = a * m / (1 / 2 ^ r) by rw [one_div, div_inv_eq_mul]]
  refine ht.feedback_entropy out hm ?_ (by positivity)
  have he := sum_filter_add_sum_filter_not univ (fun y => hammingDist z y ≤ b)
    (syndromeProb G ρ)
  simp only [not_le, sum_syndromeProb hG.isHermitian hG.commute out.normalized] at he
  rw [show traceDistance ρ ρ = 0 by simp [Matrix.traceDistance], sub_zero]
  exact hm'.trans (le_sub_iff_add_le.2 he.le)

end StabCode
