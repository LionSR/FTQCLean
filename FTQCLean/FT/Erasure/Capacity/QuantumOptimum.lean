/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.CoherentOptimization
import FTQCLean.FT.Erasure.Pattern.ParallelSeparation

/-!
# Exact variational problem for unrestricted erasure coherent information

In one use the maximum of the mean difference of subsystem entropy
deficits is attained. Over tensor powers the supremum of normalized
gains is the regularized coherent information above the uncoded value.
The statements concern coherent information and need no channel coding
theorem for unrestricted inputs.
-/

open Finset Filter Matrix Capacity
open ConditionalMovement.QuantumSSA (ptrR)
open scoped ComplexOrder Topology

namespace PatternLoss

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
  (X : Ω → Finset ι) {u : Ω → ℝ} (hp : ∀ a, 0 ≤ u a) (hu : ∑ a, u a = 1)

include hp hu in
/-- The maximum can be evaluated on a density matrix on the physical
input alone. Both the encoder state and reference in the channel
optimization are unrestricted. -/
theorem inputInfo_max :
    IsGreatest {b | ∃ ρ : Matrix (ι → F2) (ι → F2) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ inputInfo X u ρ = b}
      (chanCohInfo (channel (α := F2) X u)) := by
  classical
  have ht := channel_isTP (α := F2) X hp hu
  constructor
  · obtain ⟨ρ, hρ, h₁, he⟩ := chanCohInfo_attained ht
    obtain ⟨M, ψ, hψ⟩ := exists_pure_ptrR hρ
    have htr : (vecMulVec ψ (star ψ)).trace = 1 := by rw [← trace_ptrR, hψ, h₁]
    refine ⟨ρ, hρ, h₁, ?_⟩
    have ho := outCohInfo_eq X hp ψ htr
    rw [outCohInfo_pure, hψ] at ho
    exact ho.symm.trans he
  rintro _ ⟨ρ, hρ, h₁, rfl⟩
  exact le_csSup (bddAbove_cohInfoValues ht) (inputInfo_mem X hp hρ h₁)

include hp hu in
/-- **All finite powers.** On m independent uses the optimization is
over arbitrary joint inputs on the combined register. -/
theorem coherentGain_max (m : ℕ) :
    IsGreatest {b | ∃ ρ : Matrix (ι × Fin m → F2) (ι × Fin m → F2) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
        coherentGain (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u) ρ = b}
      (chanCohInfo ((channel (α := F2) X u).tensorPow m) -
        m * inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)) := by
  let Y := parallel (Fin m) X
  let v := DiscreteEntropy.iid (M := Fin m) u
  have hv := DiscreteEntropy.sum_iid (M := Fin m) hu
  have h := inputInfo_max Y (DiscreteEntropy.iid_nonneg hp) hv
  have hb := inputInfo_uniform_parallel (Fin m) X hu
  rw [Fintype.card_fin] at hb
  have he : chanCohInfo ((channel (α := F2) X u).tensorPow m) = chanCohInfo
      (channel (α := F2) Y v) := by
    rw [chanCohInfo, KrausFamily.tensorPow, cohInfoValues_pi_channel _ X hp]
    rfl
  rw [he, ← hb]
  constructor
  · obtain ⟨ρ, hρ, ht, hr⟩ := h.1
    exact ⟨ρ, hρ, ht, by rw [← inputInfo_sub_uniform _ hv, hr]⟩
  rintro _ ⟨ρ, hρ, ht, rfl⟩
  rw [← inputInfo_sub_uniform _ hv]
  exact sub_le_sub (h.2 ⟨ρ, hρ, ht, rfl⟩) le_rfl

include hp hu in
/-- **Regularized gain.** The unrestricted benchmark is the supremum
of a concrete family of entropy differences in finite dimensions. -/
theorem coherentGain_lub :
    IsLUB {b | ∃ m : ℕ, 0 < m ∧ ∃ ρ : Matrix (ι × Fin m → F2) (ι × Fin m → F2) ℂ,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧
      coherentGain (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u) ρ / m = b}
      (regCohInfo (channel (α := F2) X u) -
        inputInfo X u (((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)) := by
  have hK := channel_isTP (α := F2) X hp hu
  constructor
  · rintro _ ⟨m, hm, ρ, hρ, ht, rfl⟩
    rw [div_le_iff₀' (by positivity), mul_sub]
    exact ((coherentGain_max X hp hu m).2 ⟨ρ, hρ, ht, rfl⟩).trans
      (sub_le_sub (chanCohInfo_tensorPow_le hK m) le_rfl)
  intro b hb
  refine le_of_tendsto ((tendsto_regCohInfo hK).sub_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  obtain ⟨ρ, hρ, ht, he⟩ := (coherentGain_max X hp hu m).1
  refine hb ⟨m, hm, ρ, hρ, ht, ?_⟩
  rw [he, sub_div, mul_div_cancel_left₀ _ (by positivity)]

end PatternLoss
