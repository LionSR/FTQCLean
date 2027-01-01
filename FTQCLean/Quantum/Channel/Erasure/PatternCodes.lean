/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.PatternTensor
import FTQCLean.Quantum.Code.ErasureRecovery

/-!
# Capacity codes for parallel erasure patterns

Transport arbitrary encoders and decoders on a flattened array to
the tensor-power channel without changing the logical channel.
-/

open Finset Capacity

namespace PatternLoss

variable {ι Ω α : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype α] [DecidableEq α]
  (X : Ω → Finset ι) {u : Ω → ℝ} {m M : ℕ}
  {U : KrausFamily (Fin M) (ι × Fin m → α)}
  {V : KrausFamily (ι × Fin m → Option α) (Fin M)}

/-- Give the array coordinates in tensor-power order. -/
noncomputable def parallelCode (u : Ω → ℝ) (he : U.IsTP) (hd : V.IsTP) :
    CapacityCode (channel (α := α) X u) m M where
  enc := U.reindex (Equiv.refl _) (flatten ι (Fin m) α)
  dec := V.reindex (flatten ι (Fin m) (Option α)) (Equiv.refl _)
  isTP_enc := he.reindex _ _
  isTP_dec := hd.reindex _ _

theorem parallelCode_channel (hp : ∀ a, 0 ≤ u a) (he : U.IsTP) (hd : V.IsTP) :
    (parallelCode X u he hd).channel =
      V.map ∘ₗ
        (channel (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u)).map ∘ₗ U.map := by
  rw [CapacityCode.channel, parallelCode, KrausFamily.tensorPow, map_pi_channel _ X hp]
  refine LinearMap.ext fun ρ => ?_
  simp only [LinearMap.comp_apply, KrausFamily.map_reindex_eq,
    IndependentNoise.reindexConj_apply]
  rfl

theorem parallelCode_fidelity (hp : ∀ a, 0 ≤ u a) (he : U.IsTP) (hd : V.IsTP) :
    (parallelCode X u he hd).fidelity =
      fidelity (parallel (Fin m) X) (DiscreteEntropy.iid (M := Fin m) u) U V := by
  rw [CapacityCode.fidelity, parallelCode_channel X hp]
  rfl

end PatternLoss
