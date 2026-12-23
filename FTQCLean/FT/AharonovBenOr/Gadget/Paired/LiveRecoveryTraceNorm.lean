/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryContinuation
import FTQCLean.FT.Location.KrausRecordTraceNorm

/-!
# Native live recovery on signed reference states

At each retained prefix history the actual outcome-dependent physical SUM
and both noisy recoveries are one complete recorded instrument. Its new
records are kept when computing the reference-extended trace norm, and its
input is the already available live block, not a second run of the prefix.
-/

open Matrix Finset
open scoped BigOperators Matrix Kronecker

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveTraceEnv : Fintype Env := inferInstance
noncomputable local instance liveTraceEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance liveTraceLabel : Fintype Label := inferInstance

/-- The matrix used in the trace-norm estimate is the same operation as
the native reference-sliced ket evolution, merely reindexed. -/
theorem referenced_mulVec_eq_onPair {n : ℕ} (e : Fin n ≃ R × W) (M : Matrix W W ℂ)
    (ψ : R × W → ℂ) :
    (referenced e e M) *ᵥ (ψ ∘ e) = (onPair M ψ) ∘ e := by
  let _ : Fintype R := Fintype.ofFinite R
  have hc : (ψ ∘ e) ∘ e.symm = ψ := by
    funext x
    simp
  rw [referenced, Matrix.submatrix_mulVec_equiv, hc, onPair_eq_tensor]

/-- A fixed prefix history selects an actual native SUM. Its fresh
outcome selects the two live recovery instruments. -/
theorem nativeSuccessor_outcomeTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M N : P.Outcome → Label → Matrix ((Env × Env) × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1) (hN : ∀ a, ∑ j, (N a j)ᴴ * N a j = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    ∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      traceNorm (referenced e e (successorOperator P M N t) * X *
        (referenced e e (successorOperator P M N t))ᴴ) ≤ traceNorm X :=
  referenced_sum_outcome_traceNorm_le
    (successorOperator P M N) (successorOperator_complete P M N hM hN) e e X hX

variable [Fintype F]

/-- At the input of the suffix, there is a separate Hermitian
quantum-reference block for each actual prefix history. Each block
undergoes one native continuation, with no reset of that history. -/
theorem nativeSuccessor_allPrefixTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X : F → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ a, (X a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      traceNorm (L * X a * Lᴴ)) ≤ ∑ a, traceNorm (X a) :=
  sum_le_sum fun a _ => nativeSuccessor_outcomeTraceNorm_le e (P a) _ _
    (fun _ => hN false) (fun _ => hN true) (X a) (hX a)

/-- The same actual continuation is nonexpanding on differences
of reference states at every prefix, not just on a density input.
The two inputs must use the same prefix labels and physical families. -/
theorem nativeSuccessor_allPrefixTraceDistance_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X Y : F → Matrix (Fin n) (Fin n) ℂ)
    (hX : ∀ a, (X a).IsHermitian) (hY : ∀ a, (Y a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      traceNorm (L * X a * Lᴴ - L * Y a * Lᴴ)) ≤ ∑ a, traceNorm (X a - Y a) := by
  simpa only [Matrix.mul_sub, Matrix.sub_mul] using
    nativeSuccessor_allPrefixTraceNorm_le e P N hN (fun a => X a - Y a)
      (fun a => (hX a).sub (hY a))

/-- Viewed from before the prefix, multiply its actual Kraus factor
once and retain the whole dependent record. -/
theorem continuedLiveOperator_outcomeTraceNorm_le {n : ℕ} (e : Fin n ≃ R × W)
    (C : F → Matrix W W ℂ)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hC : ∑ a, (C a)ᴴ * C a = 1) (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (∑ t : Σ a, (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let L := referenced e e (continuedLiveOperator C P N t.1 t.2)
      traceNorm (L * X * Lᴴ)) ≤ traceNorm X :=
  referenced_sum_outcome_traceNorm_le _
    (continuedLiveOperator_complete C P N hC hN) e e X hX

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
