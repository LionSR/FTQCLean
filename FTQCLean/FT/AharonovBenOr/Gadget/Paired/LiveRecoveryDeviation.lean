/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.LiveRecoveryTraceNorm
import FTQCLean.FT.Location.KrausRecordDeviation

/-!
# Comparing native recovery continuations on a retained record

Actual and comparison recoveries share a physical SUM and aligned raw
outcome labels. The amplitude Gram estimate has to be proved from the
chosen noise model; this module exposes it as a condition, not a conclusion.
-/

open Matrix Finset
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets RecoveryLaneFault
open JointExtractionFault JointPhaseExtractionFault KrausRecordTraceNorm

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p

variable {H T₀ J V R F : Type} [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  [Finite R] [DecidableEq R]
  {order : List I} {K : SUMClock I p order → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance liveDeviationEnv : Fintype Env := inferInstance
noncomputable local instance liveDeviationEnvPair : Fintype (Env × Env) := inferInstance
noncomputable local instance liveDeviationLabel : Fintype Label := inferInstance

/-- Compare the two native recovery pairs at one existing live prefix.
No classical outcome is erased or independently redrawn. -/
theorem nativeSuccessor_outcomeTraceNorm_deviation_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : NativeKrausPattern (addressedSUM (p := p) order) K)
    (M N M₀ N₀ : P.Outcome → Label → Matrix ((Env × Env) × U) U ℂ)
    (hM : ∀ a, ∑ j, (M a j)ᴴ * M a j = 1) (hN : ∀ a, ∑ j, (N a j)ᴴ * N a j = 1)
    (hM₀ : ∀ a, ∑ j, (M₀ a j)ᴴ * M₀ a j = 1)
    (hN₀ : ∀ a, ∑ j, (N₀ a j)ᴴ * N₀ a j = 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hGram : (∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      (successorOperator P M N t - successorOperator P M₀ N₀ t)ᴴ *
        (successorOperator P M N t - successorOperator P M₀ N₀ t)) ≤
      ((δ ^ 2 : ℝ) : ℂ) • 1)
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) :
    (∑ t : P.Outcome × Label × Label × (Env × Env) × (Env × Env),
      let A := referenced e e (successorOperator P M N t)
      let B := referenced e e (successorOperator P M₀ N₀ t)
      traceNorm (A * X * Aᴴ - B * X * Bᴴ)) ≤ 2 * δ * traceNorm X :=
  referenced_sum_outcome_traceNorm_deviation_le _ _
    (successorOperator_complete P M N hM hN) (successorOperator_complete P M₀ N₀ hM₀ hN₀)
    hδ hGram e e X hX

variable [Fintype F]

/-- Retain the joint prefix history, allowing different amplitude budgets
on different histories. A rare prefix carries its own actual input weight. -/
theorem nativeSuccessor_allPrefixTraceNorm_deviation_le {n : ℕ} (e : Fin n ≃ R × W)
    (P : F → NativeKrausPattern (addressedSUM (p := p) order) K)
    (N N₀ : Bool → Label → Matrix ((Env × Env) × U) U ℂ)
    (hN : ∀ j, ∑ l, (N j l)ᴴ * N j l = 1) (hN₀ : ∀ j, ∑ l, (N₀ j l)ᴴ * N₀ j l = 1)
    (δ : F → ℝ) (hδ : ∀ a, 0 ≤ δ a)
    (hGram : ∀ a, (∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let D := successorOperator (P a) (fun _ => N false) (fun _ => N true) t -
        successorOperator (P a) (fun _ => N₀ false) (fun _ => N₀ true) t
      Dᴴ * D) ≤ ((δ a ^ 2 : ℝ) : ℂ) • 1)
    (X : F → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ a, (X a).IsHermitian) :
    (∑ a, ∑ t : (P a).Outcome × Label × Label × (Env × Env) × (Env × Env),
      let A := referenced e e (successorOperator (P a) (fun _ => N false) (fun _ => N true) t)
      let B := referenced e e (successorOperator (P a) (fun _ => N₀ false) (fun _ => N₀ true) t)
      traceNorm (A * X a * Aᴴ - B * X a * Bᴴ)) ≤ ∑ a, 2 * δ a * traceNorm (X a) :=
  sum_le_sum fun a _ => nativeSuccessor_outcomeTraceNorm_deviation_le e (P a) _ _ _ _
    (fun _ => hN false) (fun _ => hN true) (fun _ => hN₀ false) (fun _ => hN₀ true)
    (hδ a) (hGram a) (X a) (hX a)

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
