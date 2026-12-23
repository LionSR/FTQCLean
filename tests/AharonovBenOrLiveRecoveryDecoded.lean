/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.LiveRecoveryDecoded
/-! # Regression checks for the native continuation observation. -/

open Matrix Finset
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.NativeCleanStack
open FTQCLean.Location.DecodedCutSpan

noncomputable section

/-- Keeping no physical history contributes zero, not a renormalized state. -/
example {X Y E H : Type} [Fintype X] [Fintype Y] [Fintype E]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1) (u v : H → Y → ℂ) :
    (∑ h ∈ (∅ : Finset H), crossGram (M (u h)) (M (v h))) =
      (0 : ℂ) • dyad ψ ψ := by
  simpa only [Finset.sum_empty] using
    sum_observed_eq_trace_smul M hM ψ hψ ∅ u v (by simp) (by simp)

/-- An individual record of weight one quarter contributes one quarter. -/
example {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1) (u : Y → ℂ) (hu : M u ∈ ray ψ)
    (ht : (dyad u u).trace = 1 / 4) :
    crossGram (M u) (M u) = (1 / 4 : ℂ) • dyad ψ ψ := by
  simpa only [Finset.sum_singleton, ht] using sum_observed_eq_trace_smul M hM ψ hψ
    ({()} : Finset Unit) (fun _ => u) (fun _ => u) (fun _ _ => hu) (fun _ _ => hu)

/-- Cross terms retain complex phases, not just diagonal likelihood. -/
example {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1) (u v : Y → ℂ)
    (hu : M u ∈ ray ψ) (hv : M v ∈ ray ψ)
    (ht : (dyad u v).trace = -Complex.I) :
    crossGram (M u) (M v) = (-Complex.I) • dyad ψ ψ := by
  simpa only [Finset.sum_singleton, ht] using sum_observed_eq_trace_smul M hM ψ hψ
    ({()} : Finset Unit) (fun _ => u) (fun _ => v) (fun _ _ => hu) (fun _ _ => hv)

/-- A different history index is allowed in the compared hybrid. -/
example {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
    (M : (Y → ℂ) →ₗ[ℂ] (X × E → ℂ))
    (hM : ∀ a b, (crossGram (M a) (M b)).trace = (dyad a b).trace)
    (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1)
    (u : Y → ℂ) (f : Bool → Y → ℂ) (hu : M u ∈ ray ψ)
    (hf : ∀ h, M (f h) ∈ ray ψ)
    (hm : (dyad u u).trace = ∑ h : Bool, (dyad (f h) (f h)).trace) :
    crossGram (M u) (M u) = ∑ h : Bool, crossGram (M (f h)) (M (f h)) := by
  simpa only [Finset.sum_singleton] using sum_observed_eq_of_same_weight M hM ψ hψ
    ({()} : Finset Unit) (Finset.univ : Finset Bool) (fun _ => u) (fun _ => u) f f
    (fun _ _ => hu) (fun _ _ => hu) (fun h _ => hf h) (fun h _ => hf h)
    (by simpa only [Finset.sum_singleton] using hm)

/-- Conditional Gram completeness is used with the same reference on
both sides of the physical dyads. -/
example {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]
    (u v : R × TwoBlockSumBoundary.WordPair I p → ℂ) :
    (∑ _j : Unit, (dyad (TwoBlockSumBoundary.onPair 1 u)
      (TwoBlockSumBoundary.onPair 1 v)).trace) = (dyad u v).trace := by
  exact sum_onPair_trace_dyad (fun _ : Unit => 1) (by simp) u v

/-- Observation on the second active word does not change codeword mass. -/
example {I R : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] [Fintype R]
    (α : I → ZMod p) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (ψ : R × (ZMod p × ZMod p) → ℂ) :
    (dyad (NativeEncodedCut.pairCutKet true α hα d ψ)
      (NativeEncodedCut.pairCutKet true α hα d ψ)).trace =
    (dyad (TwoBlockSumBoundary.encodedPair α hα d ψ)
      (TwoBlockSumBoundary.encodedPair α hα d ψ)).trace :=
  pairCutKet_true_trace α hα d ψ

/-- A trace-one ray has a nonzero component even for an arbitrary reference. -/
example {X : Type} [Fintype X] (ψ : X → ℂ) (hψ : (dyad ψ ψ).trace = 1) :
    ∃ k, ψ k ≠ 0 := exists_nonzero_of_trace_dyad ψ hψ

end
