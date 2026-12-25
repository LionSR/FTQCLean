/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdTheorem

/-!
# The converse of the threshold bound: minimum-weight decoding fails on half a logical

The threshold theorems bound the decoded total-variation error by a sum over fault paths whose
weight is at least half the distance. This file proves the matching lower bound: if a fault path
`e` is completed to a nontrivial logical operator by a set `c` of fewer than half the distance
`D` faults, then the minimum-weight decoder corrects `e` into a logical error. Whenever the clean
detectors and observables are deterministic, every such fault path therefore contributes its full
weight to the decoded error, so the decoded law is at least that weight away from the ideal law.

## Main results

* `Decoder.IsMinWeight.L_mulVec_residual_ne_zero`: minimum-weight decoding leaves a logical
  residual on half a logical.
* `MinWeightConverse.decodeDetObs_ne_of_half`: the decoded outcome is wrong on half a logical.
* `MinWeightConverse.le_tvDist_mixedLaw_delta`: a mixture of point masses is at least the weight
  of its wrong components away from the right point mass.
* `MinWeightConverse.le_tvDist_mixedDecodedOutLaw_of_half`: **the converse bound**: the decoded
  output law of a deterministic circuit is at least the weight of its half-logical fault paths
  away from the ideal law.
-/

open Finset Matrix

theorem F2.indicator_add_indicator {ι : Type*} [DecidableEq ι] {A B : Finset ι}
    (h : Disjoint A B) : F2.indicator A + F2.indicator B = F2.indicator (A ∪ B) := by
  funext i
  simp only [Pi.add_apply, F2.indicator_apply, mem_union]
  by_cases hA : i ∈ A
  · have hB : i ∉ B := Finset.disjoint_left.1 h hA
    simp [hA, hB]
  · simp [hA]

namespace MinWeightConverse

variable {ι : Type*}

theorem add_eq_zero_vec {x y : ι → F2} (h : x + y = 0) : y = x := by
  have key : ∀ a b : F2, a + b = 0 → b = a := by decide
  exact funext fun i => key _ _ (congrFun h i)

theorem add_add_cancel_left_vec (x y : ι → F2) : x + y + x = y := by
  have key : ∀ a b : F2, a + b + a = b := by decide
  exact funext fun i => key _ _

theorem add_add_add_cancel_vec (e c g : ι → F2) : e + c + (e + g) = c + g := by
  have key : ∀ a b u : F2, a + b + (a + u) = b + u := by decide
  exact funext fun i => key _ _ _

end MinWeightConverse

open MinWeightConverse

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]

/-- **Minimum-weight decoding fails on half a logical.** If the fault path `e` is completed to a
nontrivial logical operator `e + c` by fewer than half the distance (`2 |c| < D`), the residual
`e + dec (H e)` of the minimum-weight decoder flips an observable. -/
theorem Decoder.IsMinWeight.L_mulVec_residual_ne_zero {P : DistProblem Con Obs ι}
    {dec : Decoder P} (hmin : dec.IsMinWeight) {D : ℕ} (hd : P.DistGE D) {e c : ι → F2}
    (hlog : P.IsLogical (e + c)) (hc : 2 * hammingNorm c < D) :
    P.L *ᵥ (e + dec.decode (P.H *ᵥ e)) ≠ 0 := by
  intro hL
  set g := dec.decode (P.H *ᵥ e) with hg
  have hHc : P.H *ᵥ c = P.H *ᵥ e := by
    have h0 := hlog.1
    rw [mulVec_add] at h0
    exact add_eq_zero_vec h0
  have hHg : P.H *ᵥ g = P.H *ᵥ e := hmin.1 e
  have hgc : hammingNorm g ≤ hammingNorm c := hmin.2 e c hHc
  have hlog' : P.IsLogical (c + g) := by
    refine ⟨?_, ?_⟩
    · rw [mulVec_add, hHc, hHg]
      have key : ∀ a : F2, a + a = 0 := by decide
      exact funext fun i => key _
    · rw [← add_add_add_cancel_vec e c g, mulVec_add, hL, add_zero]
      exact hlog.2
  have h1 := hd _ hlog'
  have h2 := hammingNorm_add_le c g
  omega

namespace MinWeightConverse

open ComposableFT

/-- **The decoded outcome is wrong on half a logical**: on the observed outcome
`(d₀ + H e, o₀ + L e)` of a clean deterministic outcome `(d₀, o₀)` corrupted by the fault path
`e`, the minimum-weight decoder does not return `o₀`. -/
theorem decodeDetObs_ne_of_half {D O : Type*} [Fintype D] [Fintype O] [DecidableEq D]
    (P : DistProblem D O ι) {dec : Decoder P} (hmin : dec.IsMinWeight) {N : ℕ}
    (hd : P.DistGE N) (d₀ : D → F2) (o₀ : O → F2) {e c : ι → F2}
    (hlog : P.IsLogical (e + c)) (hc : 2 * hammingNorm c < N) :
    decodeDetObs P dec d₀ (d₀ + P.H *ᵥ e, o₀ + P.L *ᵥ e) ≠ some o₀ := by
  have hs : d₀ + P.H *ᵥ e + d₀ = P.H *ᵥ e := add_add_cancel_left_vec _ _
  unfold decodeDetObs
  simp only [hs, hmin.1 e, ↓reduceIte]
  intro h
  apply hmin.L_mulVec_residual_ne_zero hd hlog hc
  have h' := Option.some.inj h
  rw [mulVec_add]
  rw [add_assoc] at h'
  have key : ∀ a b : F2, a + b = a → b = 0 := by decide
  exact funext fun i => key _ _ (congrFun h' i)

/-- **A mixture of point masses is far from a point mass**: if the mixture weights sum to one,
the mixture is at least the weight of the components `E ∈ B` whose point is not `x₀` away from
the point mass at `x₀`. -/
theorem le_tvDist_mixedLaw_delta {Ω Out : Type*} [Fintype Ω] [Fintype Out] [DecidableEq Out]
    {w : Finset Ω → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1)
    (y : Finset Ω → Option Out) (x₀ : Option Out) (B : Finset (Finset Ω))
    (hB : ∀ E ∈ B, y E ≠ x₀) :
    ∑ E ∈ B, w E ≤ tvDist (mixedLaw w fun E => delta (y E)) (delta x₀) := by
  set μ := mixedLaw w fun E => delta (y E) with hμ
  have hsum : ∑ x, μ x = 1 := by
    simp only [hμ, mixedLaw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    simp [delta, hw1]
  have hpt : ∀ x, (if x = x₀ then delta x₀ x - μ x else μ x - delta x₀ x) =
      μ x + (if x = x₀ then 1 - 2 * μ x₀ else 0) := by
    intro x
    split_ifs with h
    · subst h; simp [delta]; ring
    · simp [delta, h]
  have hlow : 2 * (1 - μ x₀) ≤ ∑ x, |μ x - delta x₀ x| := by
    calc 2 * (1 - μ x₀) = ∑ x, (if x = x₀ then delta x₀ x - μ x else μ x - delta x₀ x) := by
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, hsum, Finset.sum_ite_eq']
          simp only [mem_univ, ite_true]
          ring
      _ ≤ ∑ x, |μ x - delta x₀ x| := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs
          · rw [abs_sub_comm]; exact le_abs_self _
          · exact le_abs_self _
  have hμ0 : 1 - μ x₀ = ∑ E, w E * (1 - delta (y E) x₀) := by
    simp only [hμ, mixedLaw, mul_sub, mul_one, Finset.sum_sub_distrib, hw1]
  have hB' : ∑ E ∈ B, w E ≤ 1 - μ x₀ := by
    rw [hμ0]
    calc ∑ E ∈ B, w E = ∑ E ∈ B, w E * (1 - delta (y E) x₀) := by
          refine Finset.sum_congr rfl fun E hE => ?_
          rw [delta_of_ne (Ne.symm (hB E hE)), sub_zero, mul_one]
      _ ≤ ∑ E, w E * (1 - delta (y E) x₀) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun E _ _ => ?_
          refine mul_nonneg (hw0 E) ?_
          unfold delta
          split_ifs <;> norm_num
  unfold tvDist
  linarith

open FTQCLean.Semantics

/-- If the clean circuit has the deterministic outcome `(d₀, o₀)`, the decoded output law of a
distribution of fault paths is a mixture of point masses, one decoded outcome per fault path. -/
theorem mixedDecodedOutLaw_eq_of_det {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c) (dec : Decoder (dem c δ Λ))
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    (w : Finset Λ.Mech → ℝ) :
    mixedDecodedOutLaw c δ Λ dec d₀ ρ w = mixedLaw w fun E => delta (decodeDetObs (dem c δ Λ) dec d₀
      (d₀ + (dem c δ Λ).H *ᵥ F2.indicator E, o₀ + (dem c δ Λ).L *ᵥ F2.indicator E)) := by
  unfold mixedDecodedOutLaw
  exact congrArg (mixedLaw w)
    (funext fun E => decodedOutLaw_eq_delta_of_det c δ Λ dec ρ d₀ o₀ hdet _)

/-- **The converse of the threshold bound.** If the clean circuit has the deterministic outcome
`(d₀, o₀)` on `ρ`, the detector error model has distance at least `N` and the decoder is
minimum-weight, then for every distribution `w` of fault paths and every family `B` of fault
paths that are each completed to a nontrivial logical by fewer than `N / 2` faults, the decoded
output law is at least the total weight of `B` away from the ideal law. -/
theorem le_tvDist_mixedDecodedOutLaw_of_half {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O]
    (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    {dec : Decoder (dem c δ Λ)} (hmin : dec.IsMinWeight) {N : ℕ} (hd : (dem c δ Λ).DistGE N)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1)
    (B : Finset (Finset Λ.Mech))
    (hB : ∀ E ∈ B, ∃ c' : Λ.Mech → F2,
      (dem c δ Λ).IsLogical (F2.indicator E + c') ∧ 2 * hammingNorm c' < N) :
    ∑ E ∈ B, w E ≤ tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (delta o₀)) := by
  rw [liftIdeal_delta, mixedDecodedOutLaw_eq_of_det c δ Λ dec ρ d₀ o₀ hdet]
  refine le_tvDist_mixedLaw_delta hw0 hw1 _ _ B fun E hE => ?_
  obtain ⟨c', hlog, hc'⟩ := hB E hE
  exact decodeDetObs_ne_of_half _ hmin hd d₀ o₀ hlog hc'

end MinWeightConverse
