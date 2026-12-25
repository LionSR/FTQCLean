/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MinWeightUnion

/-!
# The output law of a decoded circuit and the failure probability of its decoder

Let `c` be a noisy flat circuit with detectors that are deterministic without noise, and let `dec`
be any decoder that returns corrections with the right syndrome. The total variation distance of the
decoded output law from the noiseless law is at most the probability that the residual error flips
an observable (`tvDist_mixedDecodedOutLaw_le`). A bound for the failure probability of a decoder on
the detector error model is therefore a bound for the output of the quantum circuit itself, for
every decoder and every distribution of the faults.

## Main definitions

* `ComposableFT.failProb`: the probability that the residual error flips an observable.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace ComposableFT

/-- The probability, for the distribution `w` of the fault path, that the fault path and the
correction of the decoder together flip an observable. -/
noncomputable def failProb {D O ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    [Fintype O] [DecidableEq O] {P : DistProblem D O ι} (dec : Decoder P) (w : Finset ι → ℝ) : ℝ :=
  ∑ E with P.L *ᵥ (F2.indicator E + dec.decode (P.H *ᵥ F2.indicator E)) ≠ 0, w E

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **The output law of a decoded circuit**: if the detectors are deterministic, the decoded law is
within the failure probability of the noiseless law of the observables in total variation. -/
theorem tvDist_mixedDecodedOutLaw_le (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsConsistent)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ d₀)) {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E)
    (hw1 : ∑ E, w E = 1) :
    statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ d₀)) ≤
      failProb dec w :=
  tvDist_mixture_le_pred hw0 hw1
    (fun E => isProbDist_decodedOutLaw_random c δ Λ dec ρ d₀ hz hπ (F2.indicator E))
    (isProbDist_liftIdeal hπ) _
    fun _ hE => decodedOutLaw_eq_liftIdeal_of_success c δ Λ dec ρ d₀ hz _ (hdec _) (not_not.1 hE)

/-- The output law of a decoded circuit whose detectors and observables are all deterministic: up to
the failure probability, the output is `o₀` with certainty. -/
theorem tvDist_mixedDecodedOutLaw_le_of_det (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsConsistent)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    statDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (PostSelect.dirac (some o₀)) ≤
      failProb dec w := by
  have h : cleanObsLaw c δ ρ d₀ = PostSelect.dirac o₀ := by
    funext o
    rw [cleanObsLaw, hdet]
    simp [PostSelect.dirac]
  rw [← liftIdeal_delta, ← h]
  refine tvDist_mixedDecodedOutLaw_le c δ Λ hdec ρ d₀ (fun d o hd => ?_)
    (h ▸ isProbDist_delta o₀) hw0 hw1
  rw [hdet, ite_eq_right fun h => hd (congrArg Prod.fst h)]

end ComposableFT
