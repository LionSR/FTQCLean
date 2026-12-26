/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.DecoderLaw
import FTQCLean.FT.ThresholdTheorem

/-!
# The noiseless law of the observables at a fixed detector record

The law of the observables of a circuit without faults, with the detectors at a given record `d₀`
(`ComposableFT.cleanObsLawAt`), and the decoded law of a circuit whose detectors are deterministic.
If the detectors are at `d₀` with certainty, `cleanObsLawAt` is the noiseless law
`ComposableFT.cleanObsLaw` of `FTQCLean.FT.DecoderLaw` (`ComposableFT.cleanObsLawAt_eq`).

## Main definitions

* `ComposableFT.cleanObsLawAt`: the noiseless law of the observables with the detectors at `d₀`.

## Main results

* `ComposableFT.decodedOutLaw_eq_of_detDet`: the decoded law for one fault, with deterministic
  detectors.
* `ComposableFT.isProbDist_cleanDetObsProb`, `ComposableFT.isProbDist_cleanObsLawAt`: the clean
  laws are probability distributions.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace ComposableFT

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- The noiseless law of the observables, with the detectors at `d₀`. -/
noncomputable def cleanObsLawAt (c : FlatCircuit Q) (δ : DetectorData c D O)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) : (O → F2) → ℝ :=
  fun o => FlatCircuit.cleanDetObsProb c δ ρ (d₀, o)

theorem add_add_cancel_F2 {α : Type*} (a b : α → F2) : a + b + b = a := by
  rw [add_assoc, F2.vec_add_self, add_zero]

/-- **The decoded law for one fault, with deterministic detectors**: the observables keep their
clean law, shifted by the fault and corrected by the decoder. -/
theorem decodedOutLaw_eq_of_detDet (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (f : Λ.Mech → F2) (y : Option (O → F2)) :
    decodedOutLaw c δ Λ dec d₀ ρ f y =
      ∑ o, cleanObsLawAt c δ ρ d₀ (o + (dem c δ Λ).L *ᵥ f) *
        (if decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) = y then 1 else 0) := by
  rw [decodedOutLaw, noisyDecodedReadout, outcomeProb_comp_eq_pushforward]
  unfold pushforward
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single (d₀ + (dem c δ Λ).H *ᵥ f)]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, add_add_cancel_F2]
    unfold cleanObsLawAt
    split_ifs <;> simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, hz _ _ fun h => hd ?_]
    · simp
    · rw [← h, add_add_cancel_F2]
  · intro h
    exact absurd (mem_univ _) h

/-- The decoded law of one fault is a probability distribution when the clean law of the
observables is. -/
theorem isProbDist_decodedOutLaw_random (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLawAt c δ ρ d₀)) (f : Λ.Mech → F2) :
    IsProbDist (decodedOutLaw c δ Λ dec d₀ ρ f) where
  nonneg y := by
    rw [decodedOutLaw_eq_of_detDet c δ Λ dec ρ d₀ hz]
    exact sum_nonneg fun o _ => mul_nonneg (hπ.nonneg _) (by split_ifs <;> norm_num)
  sum_eq_one := by
    simp only [decodedOutLaw_eq_of_detDet c δ Λ dec ρ d₀ hz]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Finset.sum_ite_eq, mem_univ, ↓reduceIte, mul_one]
    rw [← hπ.sum_eq_one]
    exact Fintype.sum_equiv (Equiv.addRight ((dem c δ Λ).L *ᵥ f)) _ _ fun _ => rfl

/-- The clean detector-observable law of a measurement-Hermitian circuit on a normalized pure
state is a probability distribution. -/
theorem isProbDist_cleanDetObsProb (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) {ψ : (Q → F2) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsProbDist (FlatCircuit.cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ))) where
  nonneg x := by
    rw [FlatCircuit.cleanDetObsProb, Circuit.outcomeProb]
    refine sum_nonneg fun p _ => ?_
    rw [Circuit.prob_vecMulVec]
    exact sum_nonneg fun _ _ => sq_nonneg _
  sum_eq_one := by
    have htr := FTQCLean.Semantics.sum_outcomeProb_eq_trace StabGate.ev
      (FlatCircuit.toQICCircuit c) (FlatCircuit.toQICCircuit_forall_isTP c hc)
      (FlatCircuit.cleanDetObsReadout c δ) (Matrix.vecMulVec ψ (star ψ))
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hnorm, Complex.one_re] at htr
    exact htr

/-- With the detectors at `d₀` with certainty, the clean law of the observables is a probability
distribution. -/
theorem isProbDist_cleanObsLawAt (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) {ψ : (Q → F2) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ →
      FlatCircuit.cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) (d, o) = 0) :
    IsProbDist (cleanObsLawAt c δ (Matrix.vecMulVec ψ (star ψ)) d₀) where
  nonneg o := (isProbDist_cleanDetObsProb c hc δ hnorm).nonneg _
  sum_eq_one := by
    rw [← (isProbDist_cleanDetObsProb c hc δ hnorm).sum_eq_one, Fintype.sum_prod_type,
      Finset.sum_eq_single d₀ (fun d _ hd => Finset.sum_eq_zero fun o _ => hz d o hd)
        (fun h => absurd (mem_univ _) h)]
    rfl


/-- With the detectors at `d₀` with certainty, the law of the observables at `d₀` is the noiseless
law of the observables. -/
theorem cleanObsLawAt_eq {c : FlatCircuit Q} {δ : DetectorData c D O}
    {ρ : Matrix (Q → F2) (Q → F2) ℂ} {d₀ : D → F2}
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0) :
    cleanObsLawAt c δ ρ d₀ = cleanObsLaw c δ ρ :=
  funext fun o => (cleanObsLaw_apply hz o).symm

end ComposableFT
