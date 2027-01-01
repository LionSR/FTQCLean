/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.DecoderFailure

/-!
# The output law of a decoded circuit and the failure probability of its decoder

Let `c` be a noisy flat circuit whose detectors have the value `d₀` with certainty without noise.
The observables may be random, as in a logical measurement of a generic logical state. Under Pauli
faults the record of detectors and observables is the noiseless one shifted by the image of the
fault in the detector error model (`FlatCircuit.noisyDetObs_outcomeProb_eq`). So the decoded
observables have the noiseless law shifted by `L r`, where `r` is the residual of the decoder, and
the decoder aborts if `H r ≠ 0` (`decodedOutLaw_eq`).

Therefore the decoded law is at distance at most the failure probability of the decoder from the
noiseless law of the observables, for every input state (`tvDist_mixedDecodedOutLaw_le`), and at
distance exactly the failure probability if the noiseless observables are deterministic
(`tvDist_mixedDecodedOutLaw_eq`). All bounds for the quantum circuit follow from bounds for
`Decoder.failProb`.

## Main definitions

* `ComposableFT.cleanObsLaw`: the noiseless law of the observables.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace ComposableFT

/-- The probability, for the distribution `w` of the fault path, that the fault path and the
correction of the decoder together flip an observable. -/
noncomputable def failProb {D O ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]
    [Fintype O] [DecidableEq O] {P : DistProblem D O ι} (dec : Decoder P) (w : Finset ι → ℝ) : ℝ :=
  ∑ E with P.L *ᵥ (F2.indicator E + dec.decode (P.H *ᵥ F2.indicator E)) ≠ 0, w E

/-- For a consistent decoder the failure probability `Decoder.failProb` is the probability that
the residual error flips an observable. -/
theorem _root_.Decoder.IsConsistent.failProb_eq_failProb {D O ι : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype D] [Fintype O] [DecidableEq O] {P : DistProblem D O ι}
    {dec : Decoder P} (h : dec.IsConsistent) (w : Finset ι → ℝ) :
    dec.failProb w = failProb dec w :=
  h.failProb_eq

/-- The distance of a distribution from a point mass is the weight of the other points. -/
theorem tvDist_delta {α : Type*} [Fintype α] [DecidableEq α] {μ : α → ℝ} (hμ : IsProbDist μ)
    (a : α) : tvDist μ (pointDistOn a) = 1 - μ a := by
  have h : ∀ x, |μ x - pointDistOn a x| = μ x + if x = a then 1 - 2 * μ a else 0 := by
    intro x
    split_ifs with hx
    · subst hx
      have h1 : μ x ≤ 1 :=
        hμ.sum_eq_one ▸ single_le_sum (fun y _ => hμ.nonneg y) (mem_univ x)
      rw [pointDistOn_self, abs_of_nonpos (by linarith)]
      ring
    · rw [pointDistOn_of_ne hx, sub_zero, abs_of_nonneg (hμ.nonneg x), add_zero]
  simp only [tvDist, h, sum_add_distrib, hμ.sum_eq_one, sum_ite_eq', mem_univ, ↓reduceIte]
  ring

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **The noiseless law of the observables**: the law of the observables of the circuit without
faults on the input `ρ`. -/
noncomputable def cleanObsLaw (c : FlatCircuit Q) (δ : DetectorData c D O)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) : (O → F2) → ℝ :=
  fun o => ∑ d, FlatCircuit.cleanDetObsProb c δ ρ (d, o)

/-- With the detectors at `d₀` with certainty, only the record `d₀` contributes to the noiseless
law of the observables. -/
theorem cleanObsLaw_apply {c : FlatCircuit Q} {δ : DetectorData c D O}
    {ρ : Matrix (Q → F2) (Q → F2) ℂ} {d₀ : D → F2}
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0) (o : O → F2) :
    cleanObsLaw c δ ρ o = FlatCircuit.cleanDetObsProb c δ ρ (d₀, o) :=
  Finset.sum_eq_single d₀ (fun d _ hd => hz d o hd) fun h => absurd (mem_univ _) h

/-- The noiseless law of the observables on a normalized pure state is a probability
distribution. -/
theorem isProbDist_cleanObsLaw (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) {ψ : (Q → F2) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsProbDist (cleanObsLaw c δ (Matrix.vecMulVec ψ (star ψ))) where
  nonneg o := sum_nonneg fun d _ => by
    rw [FlatCircuit.cleanDetObsProb, Circuit.outcomeProb]
    refine sum_nonneg fun p _ => ?_
    rw [Circuit.prob_vecMulVec]
    exact sum_nonneg fun _ _ => sq_nonneg _
  sum_eq_one := by
    have htr := FTQCLean.Semantics.sum_outcomeProb_eq_trace StabGate.ev
      (FlatCircuit.toQICCircuit c) (FlatCircuit.toQICCircuit_forall_isTP c hc)
      (FlatCircuit.cleanDetObsReadout c δ) (Matrix.vecMulVec ψ (star ψ))
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hnorm, Complex.one_re,
      Fintype.sum_prod_type_right] at htr
    exact htr

variable (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
  (dec : Decoder (dem c δ Λ)) {ρ : Matrix (Q → F2) (Q → F2) ℂ} {d₀ : D → F2}

/-- The decoded law for one fault, outcome by outcome: the noiseless law of the observables shifted
by the fault, pushed through the decoder. -/
theorem decodedOutLaw_apply (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (f : Λ.Mech → F2) (y : Option (O → F2)) :
    decodedOutLaw c δ Λ dec d₀ ρ f y =
      ∑ o, cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ f) *
        (if decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) = y then 1 else 0) := by
  rw [decodedOutLaw, noisyDecodedReadout, outcomeProb_comp_eq_fiberWeight, fiberWeight,
    Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single (d₀ + (dem c δ Λ).H *ᵥ f)]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, F2.vec_add_add_cancel, cleanObsLaw_apply hz]
    split_ifs <;> simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, hz _ _ fun h => hd ?_, ite_self]
    rw [← h, F2.vec_add_add_cancel]
  · exact fun h => absurd (mem_univ _) h

/-- **The decoded law for one fault**: the noiseless law of the observables shifted by the flips of
the residual, or an abort if the residual has a syndrome. -/
theorem decodedOutLaw_eq (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (f : Λ.Mech → F2) :
    decodedOutLaw c δ Λ dec d₀ ρ f =
      if (dem c δ Λ).H *ᵥ dec.residual f = 0 then
        liftIdeal fun o => cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ dec.residual f)
      else pointDistOn none := by
  have hs : d₀ + (dem c δ Λ).H *ᵥ f + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm, ← add_assoc, F2.vec_add_self, zero_add]
  have hsum := decodedOutLaw_apply c δ Λ dec hz f
  have hshift := fun g : (O → F2) → ℝ =>
    Fintype.sum_equiv (Equiv.addRight ((dem c δ Λ).L *ᵥ f)) (fun o => g (o + (dem c δ Λ).L *ᵥ f)) g
      fun _ => rfl
  funext y
  rw [hsum y]
  simp only [decodeDetObs, hs, dec.H_residual_eq_zero_iff]
  by_cases hcons : (dem c δ Λ).H *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f) = (dem c δ Λ).H *ᵥ f <;>
    simp only [hcons, ↓reduceIte]
  · cases y with
    | none => simp
    | some o =>
      rw [liftIdeal_some, Finset.sum_eq_single (o + (dem c δ Λ).L *ᵥ
        dec.decode ((dem c δ Λ).H *ᵥ f))]
      · rw [F2.vec_add_add_cancel]
        simp only [↓reduceIte, mul_one, Decoder.residual, mulVec_add, add_assoc,
          add_comm ((dem c δ Λ).L *ᵥ f)]
      · intro o' _ ho'
        rw [ite_eq_right fun h => ho' ?_, mul_zero]
        rw [← Option.some.inj h, F2.vec_add_add_cancel]
      · exact fun h => absurd (mem_univ _) h
  · rw [← Finset.sum_mul, hshift (cleanObsLaw c δ ρ), hπ.sum_eq_one, one_mul]
    cases y <;> simp [pointDistOn]

theorem isProbDist_decodedOutLaw_of_clean
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (f : Λ.Mech → F2) :
    IsProbDist (decodedOutLaw c δ Λ dec d₀ ρ f) := by
  rw [decodedOutLaw_eq c δ Λ dec hz hπ]
  split_ifs
  · refine isProbDist_liftIdeal ⟨fun o => hπ.nonneg _, ?_⟩
    rw [← hπ.sum_eq_one]
    exact Fintype.sum_equiv (Equiv.addRight _) _ _ fun _ => rfl
  · exact isProbDist_pointDistOn _

variable {w : Finset Λ.Mech → ℝ}

/-- **The output law of a decoded circuit** is within the failure probability of the decoder of the
noiseless law of the observables, if the detectors are deterministic. -/
theorem tvDist_mixedDecodedOutLaw_le
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ)) ≤
      dec.failProb w :=
  tvDist_mixture_le_pred hw0 hw1
    (fun E => isProbDist_decodedOutLaw_of_clean c δ Λ dec hz hπ (F2.indicator E))
    (isProbDist_liftIdeal hπ) (fun E => dec.Fails (F2.indicator E)) fun E hE => by
      rw [Decoder.Fails, not_not] at hE
      simp only [decodedOutLaw_eq c δ Λ dec hz hπ, hE.1, hE.2, add_zero, ↓reduceIte]

/-- **The decoded error is the failure probability of the decoder** if the detectors and the
observables are deterministic without noise. -/
theorem tvDist_mixedDecodedOutLaw_eq {o₀ : O → F2}
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hlaw : cleanObsLaw c δ ρ = pointDistOn o₀) (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (pointDistOn (some o₀)) = dec.failProb w := by
  have hπ : IsProbDist (cleanObsLaw c δ ρ) := hlaw ▸ isProbDist_pointDistOn o₀
  have hval : ∀ E : Finset Λ.Mech, decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E) (some o₀) =
      1 - if dec.Fails (F2.indicator E) then 1 else 0 := by
    intro E
    rw [decodedOutLaw_eq c δ Λ dec hz hπ, hlaw]
    by_cases h1 : (dem c δ Λ).H *ᵥ dec.residual (F2.indicator E) = 0 <;>
      by_cases h2 : (dem c δ Λ).L *ᵥ dec.residual (F2.indicator E) = 0 <;>
      simp [Decoder.Fails, h1, h2, pointDistOn]
  rw [mixedDecodedOutLaw, tvDist_delta (isProbDist_mixedLaw hw0 hw1 fun E =>
    isProbDist_decodedOutLaw_of_clean c δ Λ dec hz hπ _)]
  simp only [mixedLaw, hval, mul_sub, mul_one, sum_sub_distrib, hw1,
    mul_ite, mul_zero, sub_sub_cancel, Decoder.failProb, sum_filter]

/-- If the noiseless record is `(d₀, o₀)`, the noiseless law of the observables is the point mass
at `o₀`. -/
theorem cleanObsLaw_eq_delta {o₀ : O → F2}
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0) :
    cleanObsLaw c δ ρ = pointDistOn o₀ := by
  funext o
  rw [cleanObsLaw_apply (d₀ := d₀) fun d o hd => by
    rw [hdet, ite_eq_right fun h => hd (congrArg Prod.fst h)], hdet]
  simp [pointDistOn]


/-- The output law of a decoded circuit whose detectors and observables are all deterministic: up to
the probability that the residual flips an observable, the output is `o₀` with certainty. -/
theorem tvDist_mixedDecodedOutLaw_le_of_det (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsConsistent)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2) (o₀ : O → F2)
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0)
    {w : Finset Λ.Mech → ℝ} (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (pointDistOn (some o₀)) ≤ failProb dec w := by
  rw [← hdec.failProb_eq_failProb]
  exact (tvDist_mixedDecodedOutLaw_eq c δ Λ dec
    (fun d o hd => by rw [hdet, ite_eq_right fun h => hd (congrArg Prod.fst h)])
    (cleanObsLaw_eq_delta c δ hdet) hw0 hw1).le

end ComposableFT
