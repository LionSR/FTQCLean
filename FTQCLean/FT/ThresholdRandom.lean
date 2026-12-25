/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdTheorem

/-!
# The threshold theorem for random logical outcomes

The threshold theorems of `FT/ThresholdTheorem.lean` compare the decoded output law with a point
mass: they need the logical observables, as well as the detectors, to be deterministic on the
input state. A logical measurement, however, has random outcomes on a generic logical state: the
lattice-surgery measurement of `Z ⊗ Z` on two patches in `|+⟩` gives `±1` with probability `1/2`
each, and on an arbitrary logical state its law is the Born law of `Z ⊗ Z`.

Under Pauli faults the noisy detector-observable record is the clean one shifted by the image of
the fault in the detector error model (`FlatCircuit.noisyDetObs_outcomeProb_eq`), for every input
state. So only the **detectors** need to be deterministic: if the clean detectors are at `d₀` with
certainty and the decoder succeeds on the fault, the decoded observables have exactly the clean
law of the observables (`ComposableFT.cleanObsLaw`), however random. The cluster bound therefore
controls the distance between the decoded law and the noiseless one.

## Main definitions

* `ComposableFT.cleanObsLaw`: the noiseless law of the observables.
* `ComposableFT.decodingError`: the distance of the decoded output from the noiseless law.

## Main results

* `ComposableFT.exists_cleanObsLaw_eq_delta`: the noiseless law of deterministic observables is a
  point mass.
* `ComposableFT.decodedOutLaw_eq_of_detDet`: the decoded law for one fault, with deterministic
  detectors.
* `ComposableFT.decodedOutLaw_eq_liftIdeal_of_success`: a decoded fault with no logical residual
  yields the noiseless law of the observables.
* `ComposableFT.decodedOutLaw_faultTolerant_random`: decoding success gives the noiseless law.
* `ComposableFT.qicCircuit_decoded_tv_le_random_of_ldpc`: **the threshold bound for random
  observables**.
* `ComposableFT.qicCircuit_decoded_tv_le_random`: the same on every code state of a stabilizer
  code on which the detectors are deterministic, with no condition on the observables.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit

namespace ComposableFT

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

/-- If the noiseless circuit gives the detectors `d₀` and the observables `o₀` with certainty, its
law of the observables is the point mass at `o₀`. -/
theorem cleanObsLaw_eq_delta {c : FlatCircuit Q} {δ : DetectorData c D O}
    {ρ : Matrix (Q → F2) (Q → F2) ℂ} {d₀ : D → F2} {o₀ : O → F2}
    (hdet : ∀ x, FlatCircuit.cleanDetObsProb c δ ρ x = if x = (d₀, o₀) then 1 else 0) :
    cleanObsLaw c δ ρ = delta o₀ := by
  funext o
  rw [cleanObsLaw_apply (d₀ := d₀) fun d o hd => by
    rw [hdet, ite_eq_right fun h => hd (congrArg Prod.fst h)], hdet]
  simp [delta]

/-- **The noiseless law of deterministic observables is a point mass**, the same for all states of
the code `S`: every detector and every observable is a deterministic commuting check for `S`. -/
theorem exists_cleanObsLaw_eq_delta (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) (S : StabCode Q) (hdet : δ.IsStateDeterministic S)
    (hcommD : ∀ d : D, FlatCircuit.IsCommutingCheck c (δ.det.row d))
    (hcommO : ∀ o : O, FlatCircuit.IsCommutingCheck c (δ.obs.row o)) :
    ∃ o₀ : O → F2, ∀ {ψ : (Q → F2) → ℂ}, ψ ∈ S.codeSpace → star ψ ⬝ᵥ ψ = 1 →
      cleanObsLaw c δ (Matrix.vecMulVec ψ (star ψ)) = delta o₀ :=
  let ⟨_, o₀, h⟩ :=
    FlatCircuit.cleanDetObsProb_deterministic_of_isStateDeterministic c hc δ S hdet hcommD hcommO
  ⟨o₀, fun hψ hnorm => cleanObsLaw_eq_delta (h hψ hnorm)⟩

/-- **The error of a decoded circuit**: the total-variation distance between the output of the
noisy circuit after decoding (reference syndrome `d₀`, fault paths distributed by `w`) and the
observables of the same circuit without faults. An abort of the decoder counts as an error. -/
noncomputable def decodingError (c : FlatCircuit Q) (δ : DetectorData c D O) (Λ : FaultModel c)
    (dec : Decoder (dem c δ Λ)) (d₀ : D → F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (w : Finset Λ.Mech → ℝ) : ℝ :=
  tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ))

/-- **The decoded law for one fault, with deterministic detectors**: the observables keep their
clean law, shifted by the fault and corrected by the decoder. -/
theorem decodedOutLaw_eq_of_detDet (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (f : Λ.Mech → F2) (y : Option (O → F2)) :
    decodedOutLaw c δ Λ dec d₀ ρ f y =
      ∑ o, cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ f) *
        (if decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) = y then 1 else 0) := by
  rw [decodedOutLaw, noisyDecodedReadout, outcomeProb_comp_eq_pushforward]
  unfold pushforward
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single (d₀ + (dem c δ Λ).H *ᵥ f)]
  · refine Finset.sum_congr rfl fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, F2.vec_add_add_cancel, cleanObsLaw_apply hz]
    split_ifs <;> simp
  · intro d _ hd
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [FlatCircuit.noisyDetObs_outcomeProb_eq, hz _ _ fun h => hd ?_]
    · simp
    · rw [← h, F2.vec_add_add_cancel]
  · intro h
    exact absurd (mem_univ _) h

/-- The decoded law of one fault is a probability distribution when the clean law of the
observables is. -/
theorem isProbDist_decodedOutLaw_random (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ)) (f : Λ.Mech → F2) :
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

/-- **A successfully decoded fault yields the noiseless law.** If the detectors are
deterministic, the decoder is consistent on the syndrome of `f` and the residual
`f + dec (H f)` flips no observable, the decoded law of `f` is the noiseless law of the
observables. -/
theorem decodedOutLaw_eq_liftIdeal_of_success (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) (dec : Decoder (dem c δ Λ)) (ρ : Matrix (Q → F2) (Q → F2) ℂ)
    (d₀ : D → F2) (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (f : Λ.Mech → F2)
    (hcons : (dem c δ Λ).H *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f) = (dem c δ Λ).H *ᵥ f)
    (hlog_zero : (dem c δ Λ).L *ᵥ (f + dec.decode ((dem c δ Λ).H *ᵥ f)) = 0) :
    decodedOutLaw c δ Λ dec d₀ ρ f = liftIdeal (cleanObsLaw c δ ρ) := by
  funext y
  have hs : (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ = (dem c δ Λ).H *ᵥ f := by
    rw [add_comm d₀ ((dem c δ Λ).H *ᵥ f), add_assoc, F2.vec_add_self, add_zero]
  have hL : (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f) = (dem c δ Λ).L *ᵥ f := by
    rw [Matrix.mulVec_add] at hlog_zero
    calc (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f)
        = (dem c δ Λ).L *ᵥ f + ((dem c δ Λ).L *ᵥ f +
            (dem c δ Λ).L *ᵥ dec.decode ((dem c δ Λ).H *ᵥ f)) := by
          rw [← add_assoc, F2.vec_add_self, zero_add]
      _ = (dem c δ Λ).L *ᵥ f := by rw [hlog_zero, add_zero]
  have hdecode : ∀ o, decodeDetObs (dem c δ Λ) dec d₀ (d₀ + (dem c δ Λ).H *ᵥ f, o) =
      some (o + (dem c δ Λ).L *ᵥ f) := by
    intro o
    change (if (dem c δ Λ).H *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀) =
        (d₀ + (dem c δ Λ).H *ᵥ f) + d₀ then
        some (o + (dem c δ Λ).L *ᵥ dec.decode ((d₀ + (dem c δ Λ).H *ᵥ f) + d₀))
      else none) = _
    rw [hs, hcons, ite_eq_left rfl, hL]
  rw [decodedOutLaw_eq_of_detDet c δ Λ dec ρ d₀ hz]
  simp only [hdecode]
  rw [Fintype.sum_equiv (Equiv.addRight ((dem c δ Λ).L *ᵥ f))
    (fun o => cleanObsLaw c δ ρ (o + (dem c δ Λ).L *ᵥ f) *
      if some (o + (dem c δ Λ).L *ᵥ f) = y then 1 else 0)
    (fun o => cleanObsLaw c δ ρ o * if some o = y then 1 else 0) fun _ => rfl]
  cases y with
  | none => simp [liftIdeal]
  | some o' =>
    simp only [Option.some.injEq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ,
      ↓reduceIte, liftIdeal_some]

/-- **Decoding success gives the noiseless law.** For a cluster-halving decoder on a detector
error model of distance at least `d`, every fault support avoiding the half-bad clusters yields
exactly the clean law of the observables, if the detectors are deterministic. -/
theorem decodedOutLaw_faultTolerant_random (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {d : ℕ} (hd : (dem c δ Λ).DistGE d)
    [DecidablePred (dem c δ Λ).adjGraph.IsConnectedFinset]
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0) :
    FaultTolerant
      (fun E => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E))
      (cleanObsLaw c δ ρ)
      (BadFamily.halfBad ((dem c δ Λ).adjGraph.connectedClustersGE d)) := by
  refine ⟨fun E hE => decodedOutLaw_eq_liftIdeal_of_success c δ Λ dec ρ d₀ hz _ (hdec.1 _) ?_⟩
  by_contra hfail
  obtain ⟨C, hdC, hconn, hhalf⟩ := hdec.exists_halfFaulty_cluster_of_fail hd hfail
  rw [F2.support_indicator] at hhalf
  exact (BadFamily.not_avoiding_halfBad_iff ..).2
    ⟨C, (dem c δ Λ).adjGraph.mem_connectedClustersGE.mpr ⟨hdC, hconn⟩, hhalf⟩ hE

/-- **The threshold bound for random observables.** If the clean detectors are at `d₀` with
certainty, then under local stochastic noise below threshold every cluster-halving decoder outputs
the noiseless law of the observables up to the cluster bound, however random the observables
are. -/
theorem qicCircuit_decoded_tv_le_random_of_ldpc (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ))
    {w : Finset Λ.Mech → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hp : p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ)) ≤
      (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
        (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
        (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  let _ := Classical.decPred (dem c δ Λ).adjGraph.IsConnectedFinset
  have hFT := decodedOutLaw_faultTolerant_random c δ Λ hdec hd ρ d₀ hz
  exact (hFT.tv_le (fun E => isProbDist_decodedOutLaw_random c δ Λ dec ρ d₀ hz hπ
    (F2.indicator E)) hπ hw).trans
    (enumerator_halfBad_connectedClustersGE_le (dem c δ Λ).adjGraph hΔ hΔ1 hd1 hp0 hp)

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

/-- The noiseless law of the observables is a probability distribution. -/
theorem isProbDist_cleanObsLaw (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) {ψ : (Q → F2) → ℂ} (hnorm : star ψ ⬝ᵥ ψ = 1) :
    IsProbDist (cleanObsLaw c δ (Matrix.vecMulVec ψ (star ψ))) where
  nonneg _ := sum_nonneg fun _ _ => (isProbDist_cleanDetObsProb c hc δ hnorm).nonneg _
  sum_eq_one := by
    rw [← (isProbDist_cleanDetObsProb c hc δ hnorm).sum_eq_one, Fintype.sum_prod_type_right]
    rfl

/-- **The threshold bound for random observables on code states.** If every detector is a
deterministic commuting check for the stabilizer code `S`, then on every normalized code state of
`S` — with no condition on the observables — the decoded output law is the noiseless law of the
observables up to the cluster bound. -/
theorem qicCircuit_decoded_tv_le_random (c : FlatCircuit Q) (hc : FlatCircuit.MeasHermitian c)
    (δ : DetectorData c D O) (Λ : FaultModel c) (S : StabCode Q)
    (hdetS : δ.IsDeterministic S)
    (hcommD : ∀ k : D, FlatCircuit.IsCommutingCheck c (δ.det.row k))
    {dec : Decoder (dem c δ Λ)} (hdec : dec.IsClusterHalving)
    {Δ d : ℕ} (hΔ : ∀ μ, ((dem c δ Λ).adjGraph.neighborFinset μ).card ≤ Δ)
    (hΔ1 : 1 ≤ Δ) (hd : (dem c δ Λ).DistGE d) (hd1 : 1 ≤ d) :
    ∃ d₀ : D → F2,
      ∀ {ψ : (Q → F2) → ℂ}, ψ ∈ S.codeSpace → star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset Λ.Mech → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (Δ : ℝ)) ^ 2)⁻¹ →
          decodingError c δ Λ dec d₀ (Matrix.vecMulVec ψ (star ψ)) w ≤
            (Fintype.card Λ.Mech : ℝ) / (Real.exp 1 * (Δ : ℝ)) *
              (2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) ^ d /
              (1 - 2 * Real.exp 1 * (Δ : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, hz⟩ :=
    FlatCircuit.cleanDetObsProb_eq_zero_of_isDeterministic (O := O) c hc δ S hdetS hcommD
  exact ⟨d₀, fun {_} hψ hnorm {_ _} hw hp0 hp =>
    qicCircuit_decoded_tv_le_random_of_ldpc c δ Λ hdec hΔ hΔ1 hd hd1 _ d₀ (hz hψ)
      (isProbDist_cleanObsLaw c hc δ hnorm) hw hp0 hp⟩

end ComposableFT
