/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ThresholdRandom
import FTQCLean.FT.MinWeightConverse

/-!
# The union bound for minimum-weight decoding

A minimum-weight decoder on a detector error model of distance at least `N` corrects every fault
path of fewer than `N / 2` faults. If the clean detectors are deterministic, the decoded output
law is therefore the noiseless law up to the probability of at least `⌈N/2⌉` faults. By the union
bound, under local stochastic noise of rate `p` this is at most `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`. For
fixed `N` and `p → 0` this is the exact order: the converse of `FT/MinWeightConverse.lean` gives a
lower bound of the same order for odd `N`.

## Main results

* `ComposableFT.decodedOutLaw_faultTolerant_minWeight`: minimum-weight decoding is fault tolerant
  against every fault path of fewer than `⌈N/2⌉` faults.
* `ComposableFT.qicCircuit_decoded_tv_le_minWeight_union`: **the union bound**
  `C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ConcatThreshold

namespace ComposableFT

variable {Q D O : Type} [Fintype Q] [DecidableEq Q] [Fintype D] [Fintype O] [DecidableEq D]
  [DecidableEq O]

/-- **Minimum-weight decoding corrects fewer than `⌈N/2⌉` faults.** On a detector error model of
distance at least `N ≥ 1`, with deterministic detectors, the decoded law of every fault path of
at most `(N - 1) / 2` faults is the noiseless law. -/
theorem decodedOutLaw_faultTolerant_minWeight (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hmin : dec.IsMinWeight)
    {N : ℕ} (hd : (dem c δ Λ).DistGE N) (hN : 1 ≤ N)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0) :
    FaultTolerant
      (fun E => decodedOutLaw c δ Λ dec d₀ ρ (F2.indicator E))
      (cleanObsLaw c δ ρ d₀) (exRecBad univ ((N - 1) / 2)) := by
  refine ⟨fun E hE => ?_⟩
  have hcard : E.card ≤ (N - 1) / 2 := by
    by_contra h
    exact (not_avoiding_exRecBad_iff univ _ E).2 (by rw [inter_univ]; omega) hE
  set f : Λ.Mech → F2 := F2.indicator E with hfdef
  have hcons := hmin.1 f
  refine decodedOutLaw_eq_liftIdeal_of_success c δ Λ dec ρ d₀ hz f hcons ?_
  by_contra hfail
  have hlog : (dem c δ Λ).IsLogical (f + dec.decode ((dem c δ Λ).H *ᵥ f)) := by
    refine ⟨?_, hfail⟩
    rw [mulVec_add, hcons]
    exact F2.vec_add_self _
  have h1 := hd _ hlog
  have h2 := hammingNorm_add_le f (dec.decode ((dem c δ Λ).H *ᵥ f))
  have h3 : hammingNorm (dec.decode ((dem c δ Λ).H *ᵥ f)) ≤ hammingNorm f := hmin.2 f f rfl
  have h4 : hammingNorm f = E.card := F2.hammingNorm_indicator E
  omega

/-- **The union bound for minimum-weight decoding.** With deterministic detectors, on a detector
error model of distance at least `N ≥ 1`, minimum-weight decoding under local stochastic noise of
rate `p ≥ 0` outputs the noiseless law of the observables up to
`C(|faults|, ⌈N/2⌉) p^⌈N/2⌉`, with no threshold condition on `p`. -/
theorem qicCircuit_decoded_tv_le_minWeight_union (c : FlatCircuit Q) (δ : DetectorData c D O)
    (Λ : FaultModel c) {dec : Decoder (dem c δ Λ)} (hmin : dec.IsMinWeight)
    {N : ℕ} (hd : (dem c δ Λ).DistGE N) (hN : 1 ≤ N)
    (ρ : Matrix (Q → F2) (Q → F2) ℂ) (d₀ : D → F2)
    (hz : ∀ d o, d ≠ d₀ → FlatCircuit.cleanDetObsProb c δ ρ (d, o) = 0)
    (hπ : IsProbDist (cleanObsLaw c δ ρ d₀))
    {w : Finset Λ.Mech → ℝ} {p : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) :
    tvDist (mixedDecodedOutLaw c δ Λ dec d₀ ρ w) (liftIdeal (cleanObsLaw c δ ρ d₀)) ≤
      ((Fintype.card Λ.Mech).choose ((N + 1) / 2) : ℝ) * p ^ ((N + 1) / 2) := by
  have hFT := decodedOutLaw_faultTolerant_minWeight c δ Λ hmin hd hN ρ d₀ hz
  have hk : (N - 1) / 2 + 1 = (N + 1) / 2 := by omega
  have h := (hFT.tv_le (fun E => isProbDist_decodedOutLaw_random c δ Λ dec ρ d₀ hz hπ
    (F2.indicator E)) hπ hw).trans
    (enumerator_exRecBad_le (univ : Finset Λ.Mech) (t := (N - 1) / 2) (A := Fintype.card Λ.Mech)
      (q := fun _ => p) le_rfl (fun _ _ => hp0) (fun _ _ => le_rfl) hp0)
  rwa [hk] at h

end ComposableFT
