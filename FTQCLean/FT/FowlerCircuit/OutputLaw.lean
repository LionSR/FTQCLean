/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.Threshold
import FTQCLean.Semantics.ZRegionLaw

/-!
# The output law of the memory experiment on Fowler's circuit

The theorems of `Threshold.lean` bound a probability on the detector error model. Here the same
bounds are proved for the quantum circuit: all qubits start in `|0⟩`, the noisy circuit acts on
the Hilbert space, and the detectors and the logical `Z` operator are computed from the measurement
outcomes with the Born rule. The corrected value of the logical `Z` operator is `0` up to the
failure probability of the decoder, in total variation (`tvDist_memoryLaw_le`).

## Main definitions

* `memoryLaw p h dec`: the law of the corrected logical `Z` operator.

## Main statements

* `cleanDetObsProb_eq`: without noise, all detectors and the logical `Z` operator are `0`.
* `eightStep_tvDist_memoryLaw_le`, `sixStep_tvDist_memoryLaw_le`: the threshold theorems for the
  output law.
-/

open Matrix QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ}

theorem isZRun_flat (m T : ℕ) : FlatCircuit.IsZRun (circuit m T).flat :=
  (circuit m T).isZRun_flat

/-- **Without noise, all detectors and the logical `Z` operator are `0`** with certainty, if all
qubits start in `|0⟩`. -/
theorem cleanDetObsProb_eq (x : (Det m T → F2) × (Fin 1 → F2)) :
    FlatCircuit.cleanDetObsProb (circuit m T).flat (detectors m T)
        (vecMulVec (zeroKet (Qubit m T)) (star (zeroKet (Qubit m T)))) x =
      if x = (0, 0) then 1 else 0 :=
  FlatCircuit.cleanDetObsProb_zeroKet (isZRun_flat m T) _ (fun _ => rfl) (fun _ => rfl)
    (fun d => ((isRegion_detParity d).zRegion_tail_and_zClosed (Nat.zero_le _)).2)
    (fun _ => (isRegion_obsParity.zRegion_tail_and_zClosed (Nat.zero_le _)).2) x

/-- **The law of the corrected logical `Z` operator** of the memory experiment. All qubits start in
`|0⟩`, and the noise has strength `h` in the steps with Hadamard gates and `p` in the others. -/
noncomputable def memoryLaw (p h : ℝ) (dec : Decoder (problem m T)) : OptionOutLaw (Fin 1 → F2) :=
  mixedDecodedOutLaw (circuit m T).flat (detectors m T) (circuit m T).faultModel dec 0
    (vecMulVec (zeroKet (Qubit m T)) (star (zeroKet (Qubit m T))))
    ((circuit m T).depolWeight (strength p h))

/-- **The output law of the noisy circuit** is within the failure probability of the decoder of the
noiseless output. -/
theorem tvDist_memoryLaw_le {p h : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    {dec : Decoder (problem m T)} (hdec : dec.IsConsistent) :
    tvDist (memoryLaw p h dec) (delta (some 0)) ≤ logicalFail p h dec := by
  have hw := (circuit m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun n => by
    unfold strength
    split_ifs <;> assumption
  exact tvDist_mixedDecodedOutLaw_le_of_det _ _ _ hdec _ 0 0 cleanDetObsProb_eq hw.nonneg
    hw.sum_eq_one

/-- **The threshold theorem for Fowler's circuit, for the output of the quantum circuit**
(`1206.0800v2`, Theorem 1): for depolarizing noise of strength `p < 1/980` on every operation, the
corrected logical `Z` operator of the distance-`(m + 1)` code after `T + 1` rounds is within
`5 (T + 2) d ρ ^ d / (1 - ρ)` of its noiseless value, with `d = m + 1` and `ρ = √(980 p)`. -/
theorem eightStep_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m)
    {dec : Decoder (problem m T)} (hdec : IsMatchingDecoder p p dec) :
    tvDist (memoryLaw p p dec) (delta (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) / (1 - √(p * 980)) :=
  (tvDist_memoryLaw_le hp.le (by linarith) hp.le (by linarith) hdec.1).trans
    (eightStep_logicalFail_le hp hp0 hm hdec)

/-- The threshold theorem for the output of the six-step circuit, with threshold `1/760`. -/
theorem sixStep_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m)
    {dec : Decoder (problem m T)} (hdec : IsMatchingDecoder p 0 dec) :
    tvDist (memoryLaw p 0 dec) (delta (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ (m + 1) / (1 - √(p * 760)) :=
  (tvDist_memoryLaw_le hp.le (by linarith) le_rfl zero_le_one hdec.1).trans
    (sixStep_logicalFail_le hp hp0 hm hdec)

end FowlerCircuit
