/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.DecoderLaw
import FTQCLean.FT.Surface.FowlerCircuit.Threshold

/-!
# The output law of the memory experiment on Fowler's circuit

The theorems of `Threshold.lean` bound a probability on the detector error model. Here the same
bounds are proved for the quantum circuit. The input is a product state: in the memory experiment
in the basis `b` the data qubits start in `|0⟩` (`b = Z`) or `|+⟩` (`b = X`), and all ancillas in
`|0⟩`. The noisy circuit acts on the Hilbert space, and the detectors and the logical operator are
computed from the measurement outcomes with the Born rule. The corrected value of the logical
operator differs from `0` with the failure probability of the decoder
(`tvDist_memoryLaw_eq`).

## Main definitions

* `inputState b m T`: the input state.
* `memoryLaw p h dec`: the law of the corrected logical operator.

## Main statements

* `cleanDetObsProb_eq`: without noise, all detectors and the logical operator are `0`.
* `eightStep_tvDist_memoryLaw_le`, `sixStep_tvDist_memoryLaw_le`: the threshold theorems for the
  output law.
-/

open Matrix QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-- **The input state** of the memory experiment in the basis `b`: the data qubits are in `|0⟩` or
`|+⟩`, and the ancillas in `|0⟩`. -/
noncomputable def inputState (b : CheckBasis) (m T : ℕ) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  vecMulVec (productKet (measBasis b)) (star (productKet (measBasis b)))

/-- At the start of the circuit, the regions lie on qubits whose frame is the basis of their
input state. -/
theorem frame_zero_of_potential_ne_zero {f : ℤ × ℤ × ℤ → F2} {q : Qubit m T}
    (h : potential b f 0 (q.role b) ≠ 0) : frame b 0 q = measBasis b q := by
  cases b <;> cases q
  case X.za r i Y =>
    exact (h (potential_xa_eq_zero f (by omega) (by omega) (by omega) _ _)).elim
  case X.xa r X Y => exact ite_eq_right (by omega)
  all_goals rfl

/-- **Without noise, all detectors and the logical operator are `0`** with certainty. -/
theorem cleanDetObsProb_eq (x : (Det m T → F2) × (Fin 1 → F2)) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (detectors b m T) (inputState b m T) x =
      if x = (0, 0) then 1 else 0 :=
  TimedCircuit.cleanDetObsProb_eq (detectors b m T) (fun _ => rfl) (fun _ => rfl)
    isRegion_detParity (fun _ => isRegion_obsParity)
    (fun _ _ h => frame_zero_of_potential_ne_zero h)
    (fun _ _ h => frame_zero_of_potential_ne_zero h) x

/-- **The law of the corrected logical operator** of the memory experiment in the basis `b`. The
noise has strength `h` in the steps with Hadamard gates and `p` in the others. -/
noncomputable def memoryLaw (p h : ℝ) (dec : Decoder (problem b m T)) :
    OptionOutLaw (Fin 1 → F2) :=
  mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel dec 0
    (inputState b m T) ((circuit b m T).depolWeight (strength p h))

/-- The distance of the decoded output law from the noiseless output is the failure probability of
the decoder, for every distribution `w` of the fault path. -/
theorem tvDist_decodedLaw_eq (dec : Decoder (problem b m T)) {w : Finset (circuit b m T).Mech → ℝ}
    (hw0 : ∀ E, 0 ≤ w E) (hw1 : ∑ E, w E = 1) :
    tvDist (mixedDecodedOutLaw (circuit b m T).flat (detectors b m T) (circuit b m T).faultModel
      dec 0 (inputState b m T) w) (pointDistOn (some 0)) = dec.failProb w :=
  tvDist_mixedDecodedOutLaw_eq _ _ _ dec
    (fun d o hd => by rw [cleanDetObsProb_eq, ite_eq_right fun h => hd (congrArg Prod.fst h)])
    (cleanObsLaw_eq_delta _ _ cleanDetObsProb_eq) hw0 hw1

/-- **The distance of the output law of the noisy circuit** from the noiseless output is the failure
probability of the decoder. -/
theorem tvDist_memoryLaw_eq {p h : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (dec : Decoder (problem b m T)) :
    tvDist (memoryLaw p h dec) (pointDistOn (some 0)) = logicalFail p h dec := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp hh) fun n => by
    unfold strength
    split_ifs <;> assumption
  exact tvDist_decodedLaw_eq dec hw.nonneg hw.sum_eq_one

/-- **The threshold theorem for Fowler's circuit, for the output of the quantum circuit**
(`1206.0800v2`): for depolarizing noise of strength `p < 1/980` on every operation and in both bases
`b`, the corrected logical operator of the distance-`(m + 1)` code after `T + 1` rounds is within
`5 (T + 2) d ρ ^ d / (1 - ρ)` of its noiseless value, with `d = m + 1` and `ρ = √(980 p)`. -/
theorem eightStep_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p p dec) :
    tvDist (memoryLaw p p dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1) / (1 - √(p * 980)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) hp.le (by linarith) dec).trans_le
    (eightStep_logicalFail_le hp hp0 hm hdec)

/-- The threshold theorem for the output of the six-step circuit, with threshold `1/760`. -/
theorem sixStep_tvDist_memoryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 760) (hm : 1 ≤ m)
    {dec : Decoder (problem b m T)} (hdec : IsMatchingDecoder p 0 dec) :
    tvDist (memoryLaw p 0 dec) (pointDistOn (some 0)) ≤
      5 * (T + 2) * (m + 1) * √(p * 760) ^ (m + 1) / (1 - √(p * 760)) :=
  (tvDist_memoryLaw_eq hp.le (by linarith) le_rfl zero_le_one dec).trans_le
    (sixStep_logicalFail_le hp hp0 hm hdec)

end FowlerCircuit
