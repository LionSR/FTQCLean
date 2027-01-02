/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SyndromeBridges
import FTQCLean.Stabilizer.Convolutional
import FTQCLean.Stabilizer.Bounds.PropagationRules
import FTQCLean.Stabilizer.Normalizer

/-!
# Syndrome decoders and codes with prescribed classes

Two concepts have two definitions each. This file relates them.

* Syndrome decoders. `StabCode.IsConsistentSyn`, `StabCode.IsMinWeightSyn` and
  `StabCode.minWeightSynDecoder` of the percolation bounds are the `matching` field of
  `PauliFrame.IsSympDecoder`, the property of being a `PauliFrame.IsSympDecoder` for every
  radius `t`, and `PauliFrame.minWeightSympDecoder`.
* Stabilizer codes with a given isotropic space of classes. `Convolutional.stabOfIsotropic` and
  `StabCode.ofHat` have the same `hat`. Each choice of signs is allowed by that property, so they
  are related by conjugation with a Pauli operator (`StabCode.hat_eq_iff_exists_conj`).

## Main statements

* `StabCode.isConsistentSyn_iff_syn`: consistency is the matching condition.
* `PauliFrame.isSympDecoder_iff`: a frame decoder is a consistent decoder with bounded radius `t`.
* `StabCode.isMinWeightSyn_iff_forall_isSympDecoder`: a decoder has minimum weight if and only if
  it is a frame decoder for every radius.
* `StabCode.minWeightSynDecoder_eq`: the two minimum-weight decoders are equal.
* `Convolutional.exists_stabOfIsotropic_eq_conj_ofHat`: the two codes with prescribed classes are
  conjugate by a Pauli operator.
-/

variable {ρ ι : Type*} [Fintype ι]

namespace StabCode

/-- Consistency of a stabilizer syndrome decoder is the matching condition of
`PauliFrame.IsSympDecoder`, stated with the frame syndrome. -/
theorem isConsistentSyn_iff_syn (G : ρ → Symp ι F2) (dec : (ρ → F2) → Symp ι F2) :
    IsConsistentSyn G dec ↔
      ∀ e, PauliFrame.syn G (dec (PauliFrame.syn G e)) = PauliFrame.syn G e := by
  simp only [IsConsistentSyn, PauliFrame.syn_eq_stabSyn]

end StabCode

/-- A frame syndrome decoder of radius `t` is a consistent stabilizer syndrome decoder that
returns a vector of weight at most `t` on the syndromes of vectors of weight at most `t`. -/
theorem PauliFrame.isSympDecoder_iff (M : ρ → Symp ι F2) (t : ℕ) (δ : (ρ → F2) → Symp ι F2) :
    PauliFrame.IsSympDecoder M t δ ↔
      StabCode.IsConsistentSyn M δ ∧
        ∀ e, Symp.weight e ≤ t → Symp.weight (δ (StabCode.stabSyn M e)) ≤ t := by
  constructor
  · intro h
    refine ⟨(StabCode.isConsistentSyn_iff_syn M δ).2 h.matching, fun e he => ?_⟩
    rw [← PauliFrame.syn_eq_stabSyn]
    exact h.bounded e he
  · rintro ⟨hc, hb⟩
    refine ⟨(StabCode.isConsistentSyn_iff_syn M δ).1 hc, fun e he => ?_⟩
    rw [PauliFrame.syn_eq_stabSyn]
    exact hb e he

namespace StabCode

/-- A stabilizer syndrome decoder has minimum Pauli weight if and only if it is a frame syndrome
decoder (`PauliFrame.IsSympDecoder`) for every radius `t`. -/
theorem isMinWeightSyn_iff_forall_isSympDecoder (G : ρ → Symp ι F2)
    (dec : (ρ → F2) → Symp ι F2) :
    IsMinWeightSyn G dec ↔ ∀ t, PauliFrame.IsSympDecoder G t dec := by
  simp only [PauliFrame.isSympDecoder_iff]
  constructor
  · exact fun h t => ⟨h.1, fun e he => (h.2 e e rfl).trans he⟩
  · intro h
    refine ⟨(h 0).1, fun e c hc => ?_⟩
    rw [← hc]
    exact (h (Symp.weight c)).2 c le_rfl

/-- The canonical minimum-weight stabilizer syndrome decoder is the minimum-weight frame
decoder. -/
theorem minWeightSynDecoder_eq [DecidableEq ι] (G : ρ → Symp ι F2) :
    minWeightSynDecoder G = PauliFrame.minWeightSympDecoder G := by
  have h : PauliFrame.syn G = stabSyn G := funext (PauliFrame.syn_eq_stabSyn G)
  funext σ
  classical
  unfold minWeightSynDecoder PauliFrame.minWeightSympDecoder
  simp only [h]

end StabCode

namespace Convolutional

/-- `stabOfIsotropic` and `StabCode.ofHat` have the same symplectic classes. -/
theorem hat_stabOfIsotropic_eq_hat_ofHat (V : Submodule F2 (Symp ι F2))
    (hV : Symp.IsIsotropic V) : (stabOfIsotropic V hV).hat = (StabCode.ofHat V hV).hat := by
  rw [hat_stabOfIsotropic, StabCode.hat_ofHat]

/-- `stabOfIsotropic` is the conjugate of `StabCode.ofHat` by some Pauli operator: the two codes
differ only in the signs of their stabilizers. -/
theorem exists_stabOfIsotropic_eq_conj_ofHat (V : Submodule F2 (Symp ι F2))
    (hV : Symp.IsIsotropic V) :
    ∃ E : Pauli ι, stabOfIsotropic V hV = (StabCode.ofHat V hV).conj E := by
  classical
  exact StabCode.hat_eq_iff_exists_conj.1 (hat_stabOfIsotropic_eq_hat_ofHat V hV).symm

end Convolutional
