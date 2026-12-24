/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillFactory

/-!
# The 15-to-1 gadget with two bad inputs, on a branch that one bad input can produce

The gadget of one round of distillation outputs `|T⟩` on every branch when all its magic inputs
but one are in `|T⟩` (`DistillTower.gadget_facT`). This file adds the two facts about the
syndrome that the record-conditional correctness of a factory needs.

* With all inputs but `j` in `|T⟩`, a branch of nonzero amplitude has syndrome `0` or the
  label of `j`: a deviation of the input `j` is a phase error on the code qubit `j`.
* With all inputs but `j₁` and `j₂` in `|T⟩`, a branch of syndrome `0` or the label of `j₁`
  still outputs `|T⟩`: of the four components of the input (no error, an error at `j₁`, at
  `j₂`, at both), only one has that syndrome, and the gadget corrects it.

## Main statements

* `DistillTower.gadget_synR_of_ne_zero`: the syndromes of the branches of one bad input.
* `DistillTower.gadget_facT_two`: the output on such a branch with two bad inputs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.4 (the 15-qubit code, distillation of `|T⟩`), Section 13.5 (malignant sets).
-/

open Matrix Finset

namespace DistillTower

open CSSTower HTower STower ATower MTower MagicTwirl GateTeleportation DistillCircuit DistillCorrect

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

variable {R : Type} [Fintype R] [DecidableEq R]

/-! ### The protocol with two bad inputs -/

/-- **One bad input produces its own syndrome or none**: with all inputs of Protocol 13.2 with
correction but `j` in `|T⟩`, the outcomes with a syndrome other than `0` and the label of `j` have
the amplitude `0`. -/
theorem kraus_mulVec_eq_zero_of_perfectOff (b : Q15 → F2) {s : Fin 4 → F2} {j : Q15} (h0 : s ≠ 0)
    (hj : s ≠ j.val) {φ : (Q15 → F2) → ℂ} (hφ : φ ∈ Distillation.perfectOff magicStateT {j}) :
    DistillCorrect.kraus b s *ᵥ φ = 0 := by
  obtain ⟨c, hc⟩ := Distillation.exists_mulVec_eq_smul_of_ofZ (K := DistillCorrect.kraus b s)
    (w := (0 : F2 → ℂ)) (fun f hf => by
    have hs : syn f ≠ s := by
      have hfj : f = Pi.single j (f j) := by
        funext p
        by_cases hp : p = j
        · rw [hp, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hp, hf p (by simpa using hp)]
      rcases F2.eq_zero_or_eq_one (f j) with h | h <;> rw [h] at hfj
      · rw [hfj, Pi.single_zero, syn_eq_zero_iff.2 (zero_mem _)]
        exact h0.symm
      · rw [hfj, syn_single]
        exact hj.symm
    exact ⟨0, by rw [DistillCorrect.kraus_mulVec_ofZ, ite_eq_right hs, smul_zero]⟩) hφ
  rw [hc, smul_zero]

/-- **Two bad inputs and the syndrome of one of them**: Protocol 13.2 with correction outputs `|T⟩`
if the bad inputs `E` are at most two and the correction of the syndrome is on one of them. The
phase errors on `E` with this syndrome differ from the correction by an error on at most two qubits
without syndrome, a stabilizer. -/
theorem exists_kraus_mulVec_eq_smul_of_corr (b : Q15 → F2) {s : Fin 4 → F2} {E : Finset Q15}
    (hE : E.card ≤ 2) (hs : ∀ p ∉ E, DistillCorrect.corr s p = 0) {φ : (Q15 → F2) → ℂ}
    (hφ : φ ∈ Distillation.perfectOff magicStateT E) :
    ∃ c : ℂ, DistillCorrect.kraus b s *ᵥ φ = c • magicStateT := by
  refine Distillation.exists_mulVec_eq_smul_of_ofZ (fun f hf => ?_) hφ
  rw [DistillCorrect.kraus_mulVec_ofZ]
  split_ifs with h
  · have hX : f + DistillCorrect.corr s ∈ QRM15.C_X.dual := by
      rw [← syn_eq_zero_iff, DistillCorrect.syn_add, h, DistillCorrect.syn_corr, F2.vec_add_self]
    have hsupp : ∀ p ∉ E, (f + DistillCorrect.corr s) p = 0 := fun p hp => by
      rw [Pi.add_apply, hf p hp, hs p hp, add_zero]
    have h1 : (f + DistillCorrect.corr s) ⬝ᵥ 1 = 0 := by
      by_contra hne
      have h3 := QRM15.three_le_hammingNorm_logicalZ hX fun hZ => hne (QRM15.mem_C_Z_iff.1 hZ).2
      have := DistillationHilbert.hammingNorm_le_card hsupp
      omega
    exact ⟨_, by rw [h1, DistillationHilbert.xzMat_zero_zero, Matrix.one_mulVec]⟩
  · exact ⟨0, (zero_smul ℂ _).symm⟩

/-! ### The two statements -/

/-- **The syndromes that one bad input can produce**: if all magic inputs of the gadget but `j`
are in `|T⟩` and the teleportation corrections are those of the branch `m`, then the branch has
amplitude `0` unless its syndrome is `0` or the label of `j`. -/
theorem gadget_synR_of_ne_zero (v : (DQ R → F2) → ℂ) (j : Q15)
    (h : ∀ p, p ≠ j → FacT v (.mag p)) (r m : DL → Bool) (hr : ∀ p, r (.mz p) = m (.mz p))
    (hk : kr 0 r m DistillCircuit.prog *ᵥ v ≠ 0) : synR m = 0 ∨ synR m = j.val := by
  by_contra hne
  rw [not_or] at hne
  by_cases hm : Valid m
  · refine hk (funext fun σ => ?_)
    rw [kr_prog_mulVec_zeta 0 r m v (fun _ => noPauli_zero) hm, corrInput_of_rec r m v hr,
      kraus_mulVec_eq_zero_of_perfectOff _ hne.1 hne.2
        (inputOf_mem_perfectOff v (by simpa using h) m σ)]
    simp
  · exact hk (by rw [kr_eq_zero_of_not_valid r m hm, zero_mulVec])

/-- **The gadget with two bad inputs, on a branch of one of them**: if all magic inputs but
`j₁` and `j₂` are in `|T⟩`, the corrections are those of the branch `m`, and the syndrome of
`m` is `0` or the label of `j₁`, then the output qubit is in `|T⟩`. -/
theorem gadget_facT_two (v : (DQ R → F2) → ℂ) (j₁ j₂ : Q15)
    (h : ∀ p, p ≠ j₁ → p ≠ j₂ → FacT v (.mag p)) (r m : DL → Bool)
    (hr : ∀ p, r (.mz p) = m (.mz p)) (hs : synR r = synR m)
    (h0 : synR m = 0 ∨ synR m = j₁.val) :
    FacT (kr 0 r m DistillCircuit.prog *ᵥ v) (.info 0) := by
  by_cases hm : Valid m
  swap
  · rw [kr_eq_zero_of_not_valid r m hm, zero_mulVec]
    exact facT_zero _
  intro σ
  refine kr_prog_output 0 r m v (fun _ => noPauli_zero) hm (by rw [hs]) σ ?_
  rw [corrInput_of_rec r m v hr]
  refine exists_kraus_mulVec_eq_smul_of_corr (telR m) (E := {j₁, j₂}) Finset.card_le_two
    (fun p hp => ?_) (inputOf_mem_perfectOff v (by simpa using h) m σ)
  rcases h0 with h0 | h0
  · rw [h0, DistillCorrect.corr, dite_eq_left rfl, Pi.zero_apply]
  · have hp1 : p ≠ j₁ := fun e => hp (by simp [e])
    rw [h0, DistillCorrect.corr, dite_eq_right j₁.property]
    exact Pi.single_eq_of_ne hp1 _

end DistillTower
