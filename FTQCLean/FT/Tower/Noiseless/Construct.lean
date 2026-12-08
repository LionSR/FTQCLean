/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompileWellFormed
import FTQCLean.FT.Tower.Noiseless.RectStep

/-!
# A simulation relation from logical gadgets

Logical gadgets (`Gadgets.IsLogical`) give a simulation relation (`Gadgets.SimRel`) of one level
of encoding for every well-formed circuit. The relation, for the list `ℓ` of the locations still
to come, says that the encoded vector is an encoded state (`Noiseless.EncState`) whose discarded
qubits are blocks of qubits no location of `ℓ` acts on and ancillas of locations not in `ℓ`, and
whose encoder of each qubit is

* `|0…0⟩⟨0|` if the next location on the qubit is a preparation,
* the encoder with the tracked frame if the next location on the qubit is not a preparation,

while the simulated vector is fixed by the projection of every encoder. Well-formedness (every
qubit is prepared before it is used, never prepared twice, and not used after it is measured)
makes this invariant under the rectangles.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3; Gottesman, *Surviving as a Quantum
Computer in a Classical World*, Section 10.1.3 and Definition 10.1.

## Main definitions

* `FTQCLean.Tower.Gadgets.IsLogical.simRel`: the simulation relation of a well-formed circuit.
-/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower

open Noiseless

namespace Noiseless

variable {Q B Anc : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype Anc]
  [DecidableEq Anc]

/-- The encoder of unprepared blocks maps `|0…0⟩` to `|0…0⟩`. -/
theorem enc_freshEnc_mulVec_vac :
    enc (Anc := Anc) (fun _ : Q => freshEnc B) *ᵥ Gadgets.vac Q = Gadgets.vac (Q × B ⊕ Anc) := by
  funext y
  change (enc _ *ᵥ Pi.single 0 1) y = Pi.single (0 : Q × B ⊕ Anc → F2) (1 : ℂ) y
  rw [mulVec_single_one, col_apply, Pi.single_apply]
  simp only [enc, freshEnc, Pi.zero_apply, and_true]
  by_cases hy : y = 0
  · subst hy
    simp [blk]
  · rw [ite_eq_right hy]
    by_cases h1 : ∀ a, y (.inr a) = 0
    · obtain ⟨q, hq⟩ : ∃ q, blk y q ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hy (funext fun t => ?_)
        rcases t with ⟨q, b⟩ | a
        · exact congrFun (hc q) b
        · exact h1 a
      rw [ite_eq_left h1, one_mul]
      exact prod_eq_zero (mem_univ q) (ite_eq_right hq)
    · rw [ite_eq_right h1, zero_mul]

/-- The projection `|0⟩⟨0|` of one qubit fixes `|0…0⟩`. -/
theorem placeAt_freshProj_mulVec_vac (q : Q) :
    ManyBody.placeAt (X := fun _ : Q => F2) q freshProj *ᵥ Gadgets.vac Q = Gadgets.vac Q := by
  funext σ
  change (_ *ᵥ Pi.single 0 1) σ = Pi.single (0 : Q → F2) (1 : ℂ) σ
  rw [mulVec_single_one, col_apply, Pi.single_apply, ManyBody.placeAt_apply]
  simp only [freshProj, Pi.zero_apply, and_true]
  by_cases hσ : σ = 0
  · subst hσ
    simp
  · rw [ite_eq_right hσ]
    by_cases h : ∀ u, u ≠ q → σ u = 0
    · rw [ite_eq_left h, ite_eq_right]
      intro hq
      exact hσ (funext fun u => if hu : u = q then hu ▸ hq else h u hu)
    · rw [ite_eq_right h]

end Noiseless

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

namespace IsLogical

variable (H : G.IsLogical)

/-- **The weights of the records of a rectangle decoded to an outcome sum to `1`.** -/
theorem sum_wt (L : C.Loc) (f : C.Q → Symp G.B F2) (b : F2)
    (hb : (C.frag.op L).locMat b ≠ 0) :
    ∑ x with (G.frameStep C L f x).2 = b, H.wt L f x = 1 := by
  set k := (C.frag.op L).kind with hk
  set fin := gatherFrame fun j => f ((C.frag.op L).qubit j)
  have hsplit : ∀ P : (G.RectLoc k → F2) → Prop, ∀ [DecidablePred P], ∀ F : _ → ℝ,
      ∑ x with P x, F x = ∑ g : (G.gate k).Loc → F2, ∑ u : Fin k.outArity × G.ec.Loc → F2,
        if P (Sum.elim g u) then F (Sum.elim g u) else 0 := by
    intro P _ F
    rw [sum_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun x => ?_
    simp only [Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
      Sum.elim_comp_inl_inr]
  by_cases hm : k.IsMeas
  · have hE : ∀ j : Fin k.outArity, False := fun j => by
      have := j.2
      have h0 := Kind.outArity_of_isMeas hm
      omega
    have : IsEmpty (Fin k.outArity × G.ec.Loc) := ⟨fun p => hE p.1⟩
    have hw : ∀ x, H.wt L f x = H.gateWt L f x := fun x => by
      rw [wt, prod_eq_one (fun j _ => (hE j).elim), mul_one]
    simp only [hw, gateWt, frameStep_snd]
    rw [hsplit]
    simp only [← hk, ite_eq_left hm, Sum.elim_inl, Fintype.sum_unique]
    rw [← sum_filter]
    exact H.sum_measJunk k hm fin b
  · have hb0 : b = 0 := by
      rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with h | h
      · exact h
      · refine absurd ?_ hb
        rw [h]
        obtain ⟨kk, qq⟩ := C.frag.op L
        exact Op.locMat_one_of_not_isMeas hm qq
    sorry

end IsLogical

end Gadgets

end FTQCLean.Tower
