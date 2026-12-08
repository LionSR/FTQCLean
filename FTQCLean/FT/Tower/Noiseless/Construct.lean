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
  change (enc _ *ᵥ (Pi.single 0 1 : (Q → F2) → ℂ)) y =
    (Pi.single 0 1 : (Q × B ⊕ Anc → F2) → ℂ) y
  rw [mulVec_single_one, col_apply, Pi.single_apply]
  simp only [enc, freshEnc, Pi.zero_apply, and_true]
  by_cases hy : y = 0
  · subst hy
    simp only [Pi.zero_apply, implies_true, ↓reduceIte, one_mul]
    exact prod_eq_one fun q _ => ite_eq_left rfl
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
  change (_ *ᵥ (Pi.single 0 1 : (Q → F2) → ℂ)) σ = (Pi.single 0 1 : (Q → F2) → ℂ) σ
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


/-- A sum of products of functions of the rows of a configuration, each summing to `1`. -/
theorem sum_prod_curry_eq_one {ι E : Type} [Fintype ι] [DecidableEq ι] [Fintype E]
    [DecidableEq E] (h : ι → (E → F2) → ℝ) (hsum : ∀ i, ∑ t, h i t = 1) :
    ∑ u : ι × E → F2, ∏ i, h i (fun e => u (i, e)) = 1 := by
  calc ∑ u : ι × E → F2, ∏ i, h i (fun e => u (i, e))
      = ∑ v : ι → E → F2, ∏ i, h i (v i) :=
        Fintype.sum_equiv (Equiv.curry ι E F2) _ _ fun _ => rfl
    _ = ∏ i, ∑ t, h i t := (Fintype.prod_sum _).symm
    _ = 1 := by simp [hsum]

end Noiseless

namespace Gadgets

variable {G : Gadgets} {Out : Type} {C : Circ Out}

namespace IsLogical

variable (H : G.IsLogical)

/-- **The weights of the records of a rectangle decoded to an outcome sum to `1`.** -/
theorem sum_wt (L : C.Loc) (f : C.Q → Symp G.B F2) (b : F2)
    (hb : (C.frag.op L).locMat b ≠ 0) :
    ∑ x with (G.frameStep C L f x).2 = b, H.wt L f x = 1 := by
  have hsplit : ∀ P : (G.RectLoc (C.frag.op L).kind → F2) → Prop, ∀ [DecidablePred P],
      ∀ F : _ → ℝ, ∑ x with P x, F x = ∑ g : (G.gate (C.frag.op L).kind).Loc → F2,
        ∑ u : Fin (C.frag.op L).kind.outArity × G.ec.Loc → F2,
          if P (Sum.elim g u) then F (Sum.elim g u) else 0 := by
    intro P _ F
    rw [sum_filter, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun x => ?_
    change _ = ite (P (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr)))
      (F (Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr))) 0
    rw [Sum.elim_comp_inl_inr]
  by_cases hm : (C.frag.op L).kind.IsMeas
  · have hE : ∀ j : Fin (C.frag.op L).kind.outArity, False := fun j => by
      have := j.2
      have h0 := Kind.outArity_of_isMeas hm
      omega
    have : IsEmpty (Fin (C.frag.op L).kind.outArity × G.ec.Loc) := ⟨fun p => hE p.1⟩
    have hw : ∀ x, H.wt L f x = H.gateWt L f x := fun x => by
      rw [wt, prod_eq_one (fun j _ => (hE j).elim), mul_one]
    simp only [hw, gateWt, frameStep_snd, hm, ↓reduceIte]
    rw [hsplit]
    simp only [Sum.elim_inl, Fintype.sum_unique]
    exact (Finset.sum_filter _ _).symm.trans (H.sum_measJunk _ hm _ b)
  · have hb0 : b = 0 := by
      rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with h | h
      · exact h
      · refine absurd ?_ hb
        rw [h]
        exact Op.locMat_one_of_not_isMeas hm (C.frag.op L).qubit
    subst hb0
    rw [hsplit]
    simp only [frameStep_snd, hm, ↓reduceIte, wt, gateWt, Sum.elim_inl, Sum.elim_inr,
      ← mul_sum, sum_prod_curry_eq_one _ fun j => H.sum_ecJunk _, mul_one]
    exact H.sum_gateJunk _ hm _

end IsLogical

end Gadgets

end FTQCLean.Tower
