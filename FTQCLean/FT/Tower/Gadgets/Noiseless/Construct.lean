/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.CompileWellFormed
import FTQCLean.FT.Tower.Gadgets.Noiseless.RectStep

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
      have := j.isLt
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

/-- **The invariant of the simulation** for the list `ℓ` of the locations still to come: `ℓ`
has no repetitions and its locations may follow each other on every qubit, and the encoded
vector is an encoded state of the simulated vector whose

* discarded blocks are blocks of qubits no location of `ℓ` acts on, with encoders vanishing off
  `|0…0⟩`;
* discarded ancillas are ancillas of locations not in `ℓ`;
* encoder of a qubit whose next location is a preparation is `|0…0⟩⟨0|`, and the encoder with
  the tracked frame if the next location is not a preparation;
* encoders have projections fixing the simulated vector;
* tracked frame of a qubit whose next location is a preparation is `0`. -/
def Inv (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ) (Φ : (G.EncQ C → F2) → ℂ)
    (ψ : (C.Q → F2) → ℂ) : Prop :=
  ℓ.Nodup ∧
  (∀ q, ℓ.Pairwise fun l l' => q ∈ (C.frag.op l).support → q ∈ (C.frag.op l').support →
      Kind.MayPrecede (C.frag.op l).kind (C.frag.op l').kind) ∧
  ∃ (D : Finset (G.EncQ C)) (ω : C.Q → Matrix (G.B → F2) F2 ℂ), EncState D ω c Φ ψ ∧
    (∀ q b, (.inl (q, b) : G.EncQ C) ∈ D →
      (∀ L ∈ ℓ, q ∉ (C.frag.op L).support) ∧ ∀ z w, ω q z w ≠ 0 → z = 0) ∧
    (∀ L a, (.inr (L, a) : G.EncQ C) ∈ D → L ∉ ℓ) ∧
    (∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L →
      ω q = if (C.frag.op L).kind.IsPrep then freshEnc G.B else H.enc (f q)) ∧
    (∀ q, ManyBody.placeAt (X := fun _ : C.Q => F2) q ((ω q)ᴴ * ω q) *ᵥ ψ = ψ) ∧
    ∀ q L, ℓ.find? (fun L => q ∈ (C.frag.op L).support) = some L → (C.frag.op L).kind.IsPrep →
      f q = 0

/-- The invariant holds initially for a well-formed circuit. -/
theorem inv_init (hC : C.frag.WellFormed) :
    H.Inv C.frag.order (fun _ => 0) 1 (vac (G.EncQ C)) (vac C.Q) := by
  have hwf := (Frag.wellFormed_iff _).1 hC
  refine ⟨C.frag.nodup, fun q => (hwf q).2, ∅, fun _ => freshEnc G.B, ?_,
    fun q b h => by simp at h, fun L a h => by simp at h, fun q L hL => ?_, fun q => ?_,
    fun _ _ _ _ => rfl⟩
  · rw [← enc_freshEnc_mulVec_vac (Anc := C.Loc × (G.GAnc ⊕ Fin 2 × G.EAnc))]
    exact EncState.init _ _
  · rw [ite_eq_left ((hwf q).1 L hL)]
  · rw [conjTranspose_freshEnc_mul, placeAt_freshProj_mulVec_vac]

/-- **The invariant is preserved by the rectangle of the next location.** -/
theorem inv_step (L : C.Loc) (ℓ : List C.Loc) (f : C.Q → Symp G.B F2) (c : ℝ)
    (Φ : (G.EncQ C → F2) → ℂ) (ψ : (C.Q → F2) → ℂ) (x : G.RectLoc (C.frag.op L).kind → F2)
    (h : H.Inv (L :: ℓ) f c Φ ψ) :
    H.Inv ℓ (G.frameStep C L f x).1 (c * H.wt L f x) (G.rectOp C L x *ᵥ Φ)
      ((C.frag.op L).locMat (G.frameStep C L f x).2 *ᵥ ψ) := by
  obtain ⟨hnd, hpw, D, ω, hE, hI1, hI2, hI3, hI4, hI5⟩ := h
  have hLsupp : ∀ j, (C.frag.op L).qubit j ∈ (C.frag.op L).support :=
    fun j => mem_map_of_mem _ (mem_univ j)
  have hin : ∀ j, ω ((C.frag.op L).qubit j) = if (C.frag.op L).kind.IsPrep then freshEnc G.B
      else H.enc (f ((C.frag.op L).qubit j)) :=
    fun j => hI3 _ L (List.find?_cons_of_pos (by simpa using hLsupp j))
  have hD : ∀ s, G.embGate C L s ∉ D := by
    rintro (⟨j, b⟩ | a) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp j)
    · exact hI2 L (.inl a) hs List.mem_cons_self
  have hDec : ∀ j s, G.embEC C L j s ∉ D := by
    rintro j (b | e) hs
    · exact (hI1 _ b hs).1 L List.mem_cons_self (hLsupp _)
    · exact hI2 L _ hs List.mem_cons_self
  have hfresh : (C.frag.op L).kind.IsPrep → ∀ j,
      ManyBody.placeAt (X := fun _ : C.Q => F2) ((C.frag.op L).qubit j) freshProj *ᵥ ψ = ψ := by
    intro hp j
    have := hI4 ((C.frag.op L).qubit j)
    rwa [hin j, ite_eq_left hp, conjTranspose_freshEnc_mul] at this
  have hzero : (C.frag.op L).kind.IsPrep → ∀ j, f ((C.frag.op L).qubit j) = 0 :=
    fun hp j => hI5 _ L (List.find?_cons_of_pos (by simpa using hLsupp j)) hp
  obtain ⟨D', ω', hE', hsub, hnew, hval, hoff⟩ := H.rect_step L f x hE hin hD hDec hfresh hzero
  have hmeasLast : (C.frag.op L).kind.IsMeas → ∀ j, ∀ L' ∈ ℓ,
      (C.frag.op L).qubit j ∉ (C.frag.op L').support := fun hm j L' hL' hq =>
    ((List.pairwise_cons.1 (hpw _)).1 L' hL' (hLsupp j) hq).2 hm
  have hnotL : ∀ q, q ∉ (C.frag.op L).support → ¬∃ j, (C.frag.op L).qubit j = q :=
    fun q hq ⟨j, hj⟩ => hq (hj ▸ hLsupp j)
  refine ⟨(List.nodup_cons.1 hnd).2, fun q => (List.pairwise_cons.1 (hpw q)).2, D', ω', hE',
    ?_, ?_, ?_, ?_, ?_⟩
  · intro q b hqb
    by_cases hold : (.inl (q, b) : G.EncQ C) ∈ D
    · obtain ⟨h1, h2⟩ := hI1 q b hold
      refine ⟨fun L' hL' => h1 L' (List.mem_cons_of_mem _ hL'), ?_⟩
      rw [hoff q (hnotL q (h1 L List.mem_cons_self))]
      exact h2
    · rcases hnew _ hqb hold with ⟨a, ha⟩ | ⟨hm, j, b', hj⟩
      · exact absurd ha Sum.inl_ne_inr
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        refine ⟨hmeasLast hm j, ?_⟩
        rw [hval j, ite_eq_left hm]
        exact H.measEnc_zero _ _
  · intro L' a ha hL'
    by_cases hold : (.inr (L', a) : G.EncQ C) ∈ D
    · exact hI2 L' a hold (List.mem_cons_of_mem _ hL')
    · rcases hnew _ ha hold with ⟨a', ha'⟩ | ⟨-, j, b', hj⟩
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at ha'
        exact (List.nodup_cons.1 hnd).1 (ha'.1 ▸ hL')
      · exact Sum.inr_ne_inl hj
  · intro q L' hL'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      obtain ⟨hp, hm⟩ := (List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL'
      rw [hval j, ite_eq_right hm, ite_eq_right hp]
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [hoff q hq, frameStep_fst_of_not _ _ _ _ hq]
      exact hI3 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL')
  · intro q
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [hval j]
      by_cases hm : (C.frag.op L).kind.IsMeas
      · rw [ite_eq_left hm, mulVec_mulVec, Op.locMat_eq_placeAlong, ← Op.placeAlong_placeAt,
          ← ManyBody.placeAlong_mul, H.measEnc_proj _ hm]
      · rw [ite_eq_right hm, H.enc_isometry, ManyBody.placeAt_one, one_mulVec]
    · have hc : Commute (ManyBody.placeAt (X := fun _ : C.Q => F2) q ((ω q)ᴴ * ω q))
          ((C.frag.op L).locMat (G.frameStep C L f x).2) := by
        rw [Op.locMat_eq_placeAlong, ManyBody.placeAt]
        refine ManyBody.commute_placeAlong_of_disjoint _ ?_ _ _
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨u, -, rfl⟩ := mem_map.1 h1
        obtain ⟨j, -, hj⟩ := mem_map.1 h2
        exact hq ⟨j, hj⟩
      rw [hoff q hq, mulVec_mulVec, hc.eq, ← mulVec_mulVec, hI4 q]
  · intro q L' hL' hp'
    have hL'mem := List.mem_of_find?_eq_some hL'
    have hqL' : q ∈ (C.frag.op L').support := by simpa using List.find?_some hL'
    by_cases hq : ∃ j, (C.frag.op L).qubit j = q
    · obtain ⟨j, rfl⟩ := hq
      exact absurd hp' ((List.pairwise_cons.1 (hpw _)).1 L' hL'mem (hLsupp j) hqL').1
    · have hqL : q ∉ (C.frag.op L).support := fun hs => hq (by simpa [Op.support] using hs)
      rw [frameStep_fst_of_not _ _ _ _ hq]
      exact hI5 q L' (by rw [List.find?_cons_of_neg (by simpa using hqL)]; exact hL') hp'

/-- At the end, the squared norm of the encoded vector is the weight times the squared norm of
the simulated vector. -/
theorem inv_vecNormSq_eq {f : C.Q → Symp G.B F2} {c : ℝ} {Φ : (G.EncQ C → F2) → ℂ}
    {ψ : (C.Q → F2) → ℂ} (h : H.Inv (C := C) [] f c Φ ψ) : vecNormSq Φ = c * vecNormSq ψ := by
  obtain ⟨-, -, D, ω, hE, hI1, -, -, hI4, -⟩ := h
  exact hE.vecNormSq_eq (vanishOff_enc ω ψ D fun q b hqb => (hI1 q b hqb).2) hI4

/-- **The simulation relation of logical gadgets** for a well-formed circuit. -/
noncomputable def simRel (hC : C.frag.WellFormed) : G.SimRel C where
  Rel := H.Inv
  wt := H.wt
  init := H.inv_init hC
  step L ℓ f c Φ ψ x h := H.inv_step L ℓ f c Φ ψ x h
  vecNormSq_eq _ _ _ _ h := H.inv_vecNormSq_eq h
  sum_wt L f b hb := H.sum_wt L f b hb

end IsLogical

end Gadgets

end FTQCLean.Tower
