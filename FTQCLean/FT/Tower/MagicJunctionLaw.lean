/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicJunction
import FTQCLean.FT.Tower.UnencodePreparesStep
import FTQCLean.FT.Tower.Tableau.Norm
import FTQCLean.FT.Tower.FrameReduction

/-!
# Record law and faults of a fragment followed by the junction

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate through an
encoded ancilla; `FTQCLean/FT/Tower/MagicJunction.lean` builds this library's preparation of the
magic ancilla, a circuit `X'` followed by a junction of four locations (`magicOut X'`). This
file gives the record law and the faults of such a composite in terms of those of `X'`.

For two fragments glued in sequence (`Frag.glue`):

* summing the ideal record law of the glued pair over the records of the second fragment gives
  the ideal record law of the first (`Frag.sum_recLaw_glue`): the branch operators of every
  fragment form a complete set of Kraus operators, so no hypothesis on the second fragment is
  needed. In particular a record of the glued pair of nonzero probability restricts to a record
  of the first fragment of nonzero probability (`Frag.recLaw_inl_ne_zero_of_glue`);
* faults on a fault path of the glued pair, acting on the qubits of their locations, restrict to
  such faults of each fragment, on the part of the fault path in that fragment
  (`Frag.adm_glue_inl`, `Frag.adm_glue_inr`).

For the composite `magicOut X'`, when no junction location is on the fault path the junction
faults vanish, the two junction measurements are not flipped, and the residual of the composite
is the residual `r` of `X'` on `O` plus the logical Pauli operator whose exponents are the `X`
and `Z` parts of `r` at the extra qubit `a'` (`residual_magicOut_of_notMem`).

## Main statements

* `FTQCLean.Tower.Frag.sum_recLaw_glue`: the record law of the first fragment is a marginal.
* `FTQCLean.Tower.Frag.adm_glue_inl`, `FTQCLean.Tower.Frag.adm_glue_inr`: restricted faults.
* `FTQCLean.Tower.sum_recLaw_magicOut`, `FTQCLean.Tower.recLaw_magicOut_ne_zero`: the record law
  of `X'` is a marginal of that of the composite.
* `FTQCLean.Tower.adm_choiFaults`, `FTQCLean.Tower.adm_junctionFaults`: restricted faults of the
  composite.
* `FTQCLean.Tower.flip_junctionFaults_eq_zero`: no junction fault, no junction flip.
* `FTQCLean.Tower.residual_magicOut_of_notMem`: the residual of the composite when no junction
  location is faulty.
-/

open Finset Matrix

namespace FTQCLean.Tower

namespace Frag

section Glue

variable {Q₁ Q₂ I : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
  (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

/-- **The record law of the first fragment of a glued pair is a marginal**: the ideal
probabilities of the records of the glued pair that restrict to `s₁` on the first fragment add
up to the ideal probability of `s₁`. The branch operators of the second fragment form a complete
set of Kraus operators (Gottesman, eq. (6.61)), so nothing is assumed about it. -/
theorem sum_recLaw_glue (s₁ : P₁.Loc → F2) :
    ∑ s₂ : P₂.Loc → F2, (P₁.glue P₂ ι₁ ι₂).recLaw (Sum.elim s₁ s₂) = P₁.recLaw s₁ := by
  let P₂' : Frag (Q₁ ⊕ Q₂) :=
    { Loc := P₂.Loc
      op := fun l => (P₂.op l).map (glueMap ι₁ ι₂)
      order := P₂.order
      nodup := P₂.nodup
      mem_order := P₂.mem_order }
  have h₂ : ∀ s₂ : P₂.Loc → F2, ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2)
      (glueMap ι₁ ι₂) (P₂.locOp s₂) = P₂'.locOp s₂ := fun s₂ => by
    have h := prod_map_embed P₂ (glueMap ι₁ ι₂) id (fun l => (P₂.op l).map (glueMap ι₁ ι₂))
      (fun _ => rfl) s₂
    rw [List.map_id] at h
    exact h.symm
  have key : ∀ s₂ : P₂.Loc → F2, (P₁.glue P₂ ι₁ ι₂).recLaw (Sum.elim s₁ s₂) =
      Noiseless.nsq (P₂'.locOp s₂ *ᵥ (ManyBody.placeAlong (X := fun _ : Q₁ ⊕ Q₂ => F2)
        Function.Embedding.inl (P₁.locOp s₁) *ᵥ Pi.single 0 1)) := fun s₂ => by
    refine ((P₁.glue P₂ ι₁ ι₂).recLaw_eq_nsq _).trans ?_
    exact (congrArg (fun M => Noiseless.nsq (M *ᵥ Pi.single 0 1))
      (locOp_glue P₁ P₂ ι₁ ι₂ (Sum.elim s₁ s₂))).trans (congrArg Noiseless.nsq
        ((Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg (· *ᵥ _) (h₂ s₂))))
  refine (Finset.sum_congr rfl fun s₂ _ => key s₂).trans ?_
  rw [Tableau.sum_nsq_locOp_mulVec P₂', Noiseless.placeAlong_inl_mulVec_vac,
    Tableau.nsq_mulVec_of_isometry _ Noiseless.conjTranspose_zeroExt_mul, recLaw_eq_nsq]

/-- **A record of a glued pair of nonzero probability restricts to a record of the first
fragment of nonzero probability.** -/
theorem recLaw_inl_ne_zero_of_glue {s : (P₁.glue P₂ ι₁ ι₂).Loc → F2}
    (hs : (P₁.glue P₂ ι₁ ι₂).recLaw s ≠ 0) : P₁.recLaw (fun l => s (Sum.inl l)) ≠ 0 := by
  intro h0
  rw [← sum_recLaw_glue P₁ P₂ ι₁ ι₂] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun s₂ _ => le_of_le_of_eq
    (Noiseless.nsq_nonneg _) ((P₁.glue P₂ ι₁ ι₂).recLaw_eq_nsq _).symm).1 h0
      (fun l => s (Sum.inr l)) (mem_univ _)
  have he : Sum.elim (fun l => s (Sum.inl l)) (fun l => s (Sum.inr l)) = s :=
    Sum.elim_comp_inl_inr s
  rw [he] at h
  exact hs h

variable {P₁ P₂ ι₁ ι₂}

/-- **Faults of a glued pair restricted to the first fragment**: faults on the fault path `Φ`
acting on the qubits of their locations restrict to faults of the first fragment on the part of
`Φ` in it, acting on the qubits of their locations. -/
theorem adm_glue_inl {Φ : Finset (P₁.glue P₂ ι₁ ι₂).Loc}
    {F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2} (h : (P₁.glue P₂ ι₁ ι₂).Adm Φ F) :
    P₁.Adm (Φ.preimage Sum.inl Sum.inl_injective.injOn)
      (fun l => Symp.comap Sum.inl (F (Sum.inl l))) :=
  ⟨fun l hl => (congrArg (Symp.comap Sum.inl)
      (h.1 (Sum.inl l) fun h' => hl (mem_preimage.2 h'))).trans (map_zero _),
    fun l => Gadgets.support_comap_subset (P₁.op l) Function.Embedding.inl (h.2 (Sum.inl l))⟩

/-- **Faults of a glued pair restricted to the second fragment**: faults on the fault path `Φ`
acting on the qubits of their locations restrict to faults of the second fragment, read on its
qubits, on the part of `Φ` in it, acting on the qubits of their locations. -/
theorem adm_glue_inr {Φ : Finset (P₁.glue P₂ ι₁ ι₂).Loc}
    {F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2} (h : (P₁.glue P₂ ι₁ ι₂).Adm Φ F) :
    P₂.Adm (Φ.preimage Sum.inr Sum.inr_injective.injOn)
      (fun l => Symp.comap (glueMap ι₁ ι₂) (F (Sum.inr l))) :=
  ⟨fun l hl => (congrArg (Symp.comap (glueMap ι₁ ι₂))
      (h.1 (Sum.inr l) fun h' => hl (mem_preimage.2 h'))).trans (map_zero _),
    fun l => Gadgets.support_comap_subset (P₂.op l) (glueMap ι₁ ι₂) (h.2 (Sum.inr l))⟩

end Glue

end Frag

/-! ### The composite circuit -/

section Composite

variable {Out O : Type} (X' : OutCirc Out (O ⊕ Unit))

/-- **The record law of `X'` is a marginal of that of the composite** `magicOut X'`: summing over
the records of the junction gives the ideal law of `X'`. -/
theorem sum_recLaw_magicOut (s₁ : X'.circ.Loc → F2) :
    ∑ s₂ : Fin 4 → F2, (magicOut X').circ.frag.recLaw (Sum.elim s₁ s₂) =
      X'.circ.frag.recLaw s₁ :=
  Frag.sum_recLaw_glue X'.circ.frag junctionFrag (choiIn X') junctionIn s₁

variable {X'}

/-- A record of the composite of nonzero probability restricts to a record of `X'` of nonzero
probability. -/
theorem recLaw_magicOut_ne_zero {s : (magicOut X').circ.Loc → F2}
    (hs : (magicOut X').circ.frag.recLaw s ≠ 0) :
    X'.circ.frag.recLaw (fun l => s (Sum.inl l)) ≠ 0 :=
  Frag.recLaw_inl_ne_zero_of_glue X'.circ.frag junctionFrag (choiIn X') junctionIn hs

/-- **The faults of the composite at the locations of `X'`**, on the part of the fault path in
`X'`, act on the qubits of their locations. -/
theorem adm_choiFaults {Φ : Finset (magicOut X').circ.Loc}
    {F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2}
    (h : (magicOut X').circ.frag.Adm Φ F) :
    X'.circ.frag.Adm (Φ.preimage Sum.inl Sum.inl_injective.injOn) (choiFaults X' F) :=
  Frag.adm_glue_inl h

/-- **The faults of the composite at the junction** vanish off the part of the fault path in the
junction and act on the qubits of their locations. -/
theorem adm_junctionFaults {Φ : Finset (magicOut X').circ.Loc}
    {F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2}
    (h : (magicOut X').circ.frag.Adm Φ F) :
    junctionFrag.Adm (Φ.preimage Sum.inr Sum.inr_injective.injOn) (junctionFaults X' F) :=
  Frag.adm_glue_inr h

/-- **No junction fault, no junction flip**: if no junction location is on the fault path, the
junction faults vanish and flip no outcome of the junction. -/
theorem flip_junctionFaults_eq_zero {Φ : Finset (magicOut X').circ.Loc}
    {F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2}
    (h : (magicOut X').circ.frag.Adm Φ F) (hΦ : ∀ j : Fin 4, Sum.inr j ∉ Φ) :
    junctionFrag.flip (junctionFaults X' F) = 0 := by
  have h0 : junctionFaults X' F = 0 :=
    funext fun j => (adm_junctionFaults h).1 j fun hj => hΦ j (mem_preimage.1 hj)
  rw [h0, Frag.flip_zero]

/-- **The residual of the composite when no junction location is faulty** (this library's
construction; the source, Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the
magic ancilla in a concatenated code). For faults on a fault path `Φ` without junction location,
acting on the qubits of their locations, the residual of the composite at the ideal record `s`
is the residual `r` of `X'` on `O` at the restricted record plus the logical Pauli operator
`X^{a ℓ} Z^{b w}`, where `a` and `b` are the `X` and `Z` parts of `r` at the extra qubit `a'`. -/
theorem residual_magicOut_of_notMem (fr : (X'.circ.Loc → F2) → Symp (O ⊕ Unit) F2)
    (ℓ w : O → F2) {Φ : Finset (magicOut X').circ.Loc}
    {F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2}
    (hF : (magicOut X').circ.frag.Adm Φ F) (hΦ : ∀ j : Fin 4, Sum.inr j ∉ Φ)
    (s : (magicOut X').circ.Loc → F2) :
    (magicOut X').residual (magicFr X' fr ℓ w) F s =
      Symp.comap Sum.inl (X'.residual fr (choiFaults X' F) fun l => s (Sum.inl l)) +
        junctionPauli ℓ w
          (X'.residual fr (choiFaults X' F) (fun l => s (Sum.inl l)) (.inl (.inr ())))
          (X'.residual fr (choiFaults X' F) (fun l => s (Sum.inl l)) (.inr (.inr ()))) := by
  have h := residual_magicOut X' fr ℓ w F hF.2 s
  rw [flip_junctionFaults_eq_zero hF hΦ, Pi.zero_apply, Pi.zero_apply, add_zero, add_zero] at h
  exact h

end Composite

end FTQCLean.Tower
