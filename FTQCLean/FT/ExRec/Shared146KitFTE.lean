/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Shared146KitCut
import FTQCLean.FT.Generic.KitUnivFrag

/-!
# The levels compiled from a fault-tolerant kit are fault tolerant with environment blocks

For a kit of gadgets that is fault tolerant in the sense of Definition 10.5 for the gadgets
alone (`HilbertMB.Kit.IsFT`: in every realization of a gadget with any persistent
environment), the level compiled from the kit, extended by environment blocks
(`SegLevel.addEnv`), has fault-tolerant gadgets inside every realization that reaches the
environment blocks through their environments only (`SegLevel.IsFTE`): the gadget of a
location is a realization of the gadget alone whose environment contains the shared one.

## Main statements

* `Kit.isFTEF_level_addEnv`: a kit fault tolerant with fragile shapes gives a level fault tolerant
  with environment blocks and fragile locations.
* `Kit.isFTE_level_addEnv`: `K.IsFT t` gives `IsFTE t` for the level with environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Cutting the systems along embeddings -/

section Cut

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- The systems of `κ`, off the image of `ι`. -/
private def offEmb {Z : Type} [Fintype Z] (ι : α ↪ β) (κ : Z ↪ β) (hd : ∀ a z, ι a ≠ κ z) :
    Z ↪ {b // b ∉ univ.map ι} :=
  ⟨fun z => ⟨κ z, by simpa using fun a => hd a z⟩,
    fun _ _ h => κ.injective (congrArg Subtype.val h)⟩

/-- The systems off the images of `ι` and `κ`. -/
private def Off {Z : Type} [Fintype Z] (ι : α ↪ β) (κ : Z ↪ β) (hd : ∀ a z, ι a ≠ κ z) : Type :=
  {q : {b // b ∉ univ.map ι} // q ∉ univ.map (offEmb ι κ hd)}

/-- The systems off the images of `ι` and `κ` are finitely many. -/
private instance {Z : Type} [Fintype Z] (ι : α ↪ β) (κ : Z ↪ β) (hd : ∀ a z, ι a ≠ κ z) :
    Fintype (Off ι κ hd) :=
  inferInstanceAs (Fintype {q : {b // b ∉ univ.map ι} // q ∉ univ.map (offEmb ι κ hd)})

/-- The systems off the images of `ι` and `κ` have decidable equality. -/
private instance {Z : Type} [Fintype Z] (ι : α ↪ β) (κ : Z ↪ β) (hd : ∀ a z, ι a ≠ κ z) :
    DecidableEq (Off ι κ hd) :=
  inferInstanceAs (DecidableEq {q : {b // b ∉ univ.map ι} // q ∉ univ.map (offEmb ι κ hd)})

/-- A configuration of the systems `β` cut into its parts on the images of `ι` and of `κ`, and
off them. -/
private noncomputable def envCut {Z : Type} [Fintype Z] (ι : α ↪ β) (κ : Z ↪ β)
    (hd : ∀ a z, ι a ≠ κ z) (E : Type) : (β → E) ≃ (α → E) × ((Z → E) × (Off ι κ hd → E)) :=
  (cutE ι E).trans (Equiv.prodCongr (Equiv.refl _) (cutE (offEmb ι κ hd) E))

end Cut

/-- Regrouping `(a × b) × (c × (d × e))` as `(a × (c × d)) × (b × e)`. -/
private def shuf (a b c d e : Type) : (a × b) × (c × (d × e)) ≃ (a × (c × d)) × (b × e) where
  toFun x := ((x.1.1, (x.2.1, x.2.2.1)), (x.1.2, x.2.2.2))
  invFun x := ((x.1.1, x.2.1), (x.1.2.1, (x.1.2.2, x.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conjugation by an operator whose rows are relabelled. -/
private theorem submatrix_conj {a b c : Type} [Fintype b] (M : Matrix a b ℂ) (e : c ≃ a)
    (N : Matrix b b ℂ) :
    M.submatrix e id * N * (M.submatrix e id)ᴴ = (M * N * Mᴴ).submatrix e e := by
  ext x y
  simp [Matrix.mul_apply]

/-! ### The gadget of a location with a shared environment, in decoded coordinates -/

section DecCut

variable {Lb Lb' Rb Eb W : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] [Fintype W] [DecidableEq W]
  {V P α Z : Type} [Fintype V]
  [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype Z]
  [DecidableEq Z] (eb : P ≃ V × W) (ι₀ : α ↪ V) (ι : α × W ↪ P) (κ : Z ↪ P)
  (hd : ∀ a z, ι a ≠ κ z)

/-- **The physical systems and their environments, cut along a gadget with a shared
environment**: the registers of the systems of the blocks `ι₀ α`, the environments of the
systems `ι (α × W)` and `κ Z`, and the rest. -/
private noncomputable def physCut :
    (P → Lb) × (P → Eb) ≃ ((α × W → Lb) × ((α × W → Eb) × (Z → Eb))) ×
      (({v // v ∉ univ.map ι₀} → W → Lb) × (Off ι κ hd → Eb)) :=
  (Equiv.prodCongr ((cur eb Lb).symm.trans ((cutE ι₀ (W → Lb)).trans
    (Equiv.prodCongr (Equiv.curry α W Lb).symm (Equiv.refl _)))) (envCut ι κ hd Eb)).trans
    (shuf _ _ _ _ _)

/-- **The syndromes of the blocks with the environments of their systems, cut along a gadget
with a shared environment**: the syndromes of the blocks `ι₀ α`, the environments of the
systems `ι (α × W)` and `κ Z`, and the rest. -/
private noncomputable def synCut :
    (V → Rb × (W → Eb)) ≃ ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ×
      (({v // v ∉ univ.map ι₀} → Rb) × (Off ι κ hd → Eb)) :=
  ((BlockCode.pairEquiv V Rb (W → Eb)).trans
    (Equiv.prodCongr (cutE ι₀ Rb) ((cur eb Eb).trans (envCut ι κ hd Eb)))).trans
    (shuf _ _ _ _ _)

/-- **The decoded register cut along a gadget with a shared environment**: the logical
systems and the syndromes of the blocks `ι₀ α`, the environments of the systems `ι (α × W)`
and `κ Z`, and the rest. -/
private noncomputable def decCut :
    (V → Lb') × (V → Rb × (W → Eb)) ≃
      ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ×
      (({v // v ∉ univ.map ι₀} → Lb') × (({v // v ∉ univ.map ι₀} → Rb) × (Off ι κ hd → Eb))) :=
  (Equiv.prodCongr (cutE ι₀ Lb') (synCut eb ι₀ ι κ hd)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- **An operator on the syndromes and environments of a gadget with a shared environment,
tensored with the identity** on the other syndromes and environments. -/
private noncomputable def sliftE
    (M : Matrix ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    Matrix (V → Rb × (W → Eb)) (V → Rb × (W → Eb)) ℂ :=
  klift (synCut eb ι₀ ι κ hd) M

/-- **An operator of a gadget with a shared environment in decoded coordinates, tensored with
the identity** on the other blocks and environments. -/
private noncomputable def dliftE
    (M : Matrix ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb))))
      ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ℂ) :
    Matrix ((V → Lb') × (V → Rb × (W → Eb))) ((V → Lb') × (V → Rb × (W → Eb))) ℂ :=
  klift (decCut eb ι₀ ι κ hd) M

omit [DecidableEq α] in
/-- A product over the blocks split into the blocks `ι₀ α` and the rest. -/
private theorem prod_split (f : V → ℂ) :
    ∏ v, f v = (∏ c, f (ι₀ c)) * ∏ v : {v // v ∉ univ.map ι₀}, f v := by
  rw [← Finset.prod_mul_prod_compl (univ.map ι₀), Finset.prod_map,
    Finset.prod_subtype ((univ.map ι₀)ᶜ) (fun _ => mem_compl)]

/-- The identity on a product of three factors, split after the second. -/
private theorem one_apply_prod3 {a b c : Type} [DecidableEq a] [DecidableEq b] [DecidableEq c]
    (p q : a × (b × c)) :
    (1 : Matrix (a × (b × c)) (a × (b × c)) ℂ) p q =
      (1 : Matrix (a × b) (a × b) ℂ) (p.1, p.2.1) (q.1, q.2.1) *
        (1 : Matrix c c ℂ) p.2.2 q.2.2 := by
  rw [one_apply_prod, one_apply_prod, one_apply_prod, mul_assoc]

omit [DecidableEq α] [DecidableEq Z] in
/-- **The decoder of the blocks with a shared environment, cut along a gadget**: the decoder
of the blocks `ι₀ α` with the identity on the environments of the gadget, tensor the decoder of
the other blocks with the identity on the other environments. -/
private theorem wd_eq_kron (Q : BlockCode (W → Lb) Lb' Rb) (e₀ : W → Eb) :
    wd Q eb e₀ =
      (((gd Q (Equiv.refl (α × W)) ⊗ₖ
          (1 : Matrix ((α × W → Eb) × (Z → Eb)) ((α × W → Eb) × (Z → Eb)) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id) ⊗ₖ
        ((Q.gDec {v // v ∉ univ.map ι₀} ⊗ₖ
          (1 : Matrix (Off ι κ hd → Eb) (Off ι κ hd → Eb) ℂ)).submatrix
          (Equiv.prodAssoc _ _ _).symm id)).submatrix
        (decCut eb ι₀ ι κ hd) (physCut eb ι₀ ι κ hd) := by
  ext ⟨l, s⟩ ⟨σ, ε⟩
  have hL : wd Q eb e₀ (l, s) (σ, ε) =
      (∏ v, Q.D (l v, (s v).1) fun w => σ (eb.symm (v, w))) *
        (1 : Matrix (P → Eb) (P → Eb) ℂ) (cur eb Eb fun v => (s v).2) ε := by
    rw [← one_apply_equiv (cur eb Eb).symm, Equiv.symm_apply_apply, EnvCode.one_apply_pi,
      ← Finset.prod_mul_distrib]
    rfl
  rw [hL, prod_split ι₀, ← one_apply_equiv (envCut ι κ hd Eb), one_apply_prod3,
    mul_mul_mul_comm]
  rfl

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] [DecidableEq W] [Fintype V]
  [Fintype P] [DecidableEq α] [DecidableEq Z] in
/-- The part of a configuration read by a gadget with a shared environment, cut out. -/
private theorem physCut_fst (hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2)) (p : (P → Lb) × (P → Eb)) :
    (physCut eb ι₀ ι κ hd p).1 = (p.1 ∘ ι, (p.2 ∘ ι, p.2 ∘ κ)) := by
  refine Prod.ext (funext fun a => congrArg p.1 ?_) rfl
  change eb.symm (ι₀ a.1, a.2) = ι a
  rw [← hι a, Equiv.symm_apply_apply]

omit [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] [DecidableEq W] [Fintype V]
  [Fintype P] [DecidableEq α] [DecidableEq Z] in
/-- **Two configurations agree off the part read by a gadget with a shared environment** if and
only if their remaining parts agree. -/
private theorem physCut_snd_eq_iff (hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2))
    (p q : (P → Lb) × (P → Eb)) :
    (physCut eb ι₀ ι κ hd p).2 = (physCut eb ι₀ ι κ hd q).2 ↔
      (∀ b, (∀ a, ι a ≠ b) → p.1 b = q.1 b) ∧
        (∀ b, (∀ a, ι a ≠ b) → (∀ z, κ z ≠ b) → p.2 b = q.2 b) := by
  have hι' : ∀ b, (∀ a, ι a ≠ b) → (eb b).1 ∉ univ.map ι₀ := fun b hb h => by
    obtain ⟨c, -, hc⟩ := mem_map.1 h
    refine hb (c, (eb b).2) (eb.injective ?_)
    rw [hι, hc]
  constructor
  · intro h
    refine ⟨fun b hb => ?_, fun b hb hz => ?_⟩
    · have := congrFun (congrFun (congrArg Prod.fst h) ⟨(eb b).1, hι' b hb⟩) (eb b).2
      change p.1 (eb.symm ((eb b).1, (eb b).2)) = q.1 (eb.symm ((eb b).1, (eb b).2)) at this
      rwa [Prod.mk.eta, Equiv.symm_apply_apply] at this
    · have hb' : b ∉ univ.map ι := by simpa [mem_map] using hb
      have hz' : (⟨b, hb'⟩ : {b // b ∉ univ.map ι}) ∉ univ.map (offEmb ι κ hd) := by
        simp only [mem_map, mem_univ, true_and, not_exists]
        exact fun z h => hz z (congrArg Subtype.val h)
      exact congrFun (congrArg Prod.snd h)
        (show Off ι κ hd from (⟨⟨b, hb'⟩, hz'⟩ : {q : {b // b ∉ univ.map ι} //
          q ∉ univ.map (offEmb ι κ hd)}))
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun v => funext fun w => h1 _ fun a ha => v.property ?_)
      (funext fun o => h2 _ (fun a ha => (Subtype.val o).property ?_) fun z hz => o.property ?_)
    · have h := hι a
      rw [ha, Equiv.apply_symm_apply] at h
      rw [(Prod.mk.inj h).1]
      exact mem_map_of_mem ι₀ (mem_univ _)
    · rw [← ha]
      exact mem_map_of_mem ι (mem_univ a)
    · exact mem_map.2 ⟨z, mem_univ z, Subtype.ext hz⟩

omit [Fintype Lb] [Fintype Eb] [DecidableEq W] [DecidableEq α] [DecidableEq Z] in
/-- **An operator placed on a gadget with a shared environment** is the operator tensor the
identity on the rest. -/
private theorem placeEnv_eq_klift (hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2))
    (N : Matrix ((α × W → Lb) × ((α × W → Eb) × (Z → Eb)))
      ((α × W → Lb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    placeEnv ι κ N = klift (physCut eb ι₀ ι κ hd) N := by
  ext p q
  rw [placeEnv_apply, klift, submatrix_apply, kroneckerMap_apply, physCut_fst eb ι₀ ι κ hd hι p,
    physCut_fst eb ι₀ ι κ hd hι q, Matrix.one_apply]
  by_cases h : (physCut eb ι₀ ι κ hd p).2 = (physCut eb ι₀ ι κ hd q).2
  · rw [ite_eq_left ((physCut_snd_eq_iff eb ι₀ ι κ hd hι p q).1 h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (mt (physCut_snd_eq_iff eb ι₀ ι κ hd hι p q).2 h), ite_eq_right h,
      mul_zero]

/-- **An operator of a gadget with a shared environment, placed, in decoded coordinates**, is
its decoded operator tensor the identity on the other blocks and environments. -/
private theorem dconj_placeEnv (Q : BlockCode (W → Lb) Lb' Rb) (e₀ : W → Eb)
    (hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2))
    (N : Matrix ((α × W → Lb) × ((α × W → Eb) × (Z → Eb)))
      ((α × W → Lb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    dconj Q eb e₀ (placeEnv ι κ N) = klift (decCut eb ι₀ ι κ hd)
      (((gd Q (Equiv.refl (α × W)) ⊗ₖ
          (1 : Matrix ((α × W → Eb) × (Z → Eb)) ((α × W → Eb) × (Z → Eb)) ℂ)) * N *
        (gd Q (Equiv.refl (α × W)) ⊗ₖ
          (1 : Matrix ((α × W → Eb) × (Z → Eb)) ((α × W → Eb) × (Z → Eb)) ℂ))ᴴ).submatrix
        (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm) := by
  have hr : ((Q.gDec {v // v ∉ univ.map ι₀} ⊗ₖ
      (1 : Matrix (Off ι κ hd → Eb) (Off ι κ hd → Eb) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id) *
      (1 : Matrix (({v // v ∉ univ.map ι₀} → W → Lb) × (Off ι κ hd → Eb))
        (({v // v ∉ univ.map ι₀} → W → Lb) × (Off ι κ hd → Eb)) ℂ) *
      ((Q.gDec {v // v ∉ univ.map ι₀} ⊗ₖ
      (1 : Matrix (Off ι κ hd → Eb) (Off ι κ hd → Eb) ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id)ᴴ = 1 := by
    rw [submatrix_conj, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Q.gDec_unitary, Matrix.mul_one, one_kronecker_one,
      submatrix_one_equiv]
  rw [dconj, wd_eq_kron eb ι₀ ι κ hd Q e₀, placeEnv_eq_klift eb ι₀ ι κ hd hι, klift, klift,
    conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hr, submatrix_conj]

omit [Fintype P] [DecidableEq P] [Fintype α] [Fintype Z] in
/-- **The filters of a code with environments**, entry by entry: the filters of the code on the
syndromes times the identity on the environments. -/
private theorem envExt_gFilt_apply (Q : BlockCode (W → Lb) Lb' Rb) (e₀ : W → Eb) (S : Finset V)
    (τ : V → ℕ) (s s' : V → Rb × (W → Eb)) :
    (Q.envExt (W → Eb) e₀).gFilt S τ s s' =
      Q.gFilt S τ (fun v => (s v).1) (fun v => (s' v).1) *
        (1 : Matrix (V → W → Eb) (V → W → Eb) ℂ) (fun v => (s v).2) fun v => (s' v).2 := by
  rw [EnvCode.one_apply_pi]
  simp only [BlockCode.gFilt, piKron_apply]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs
  · rfl
  · exact one_apply_prod _ _

omit [DecidableEq Z] in
/-- **The filters of a code with environments on the blocks `ι₀ α`**, cut along a gadget with
a shared environment: the filters of the code on the blocks `α` tensor the identity on the
environments of the gadget, tensor the identity on the rest. -/
private theorem envExt_gFilt_map (Q : BlockCode (W → Lb) Lb' Rb) (e₀ : W → Eb) (τ : V → ℕ) :
    (Q.envExt (W → Eb) e₀).gFilt (univ.map ι₀) τ =
      klift (synCut eb ι₀ ι κ hd) (Q.gFilt univ (fun c => τ (ι₀ c)) ⊗ₖ
        (1 : Matrix ((α × W → Eb) × (Z → Eb)) ((α × W → Eb) × (Z → Eb)) ℂ)) := by
  ext s s'
  rw [envExt_gFilt_apply, gFilt_map, lift_eq_klift, ← one_apply_equiv (cur eb Eb),
    ← one_apply_equiv (envCut ι κ hd Eb), one_apply_prod3]
  simp only [klift, submatrix_apply, kroneckerMap_apply]
  rw [one_apply_prod (a := {v // v ∉ univ.map ι₀} → Rb)]
  conv_lhs => rw [mul_mul_mul_comm]
  rfl

omit [Fintype Lb'] [Fintype Rb] [Fintype Eb] [DecidableEq W] [DecidableEq α] [DecidableEq Z] in
/-- **A logical operator times an operator on the syndromes and environments of a gadget with a
shared environment, tensored with the identity**, is the logical operator placed times the
other one tensored with the identity. -/
private theorem klift_decCut_kronecker (U : Matrix (α → Lb') (α → Lb') ℂ)
    (A' : Matrix ((α → Rb) × ((α × W → Eb) × (Z → Eb)))
      ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    klift (decCut eb ι₀ ι κ hd) (U ⊗ₖ A') = lift ι₀ U ⊗ₖ klift (synCut eb ι₀ ι κ hd) A' := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  rw [lift_eq_klift]
  simp only [klift, submatrix_apply, kroneckerMap_apply]
  rw [one_apply_prod (a := {v // v ∉ univ.map ι₀} → Lb')]
  conv_lhs => rw [mul_mul_mul_comm]
  rfl

omit [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [Fintype Eb] [DecidableEq W] [DecidableEq α]
  [DecidableEq Z] in
/-- **An operator on the syndromes and environments of a gadget with a shared environment,
tensored with the identity**, acts on the blocks of the gadget and those of the systems `κ Z`
only. -/
private theorem isSupportedOn_klift_synCut (hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2))
    {S' : Finset V} (h₀ : univ.map ι₀ ⊆ S') (hκ : ∀ z, (eb (κ z)).1 ∈ S')
    (A' : Matrix ((α → Rb) × ((α × W → Eb) × (Z → Eb)))
      ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    Matrix.IsSupportedOn (X := fun _ : V => Rb × (W → Eb)) (klift (synCut eb ι₀ ι κ hd) A')
      S' := by
  have hfst : ∀ σ σ' : V → Rb × (W → Eb), (∀ v ∈ S', σ v = σ' v) →
      (synCut eb ι₀ ι κ hd σ).1 = (synCut eb ι₀ ι κ hd σ').1 := by
    intro σ σ' h
    have h0 : ∀ c, σ (ι₀ c) = σ' (ι₀ c) := fun c => h _ (h₀ (mem_map_of_mem ι₀ (mem_univ c)))
    refine Prod.ext (funext fun c => congrArg Prod.fst (h0 c))
      (Prod.ext (funext fun a => ?_) (funext fun z => ?_))
    · change (σ (eb (ι a)).1).2 (eb (ι a)).2 = (σ' (eb (ι a)).1).2 (eb (ι a)).2
      rw [hι a, h0]
    · change (σ (eb (κ z)).1).2 (eb (κ z)).2 = (σ' (eb (κ z)).1).2 (eb (κ z)).2
      rw [h _ (hκ z)]
  have hsnd : ∀ σ τ σ' τ' : V → Rb × (W → Eb), (∀ v ∈ S', σ v = σ' v) →
      (∀ v ∈ S', τ v = τ' v) → (∀ v ∉ S', σ' v = τ' v) →
      (synCut eb ι₀ ι κ hd σ).2 = (synCut eb ι₀ ι κ hd τ).2 →
      (synCut eb ι₀ ι κ hd σ').2 = (synCut eb ι₀ ι κ hd τ').2 := by
    intro σ τ σ' τ' h1 h2 h4 h
    refine Prod.ext (funext fun v => ?_) (funext fun o => ?_)
    · change (σ' v.val).1 = (τ' v.val).1
      by_cases hv : v.val ∈ S'
      · rw [← h1 _ hv, ← h2 _ hv]
        exact congrFun (congrArg Prod.fst h) v
      · rw [h4 _ hv]
    · change (σ' (eb (Subtype.val (Subtype.val o))).1).2 (eb (Subtype.val (Subtype.val o))).2 =
        (τ' (eb (Subtype.val (Subtype.val o))).1).2 (eb (Subtype.val (Subtype.val o))).2
      by_cases hv : (eb (Subtype.val (Subtype.val o))).1 ∈ S'
      · rw [← h1 _ hv, ← h2 _ hv]
        exact congrFun (congrArg Prod.snd h) o
      · rw [h4 _ hv]
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [klift, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, ite_eq_right ?_, mul_zero]
    intro h
    have hv0 : v ∉ univ.map ι₀ := fun h' => hv (h₀ h')
    refine hne (Prod.ext (congrFun (congrArg Prod.fst h) ⟨v, hv0⟩) (funext fun w => ?_))
    have hb1 : eb.symm (v, w) ∉ univ.map ι := fun hb => by
      obtain ⟨a, -, ha⟩ := mem_map.1 hb
      have h' := hι a
      rw [ha, Equiv.apply_symm_apply] at h'
      exact hv0 ((Prod.mk.inj h').1 ▸ mem_map_of_mem ι₀ (mem_univ _))
    have hb2 : (⟨eb.symm (v, w), hb1⟩ : {b // b ∉ univ.map ι}) ∉ univ.map (offEmb ι κ hd) :=
      fun hb => by
        obtain ⟨z, -, hz⟩ := mem_map.1 hb
        have h' := hκ z
        rw [show κ z = eb.symm (v, w) from congrArg Subtype.val hz, Equiv.apply_symm_apply] at h'
        exact hv h'
    have := congrFun (congrArg Prod.snd h)
      (show Off ι κ hd from (⟨⟨eb.symm (v, w), hb1⟩, hb2⟩ : {q : {b // b ∉ univ.map ι} //
        q ∉ univ.map (offEmb ι κ hd)}))
    change (σ (eb (eb.symm (v, w))).1).2 (eb (eb.symm (v, w))).2 =
      (τ (eb (eb.symm (v, w))).1).2 (eb (eb.symm (v, w))).2 at this
    rwa [Equiv.apply_symm_apply] at this
  · rw [klift, submatrix_apply, submatrix_apply, kroneckerMap_apply, kroneckerMap_apply,
      hfst σ σ' h1, hfst τ τ' h2, Matrix.one_apply, Matrix.one_apply]
    exact congrArg _ (if_congr ⟨hsnd σ τ σ' τ' h1 h2 h4, hsnd σ' τ' σ τ (fun v hv => (h1 v hv).symm)
      (fun v hv => (h2 v hv).symm) h3⟩ rfl rfl)

/-- Tensoring with the identity on the other blocks and environments is multiplicative. -/
private theorem dliftE_mul (M M' : Matrix ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb))))
    ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ℂ) :
    dliftE eb ι₀ ι κ hd (M * M') = dliftE eb ι₀ ι κ hd M * dliftE eb ι₀ ι κ hd M' :=
  klift_mul _ _ _

omit [Fintype Lb'] [Fintype Rb] [Fintype Eb] [DecidableEq W] [DecidableEq α] [DecidableEq Z] in
/-- The zero operator tensored with the identity on the other blocks and environments is zero. -/
private theorem dliftE_zero : dliftE (Lb' := Lb') (Rb := Rb) (Eb := Eb) eb ι₀ ι κ hd 0 = 0 := by
  unfold dliftE
  exact klift_zero _

omit [Fintype Lb'] [Fintype Rb] [Fintype Eb] [DecidableEq W] [DecidableEq α] [DecidableEq Z] in
/-- **A logical operator times an operator on the syndromes and environments of a gadget with a
shared environment, tensored with the identity**, is the logical operator placed times the
other one tensored with the identity. -/
private theorem dliftE_kronecker (U : Matrix (α → Lb') (α → Lb') ℂ)
    (A' : Matrix ((α → Rb) × ((α × W → Eb) × (Z → Eb)))
      ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ℂ) :
    dliftE eb ι₀ ι κ hd (U ⊗ₖ A') = lift ι₀ U ⊗ₖ sliftE eb ι₀ ι κ hd A' :=
  klift_decCut_kronecker eb ι₀ ι κ hd U A'

omit [DecidableEq Z] in
/-- **The filters of a code with environments on the blocks `ι₀ α`**, with the identity on the
logical systems, are the filters of the code on the blocks `α`, with the identity on the logical
systems and the environments of the gadget, tensored with the identity on the rest. -/
private theorem one_kronecker_envExt_gFilt_map (Q : BlockCode (W → Lb) Lb' Rb) (e₀ : W → Eb)
    (τ : V → ℕ) :
    (1 : Matrix (V → Lb') (V → Lb') ℂ) ⊗ₖ (Q.envExt (W → Eb) e₀).gFilt (univ.map ι₀) τ =
      dliftE eb ι₀ ι κ hd ((1 : Matrix (α → Lb') (α → Lb') ℂ) ⊗ₖ
        (Q.gFilt univ (fun c => τ (ι₀ c)) ⊗ₖ
          (1 : Matrix ((α × W → Eb) × (Z → Eb)) ((α × W → Eb) × (Z → Eb)) ℂ))) := by
  rw [dliftE_kronecker, lift_eq_klift, klift_one, envExt_gFilt_map eb ι₀ ι κ hd]
  rfl

/-- **The isometry condition of a family of operators on the syndromes and environments of a
gadget with a shared environment** survives tensoring with the identity on the rest. -/
private theorem sum_sliftE_conjTranspose_mul {I : Type} (s : Finset I)
    (A' : I → Matrix ((α → Rb) × ((α × W → Eb) × (Z → Eb)))
      ((α → Rb) × ((α × W → Eb) × (Z → Eb))) ℂ)
    (h : ∑ k ∈ s, (A' k)ᴴ * A' k = 1) :
    ∑ k ∈ s, (sliftE eb ι₀ ι κ hd (A' k))ᴴ * sliftE eb ι₀ ι κ hd (A' k) = 1 := by
  simp only [sliftE, klift_conjTranspose, ← klift_mul, ← klift_sum]
  rw [h, klift_one]

/-- **Two Kraus sums of gadget operators agreeing on the Hermitian inputs passing a filter agree,
tensored with the identity on the other blocks and environments**, on the Hermitian inputs
passing the filter tensored with the identity. -/
private theorem sum_dliftE_conj_eq {I J : Type}
    {P : Matrix ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb))))
      ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ℂ} (hP : P.IsHermitian)
    {K' : I → Matrix ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb))))
      ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ℂ}
    {G' : J → Matrix ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb))))
      ((α → Lb') × ((α → Rb) × ((α × W → Eb) × (Z → Eb)))) ℂ} (s : Finset I) (s' : Finset J)
    (h : ∀ σ, P * σ = σ → σ.IsHermitian →
      ∑ k ∈ s, K' k * σ * (K' k)ᴴ = ∑ i ∈ s', G' i * σ * (G' i)ᴴ)
    {σ : Matrix ((V → Lb') × (V → Rb × (W → Eb))) ((V → Lb') × (V → Rb × (W → Eb))) ℂ}
    (h1 : dliftE eb ι₀ ι κ hd P * σ = σ) (h2 : σ.IsHermitian) :
    ∑ k ∈ s, dliftE eb ι₀ ι κ hd (K' k) * σ * (dliftE eb ι₀ ι κ hd (K' k))ᴴ =
      ∑ i ∈ s', dliftE eb ι₀ ι κ hd (G' i) * σ * (dliftE eb ι₀ ι κ hd (G' i))ᴴ := by
  simp only [dliftE] at h1 ⊢
  rw [sum_klift_conj, sum_klift_conj,
    sum_conj_kron_one hP _ _ h (klift_mul_eq h1) (h2.submatrix _)]

end DecCut

variable {Lb Lb' : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] [DecidableEq Out]
  (C : ACircuit A' n B M Out) (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb') → ℂ)
  (hφ : star φ ⬝ᵥ φ = 1) (T : Finset (Fin (n + 2)))

/-- **The gadget of a location inside a realization with environment blocks acts as an ideal
location on filtered inputs**, when the gadget of its shape is fault tolerant, or correct without
faults and none of its locations is faulty: the gadget alone with its shared environment, given
by `exists_alone_gad_env`, placed with its environment, in decoded coordinates. -/
private theorem gad_env {t : ℕ} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {En : Finset (B × W ⊕ X × W)} {F' : Finset (Fin (K.nc C + 2))}
    (r : ((K.compile C).cm.addEnv (X × W) (encEnv K.code X φ)
      (encEnv_norm K.code hφ)).EnvRealization (envBlk (X × W) (K.compile C).blk
        (gadT (K.ce C) T)) En Eb F')
    (hEn : univ.map Function.Embedding.inr ⊆ En) (e₀ : W → Eb) (j : Fin (n + 2))
    (m : M × (B → Sc)) (ρ : B ⊕ X → ℕ) {l : List (Fin (K.nc C + 2))}
    [DecidableEq (((K.compile C).cm.addEnv (X × W) (encEnv K.code X φ)
      (encEnv_norm K.code hφ)).OPath l)]
    (hl : l = gadList (K.ce C) j)
    (hK : K.GadFTAt t (C.prog.sh j) (C.prog.sel j m.1) ∨
      nFaults F' l = 0 ∧ K.GadFT0 t (C.prog.sh j) (C.prog.sel j m.1))
    (hρ : ∑ b ∈ univ.map ((C.prog.pos j).trans Function.Embedding.inl), ρ b + nFaults F' l ≤ t) :
    ChanIdeal (C.cm.addEnv X φ hφ) (C.layout.addEnv X T) j m.1
      ((K.code.envExt (W → Eb) e₀).gFilt
        (univ.map ((C.prog.pos j).trans Function.Embedding.inl)) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt
        (univ.map ((C.prog.pos j).trans Function.Embedding.inl)) fun _ =>
          ∑ b ∈ univ.map ((C.prog.pos j).trans Function.Embedding.inl), ρ b + nFaults F' l)
      (fun p => dconj K.code ((K.level C).envEb X) e₀ (r.toViewRealization.pOp l m p))
      (fun p => r.toViewRealization.pOut l m p)
      (fun o => K.dlab C j ((K.compile C).cm.opathCast hl ((K.compile C).cm.opathOfEnv l o))) := by
  subst hl
  obtain ⟨S, hS⟩ : ∃ S : Finset (X × W), S = if j ∈ T then univ else ∅ := ⟨_, rfl⟩
  have hblk : ∀ x ∈ gadList (K.ce C) j, envBlk (X × W) (K.compile C).blk (gadT (K.ce C) T) x ⊆
      ((K.compile C).blk x).map Function.Embedding.inl ∪ S.map Function.Embedding.inr := by
    intro x hx
    obtain ⟨a, ha⟩ : IsGad (K.ce C) x j := by simpa [gadList] using hx
    unfold envBlk
    split_ifs with hg
    · obtain ⟨j', hj', a', ha'⟩ := (mem_filter.mp hg).2
      have hjj : j = j' := (Sigma.mk.inj (Sum.inr_injective (ha.symm.trans ha'))).1
      rw [hS, ite_eq_left (hjj ▸ hj')]
    · exact union_subset_union subset_rfl (empty_subset _)
  have hS' : S.map Function.Embedding.inr ⊆ En := (map_subset_map.2 (subset_univ S)).trans hEn
  obtain ⟨F, rs, f, ψ, hF, hloc, hop, hout, hfin⟩ := K.exists_alone_gad_env C r j S hblk hS' m
  set ι₀ : Fin (A'.ar (C.prog.sh j)) ↪ B ⊕ X := (C.prog.pos j).trans Function.Embedding.inl
    with hι₀
  set eb := (K.level C).envEb X with heb
  set ι := gadEmb (W := W) (Y := X × W) C j with hιdef
  set κ := idleEmb (B := B) (W := W) S with hκdef
  have hd : ∀ a z, ι a ≠ κ z := fun _ _ h => Sum.inl_ne_inr h
  have hι : ∀ a, eb (ι a) = (ι₀ a.1, a.2) := fun _ => rfl
  have h₀ : univ.map ι₀ ⊆ (C.layout.addEnv X T).blk j := by
    rw [hι₀, ← Finset.map_map]
    exact subset_union_left
  have hκ : ∀ z, (eb (κ z)).1 ∈ (C.layout.addEnv X T).blk j := by
    rintro ⟨y, hy⟩
    have hj : j ∈ T := by
      by_contra hj
      simp [hS, hj] at hy
    exact inr_mem_envBlk.2 hj
  have hsum : ∑ b ∈ univ.map ι₀, ρ b = ∑ c, ρ (ι₀ c) := Finset.sum_map _ _ _
  have hρ' : ∑ c, ρ (ι₀ c) + #F ≤ t := by
    rw [hF, ← hsum]
    exact hρ
  obtain ⟨hfilt, Ik, hIk, hIk', Kk, outc, kbr, ⟨Ak, hAk, hAs⟩, hKf, hKnone, hKvis, hKsum⟩ :=
    K.gadIdeal_of_or hK rs hF.symm hloc (fun c => m.2 (C.prog.pos j c)) (fun c => ρ (ι₀ c)) hρ'
  have hG : ∀ q, dconj K.code eb e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m q) =
      dliftE eb ι₀ ι κ hd
        (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
          (fun c => m.2 (C.prog.pos j c)) (f q))) := fun q => by
    rw [show r.toViewRealization.pOp (gadList (K.ce C) j) m q = _ from hop q,
      dconj_placeEnv eb ι₀ ι κ hd K.code e₀ hι, Kit.gdec, dliftE]
  have hFi : (1 : Matrix (B ⊕ X → Lb') (B ⊕ X → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (univ.map ι₀) ρ =
      dliftE eb ι₀ ι κ hd ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => ρ (ι₀ c)) ⊗ₖ
          (1 : Matrix ((Fin (A'.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) _ ℂ))) :=
    one_kronecker_envExt_gFilt_map eb ι₀ ι κ hd K.code e₀ ρ
  have hFo : (1 : Matrix (B ⊕ X → Lb') (B ⊕ X → Lb') ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (univ.map ι₀)
        (fun _ => ∑ b ∈ univ.map ι₀, ρ b + nFaults F' (gadList (K.ce C) j)) =
      dliftE eb ι₀ ι κ hd ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun _ => ∑ c, ρ (ι₀ c) + #F) ⊗ₖ
          (1 : Matrix ((Fin (A'.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) _ ℂ))) := by
    rw [one_kronecker_envExt_gFilt_map eb ι₀ ι κ hd, hF, hsum]
  have hP : ((1 : Matrix (Fin (A'.ar (C.prog.sh j)) → Lb') _ ℂ) ⊗ₖ
      (K.code.gFilt univ (fun c => ρ (ι₀ c)) ⊗ₖ
        (1 : Matrix ((Fin (A'.ar (C.prog.sh j)) × W → Eb) × ({y // y ∈ S} → Eb)) _
          ℂ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, (K.code.gFilt_isHermitian _ _).eq]
  refine ⟨fun q => ?_, Ik, hIk, hIk', fun k => dliftE eb ι₀ ι κ hd (Kk k), outc,
    fun k => (kbr k).map ψ.symm, ⟨fun k => sliftE eb ι₀ ι κ hd (Ak k), fun k => ?_,
      fun o => sum_sliftE_conjTranspose_mul eb ι₀ ι κ hd _ Ak (hAs o)⟩, fun k => ?_,
    fun k => ?_, fun k hk => ?_, fun k x' hk d₂ _ => ?_, fun x' σ' h1 h2 => ?_⟩
  · dsimp only
    rw [hG, hFi, hFo, ← dliftE_mul, ← dliftE_mul, hfilt]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dliftE_kronecker, hι₀, lift_trans]
    rfl
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dliftE_kronecker]
    exact isBlockLocal_kronecker ((isSupportedOn_lift ι₀ _).mono h₀)
      (isSupportedOn_klift_synCut eb ι₀ ι κ hd hι h₀ hκ _)
  · rw [hFi, hFo, ← dliftE_mul, ← dliftE_mul, hKf k]
  · rw [hFi, ← dliftE_mul, hKnone k (Option.map_eq_none_iff.1 hk), dliftE_zero]
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hv : A'.vis (C.prog.sh j) (outc k) = A'.vis (C.prog.sh j)
        (K.dlab C j ((K.compile C).cm.opathOfEnv (gadList (K.ce C) j) (ψ.symm a))) := by
      rw [hKvis k a ha, ← hfin, Equiv.apply_symm_apply]
    change C.prog.upd j d₂ (A'.vis _ (outc k)) = C.prog.upd j d₂ (A'.vis _ _)
    rw [hv]
    rfl
  · classical
    have hL : (univ.filter fun k => (kbr k).map ψ.symm = some x') =
        univ.filter fun k => kbr k = some (ψ x') := by
      refine Finset.filter_congr fun k _ => ?_
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [ha, Equiv.apply_symm_apply]
      · exact fun h => ⟨ψ x', h, ψ.symm_apply_apply x'⟩
    have hR : ∑ i ∈ univ.filter fun i => r.toViewRealization.pOut (gadList (K.ce C) j) m i = x',
        dconj K.code eb e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m i) * σ' *
          (dconj K.code eb e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m i))ᴴ =
        ∑ i ∈ univ.filter fun i =>
            rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) i =
              ψ x',
          dliftE eb ι₀ ι κ hd (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)) * σ' *
          (dliftE eb ι₀ ι κ hd (K.gdec (rs.pOp
            (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) i)))ᴴ := by
      refine Finset.sum_equiv f (fun i => ?_) fun i _ => by rw [hG]
      simp only [mem_filter, mem_univ, true_and, hout, ψ.apply_eq_iff_eq]
    rw [hFi] at h1
    simp only [hL]
    rw [hR]
    exact sum_dliftE_conj_eq eb ι₀ ι κ hd hP _ _ (hKsum (ψ x')) h1 h2

/-- **A kit fault tolerant with fragile shapes compiles every circuit into a level that is fault
tolerant with environment blocks and fragile locations** (Gottesman, Definitions 10.5, 10.6,
Section 13.5, with the environment of Definition 14.1 shared by the gadgets): the gadget
properties of Definitions 10.10–10.18 for the gadgets alone, in every realization with a
persistent environment, give them inside every realization of the compiled circuit that reaches
the physical systems of the environment blocks through their environments only; all the
locations of the gadget of a location of fragile shape are fragile. -/
theorem isFTEF_level_addEnv {t : ℕ} {fr : A'.Sh → Bool} (hK : K.IsFTF t fr) :
    ((K.level C).addEnv X φ hφ T).IsFTEF t (fun j => if fr (C.prog.sh j) = true then univ else ∅)
      (univ.map Function.Embedding.inr) where
  ec := by
    intro Eb _ _ F' r e₀ k hk m
    rcases k with k | p
    swap
    · exact absurd (mem_map_of_mem _ (mem_univ p.val.2)) hk
    rw [show ecList ((K.level C).addEnv X φ hφ T).e (Sum.inl k) = ecList (K.ce C) k from
      (K.level C).ecList_envE k]
    intro p
    have hblk : ∀ x ∈ ecList (K.ce C) k, envBlk (X × W) (K.compile C).blk (gadT (K.ce C) T) x ⊆
        ((K.compile C).blk x).map Function.Embedding.inl := by
      intro x hx
      have hx' : IsEC (K.ce C) x k := by
        simpa [ecList] using hx
      have hg : x ∉ gadT (K.ce C) T := fun hg => by
        obtain ⟨j, -, a, ha⟩ := (mem_filter.mp hg).2
        obtain ⟨b, hb⟩ := hx'
        exact DagExRec.Site.ec_ne_gad _ _ _ _ (hb.symm.trans ha)
      unfold envBlk
      simp only [hg, ↓reduceIte, union_empty, subset_refl]
    obtain ⟨F, rs, f, hF, hloc, hop⟩ := K.exists_alone_ec_env C r.toViewLocalRealization k hblk m
    have hec := hK.ec rs hloc e₀ (m.2 k.val.2) (f p)
    rw [hF] at hec
    have hd : dconj K.code ((K.level C).envEb X) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
        (BlockCode.place1 (Sum.inl k.val.2 : B ⊕ X) ((K.code.envExt (W → Eb) e₀).D *
          rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (f p) *
          (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
          (BlockCode.pairEquiv (B ⊕ X) Lb' (Rb × (W → Eb))).symm
          (BlockCode.pairEquiv (B ⊕ X) Lb' (Rb × (W → Eb))).symm := by
      rw [show r.toViewRealization.pOp (ecList (K.ce C) k) m p = _ from hop p,
        dconj_place_single K.code ((K.level C).envEb X) e₀ (ecEmb (Y := X × W) C k)
          (Sum.inl k.val.2) fun _ => rfl]
    erw [hd, show (C.layout.addEnv X T).lblk (Sum.inl k) = Sum.inl k.val.2 from rfl]
    refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
    · erw [one_kronecker_place1, place1_submatrix_mul, hec.ecrp hs]
    · obtain ⟨A, hA⟩ := hec.eccp r₀ hr₀
      refine ⟨BlockCode.place1 (Sum.inl k.val.2) A, ?_⟩
      erw [one_kronecker_place1, place1_submatrix_mul, hA, one_kronecker_place1]
  gad := by
    intro Eb _ _ F' r e₀ j m ρ hfrag hρ
    have hsd : (C.layout.addEnv X T).blk j \ univ.map Function.Embedding.inr =
        univ.map ((C.prog.pos j).trans Function.Embedding.inl) := by
      rw [← Finset.map_map]
      exact envBlk_sdiff
    have hsub : (C.layout.addEnv X T).outBlk j \ univ.map Function.Embedding.inr ⊆
        univ.map ((C.prog.pos j).trans Function.Embedding.inl) :=
      hsd ▸ sdiff_subset_sdiff ((C.layout.addEnv X T).outBlk_subset j) subset_rfl
    rw [hsd] at hρ ⊢
    classical
    have hl := (K.level C).gadList_envE (X := X) (T := T) j
    refine (K.gad_env C X φ hφ T r ((K.level C).envSys_addEnv X φ hφ T).ge e₀ j m ρ hl ?_
      hρ).mono_out
      (BlockCode.gFilt_mul_gFilt_of_subset _ hsub fun _ _ => le_rfl)
    by_cases hj : fr (C.prog.sh j) = true
    · refine Or.inr ⟨card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hxl => ?_), hK.gad0 _ hj _⟩
      obtain ⟨a, ha⟩ := of_decide_eq_true (List.mem_filter.1 hxl).2
      refine hfrag a ?_ x hx ha
      rw [ite_eq_left hj]
      exact mem_univ a
    · exact Or.inl (hK.gad _ (by simpa using hj) _)

/-- **A fault-tolerant kit compiles every circuit into a level that is fault tolerant with
environment blocks** (Gottesman, Definitions 10.5, 10.6, with the environment of
Definition 14.1 shared by the gadgets): `Kit.isFTEF_level_addEnv` without fragile shapes. -/
theorem isFTE_level_addEnv {t : ℕ} (hK : K.IsFT t) :
    ((K.level C).addEnv X φ hφ T).IsFTE t (univ.map Function.Embedding.inr) :=
  K.isFTEF_level_addEnv C X φ hφ T (hK.isFTF K fun _ => false)

end Kit

end HilbertMB
