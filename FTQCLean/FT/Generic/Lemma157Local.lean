/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Gadget

/-!
# Lemma 15.7 for a general protocol: operators on some blocks in decoded coordinates

Gottesman, Section 15.8.3. The proof of Lemma 15.7 follows the state of the simulation gadget by
gadget, in decoded coordinates of all blocks. This file collects the algebra: an operator on the
systems of some blocks is, in decoded coordinates of all blocks, its decoded operator placed on
the logical systems and the syndromes of these blocks; and an operator on some systems moves past
a product operator on the others.

## Main definitions

* `Kit.dplace`: an operator on the logical systems and the syndromes of some blocks, placed.
* `Kit.tens`: the product of a vector of the logical register and a vector of the syndromes.

## Main statements

* `Kit.bdec_lift`: an operator on some blocks in decoded coordinates of all blocks.
* `Kit.dplace_kronecker`: a logical operator times an operator on the syndromes, placed.
* `Kit.lift_mul_piKron`: an operator on some systems after a product operator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7, eqs. (15.62), (15.63); Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-! ### Operators on some blocks -/

section Place

variable {Lb Rb W α B : Type} [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]

/-- The logical systems and the syndromes of the blocks `B` cut into those of the blocks `pos α`
and those of the other blocks. -/
noncomputable def cE (pos : α ↪ B) : (B → Lb) × (B → Rb) ≃ ((α → Lb) × (α → Rb)) ×
    (({b // b ∉ univ.map pos} → Lb) × ({b // b ∉ univ.map pos} → Rb)) :=
  (Equiv.prodCongr (cutE pos Lb) (cutE pos Rb)).trans (Equiv.prodProdProdComm _ _ _ _)

/-- **An operator on the logical systems and the syndromes of the blocks `α`, placed on the
blocks `pos α`.** -/
noncomputable def dplace (pos : α ↪ B)
    (M : Matrix ((α → Lb) × (α → Rb)) ((α → Lb) × (α → Rb)) ℂ) :
    Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  klift (cE pos) M

omit [Fintype Lb] [Fintype Rb] [DecidableEq α] in
/-- A logical operator times an operator on the syndromes, placed. -/
theorem dplace_kronecker (pos : α ↪ B) (U : Matrix (α → Lb) (α → Lb) ℂ)
    (X : Matrix (α → Rb) (α → Rb) ℂ) : dplace pos (U ⊗ₖ X) = lift pos U ⊗ₖ lift pos X := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  rw [lift_eq_klift, lift_eq_klift]
  simp only [dplace, klift, submatrix_apply, kroneckerMap_apply]
  rw [one_apply_prod]
  exact mul_mul_mul_comm _ _ _ _

/-- The configurations of the systems of all blocks cut into those of the blocks `pos α` and
those of the other blocks. -/
noncomputable def cutW (pos : α ↪ B) (X : Type) :
    (B × W → X) ≃ (α × W → X) × ({b // b ∉ univ.map pos} × W → X) :=
  (cur (Equiv.refl (B × W)) X).symm.trans ((cutE pos (W → X)).trans
    (Equiv.prodCongr (cur (Equiv.refl (α × W)) X)
      (cur (Equiv.refl ({b // b ∉ univ.map pos} × W)) X)))

omit [Fintype Lb] [DecidableEq α] in
theorem lift_prodMap_eq (pos : α ↪ B) (N : Matrix (α × W → Lb) (α × W → Lb) ℂ) :
    lift (pos.prodMap (Function.Embedding.refl W)) N = klift (cutW pos Lb) N := by
  ext σ τ
  have h : (∀ b : B × W, (∀ a, pos.prodMap (Function.Embedding.refl W) a ≠ b) → σ b = τ b) ↔
      (cutW pos Lb σ).2 = (cutW pos Lb τ).2 := by
    constructor
    · intro h
      funext p
      refine h (p.1.val, p.2) fun a ha => p.1.property ?_
      exact mem_map.2 ⟨a.1, mem_univ _, congrArg Prod.fst ha⟩
    · intro h b hb
      have hb' : b.1 ∉ univ.map pos := fun hm => by
        obtain ⟨a, -, ha⟩ := mem_map.1 hm
        exact hb (a, b.2) (Prod.ext ha rfl)
      exact congrFun h (⟨b.1, hb'⟩, b.2)
  rw [lift_apply, klift, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h' : (cutW pos Lb σ).2 = (cutW pos Lb τ).2
  · rw [ite_eq_left (h.2 h'), ite_eq_left h', mul_one]
    rfl
  · rw [ite_eq_right fun hh => h' (h.1 hh), ite_eq_right h', mul_zero]

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb']

theorem gd_unitary (Q : BlockCode (W → Lb) Lb' Rb) :
    gd Q (Equiv.refl (B × W)) * (gd Q (Equiv.refl (B × W)))ᴴ = 1 := by
  rw [Compile.gd, conjTranspose_submatrix, submatrix_mul_equiv, BlockCode.gDec_unitary,
    submatrix_id_id]

theorem gd_isometry (Q : BlockCode (W → Lb) Lb' Rb) :
    (gd Q (Equiv.refl (B × W)))ᴴ * gd Q (Equiv.refl (B × W)) = 1 := by
  rw [Compile.gd, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    BlockCode.gDec_isometry, submatrix_one_equiv]

omit [DecidableEq α] in
/-- The \*-decoder of all blocks is the product of that of the blocks `pos α` and that of the
others. -/
theorem gd_eq_cut (Q : BlockCode (W → Lb) Lb' Rb) (pos : α ↪ B) :
    gd Q (Equiv.refl (B × W)) = (gd Q (Equiv.refl (α × W)) ⊗ₖ
      gd Q (Equiv.refl ({b // b ∉ univ.map pos} × W))).submatrix (cE pos) (cutW pos Lb) := by
  ext y x
  exact congrFun (congrFun (piKron_eq_cutE pos fun _ : B => Q.D)
    ((BlockCode.pairEquiv B Lb' Rb).symm y)) ((cur (Equiv.refl (B × W)) Lb).symm x)

/-- **An operator on the systems of the blocks `pos α`, in decoded coordinates of all blocks**,
is its decoded operator placed on these blocks. -/
theorem bdec_lift (Q : BlockCode (W → Lb) Lb' Rb) (pos : α ↪ B)
    (N : Matrix (α × W → Lb) (α × W → Lb) ℂ) :
    bdec Q (lift (pos.prodMap (Function.Embedding.refl W)) N) = dplace pos (bdec Q N) := by
  rw [bdec, lift_prodMap_eq, gd_eq_cut Q pos, klift, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one]
  exact congrArg (fun X => (bdec Q N ⊗ₖ X).submatrix (cE pos) (cE pos)) (gd_unitary Q)

theorem bdec_mul (Q : BlockCode (W → Lb) Lb' Rb) (N N' : Matrix (B × W → Lb) (B × W → Lb) ℂ) :
    bdec Q (N * N') = bdec Q N * bdec Q N' := by
  have h := gd_isometry (B := B) Q
  simp only [bdec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ (gd Q (Equiv.refl (B × W))) _, h, Matrix.one_mul]

end Place

/-! ### Products of vectors -/

section Tens

variable {L S : Type}

/-- **The product of a vector of the logical register and a vector of the syndromes.** -/
def tens (v : L → ℂ) (u : S → ℂ) : L × S → ℂ := fun x => v x.1 * u x.2

theorem kronecker_mulVec_tens [Fintype L] [Fintype S] (X : Matrix L L ℂ) (Y : Matrix S S ℂ)
    (v : L → ℂ) (u : S → ℂ) : (X ⊗ₖ Y) *ᵥ tens v u = tens (X *ᵥ v) (Y *ᵥ u) := by
  funext x
  simp only [mulVec, dotProduct, tens, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _

theorem tens_zero (v : L → ℂ) : tens v (0 : S → ℂ) = 0 := by
  funext x
  exact mul_zero _

/-- **Every operator with outputs passing a filter of the syndromes** is a combination of logical
operators times operators on the syndromes with outputs passing the filter. -/
theorem mem_prodSub_single [Fintype L] [DecidableEq L] [Fintype S] {Fo : Matrix S S ℂ}
    {M : Matrix (L × S) (L × S) ℂ} (h : ((1 : Matrix L L ℂ) ⊗ₖ Fo) * M = M) :
    M ∈ prodSub (fun p : L × L => single p.1 p.2 (1 : ℂ)) Set.univ Fo := by
  refine ⟨fun p => M.submatrix (fun s => (p.1, s)) fun s => (p.2, s),
    fun p hp => (hp (Set.mem_univ p)).elim, fun p => ?_, ?_⟩
  · ext s s'
    have h1 := congrFun (congrFun h (p.1, s)) (p.2, s')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single p.1] at h1
    · simpa [Matrix.mul_apply] using h1
    · intro l _ hl
      exact sum_eq_zero fun s'' _ => by
        rw [kroneckerMap_apply, Matrix.one_apply_ne (Ne.symm hl), zero_mul, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  · ext ⟨l, s⟩ ⟨l', s'⟩
    rw [Matrix.sum_apply, sum_eq_single (l, l')]
    · simp
    · rintro ⟨a, b⟩ _ hab
      change single a b (1 : ℂ) l l' * M (a, s) (b, s') = 0
      rw [single_apply, ite_eq_right, zero_mul]
      rintro ⟨rfl, rfl⟩
      exact hab rfl
    · exact fun h => absurd (mem_univ _) h

end Tens

/-! ### Operators on the logical systems of some blocks -/

section LiftKron

variable {X α B : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α] [Fintype B]
  [DecidableEq B]

/-- **An operator on some systems after a product operator** is a product operator on the other
systems after an operator on these systems. -/
theorem lift_mul_piKron (pos : α ↪ B) (N : Matrix (α → X) (α → X) ℂ) (f : B → Matrix X X ℂ) :
    lift pos N * piKron f = piKron (fun b => if b ∈ univ.map pos then 1 else f b) *
      lift pos (N * piKron fun a => f (pos a)) := by
  have h1 : (fun a => if pos a ∈ univ.map pos then (1 : Matrix X X ℂ) else f (pos a)) =
      fun _ => 1 := funext fun a => ite_eq_left (mem_map_of_mem pos (mem_univ a))
  have h2 : (fun b : {b // b ∉ univ.map pos} => if b.val ∈ univ.map pos then
      (1 : Matrix X X ℂ) else f b.val) = fun b => f b.val :=
    funext fun b => ite_eq_right b.property
  rw [lift_eq_klift, lift_eq_klift, piKron_eq_cutE pos f, piKron_eq_cutE pos, h1, h2, piKron_one,
    klift, klift, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq α] in
/-- An operator on some systems commutes with a product operator on the others. -/
theorem lift_mul_piKron_comm (pos : α ↪ B) (N : Matrix (α → X) (α → X) ℂ)
    {f : B → Matrix X X ℂ} (hf : ∀ a, f (pos a) = 1) :
    lift pos N * piKron f = piKron f * lift pos N := by
  classical
  have h : (fun b => if b ∈ univ.map pos then 1 else f b) = f := funext fun b => by
    by_cases hb : b ∈ univ.map pos
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      rw [ite_eq_left hb, hf]
    · rw [ite_eq_right hb]
  rw [lift_mul_piKron, h, show (fun a => f (pos a)) = fun _ => 1 from funext hf, piKron_one,
    Matrix.mul_one]

omit [Fintype X] in
/-- An operator on one system as an operator on a block. -/
theorem lift_unit_eq_place1 (pos : Unit ↪ B) (N : Matrix (Unit → X) (Unit → X) ℂ) :
    lift pos N = BlockCode.place1 (pos ()) (N.submatrix (fun x _ => x) fun x _ => x) := by
  ext σ τ
  rw [lift_apply, BlockCode.place1, piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_boole]
  have h : (∀ b, (∀ a, pos a ≠ b) → σ b = τ b) ↔ ∀ c ∈ ({pos ()} : Finset B)ᶜ, σ c = τ c := by
    simp only [mem_compl, mem_singleton]
    exact ⟨fun h c hc => h c fun _ hh => hc hh.symm, fun h b hb => h b fun hh => hb () hh.symm⟩
  by_cases h' : ∀ c ∈ ({pos ()} : Finset B)ᶜ, σ c = τ c
  · rw [ite_eq_left (h.2 h'), ite_eq_left h', mul_one]
    rfl
  · rw [ite_eq_right fun hh => h' (h.1 hh), ite_eq_right h', mul_zero]

end LiftKron

end Kit

end HilbertMB
