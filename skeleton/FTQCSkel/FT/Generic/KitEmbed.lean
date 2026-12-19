/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitCut

/-!
# A fault-tolerant kit compiles circuits into levels with fault-tolerant gadgets

The fault-tolerance properties of the gadgets of a kit alone give the properties of the gadgets
inside every realization of the compiled circuit, in the form `HilbertMB.SegLevel.IsFTF` asks.

## Main statements

* `Kit.level_ec`, `Kit.level_gad`: the EC gadgets and the gadgets of the compiled circuit.
* `Kit.level_isFT`: **a fault-tolerant kit compiles every circuit into a level with
  fault-tolerant gadgets**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-! ### Placement along an embedding as a Kronecker product -/

section CutLift

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- The systems `α` as the systems of the image of an embedding. -/
private noncomputable def imEquiv (ι : α ↪ β) : α ≃ {b // b ∈ univ.map ι} :=
  Equiv.ofBijective (fun a => ⟨ι a, mem_map_of_mem ι (mem_univ a)⟩)
    ⟨fun a a' h => ι.injective (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      exact ⟨a, rfl⟩⟩

/-- A configuration of the systems `β` cut into its part on the image of an embedding, read
along the embedding, and its part off the image. -/
private noncomputable def cutE (ι : α ↪ β) (X : Type) :
    (β → X) ≃ (α → X) × ({b // b ∉ univ.map ι} → X) :=
  (Register.cut (fun _ => X) (univ.map ι)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (imEquiv ι).symm (Equiv.refl X)) (Equiv.refl _))

omit [Fintype β] in
/-- The part of a cut configuration on the image of the embedding. -/
private theorem cutE_fst (ι : α ↪ β) (X : Type) (σ : β → X) : (cutE ι X σ).1 = σ ∘ ι :=
  rfl

omit [Fintype β] in
/-- The part of a cut configuration off the image of the embedding. -/
private theorem cutE_snd (ι : α ↪ β) (X : Type) (σ : β → X) :
    (cutE ι X σ).2 = fun b => σ b.val :=
  rfl

/-- **An operator placed along an embedding is the operator tensor the identity** on the
systems off the image, after cutting the configurations. -/
private theorem lift_eq_kron {X : Type} [DecidableEq X] (ι : α ↪ β)
    (N : Matrix (α → X) (α → X) ℂ) :
    lift ι N = (N ⊗ₖ (1 : Matrix ({b // b ∉ univ.map ι} → X) _ ℂ)).submatrix (cutE ι X)
      (cutE ι X) := by
  ext σ τ
  have h : (∀ b, (∀ a, ι a ≠ b) → σ b = τ b) ↔
      (fun b : {b // b ∉ univ.map ι} => σ b.val) = fun b => τ b.val := by
    simp [funext_iff, mem_map]
  rw [lift_apply, submatrix_apply, kroneckerMap_apply, cutE_fst, cutE_snd, cutE_fst, cutE_snd,
    Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rw [mul_zero]

/-- A product operator cut along the image of an embedding. -/
private theorem piKron_eq_cutE {Y Z : Type} (ι : α ↪ β) (f : β → Matrix Y Z ℂ) :
    piKron f = (piKron (fun a => f (ι a)) ⊗ₖ
      piKron (fun b : {b // b ∉ univ.map ι} => f b)).submatrix (cutE ι Y) (cutE ι Z) := by
  ext x y
  change ∏ b, f b (x b) (y b) = (∏ a, f (ι a) (x (ι a)) (y (ι a))) *
    ∏ b : {b // b ∉ univ.map ι}, f b (x b) (y b)
  rw [← Finset.prod_mul_prod_compl (univ.map ι), Finset.prod_map,
    Finset.prod_subtype ((univ.map ι)ᶜ) (fun _ => mem_compl)]

variable {X : Type} [DecidableEq X]

/-- Placement along an embedding is multiplicative. -/
private theorem lift_mul [DecidableEq α] [Fintype X] (ι : α ↪ β)
    (N N' : Matrix (α → X) (α → X) ℂ) : lift ι (N * N') = lift ι N * lift ι N' := by
  simp only [lift_eq_kron, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

/-- The identity placed along an embedding is the identity. -/
private theorem lift_one (ι : α ↪ β) : lift ι (1 : Matrix (α → X) (α → X) ℂ) = 1 := by
  rw [lift_eq_kron, one_kronecker_one, submatrix_one_equiv]

/-- Placement along an embedding commutes with the adjoint. -/
private theorem lift_conjTranspose (ι : α ↪ β) (N : Matrix (α → X) (α → X) ℂ) :
    (lift ι N)ᴴ = lift ι Nᴴ := by
  rw [lift_eq_kron, lift_eq_kron, conjTranspose_submatrix, conjTranspose_kronecker,
    conjTranspose_one]

/-- **Conjugation by a product decoder commutes with placement**: for `D D† = 1`,
`(⨂_β D) (N placed) (⨂_β D)† = ((⨂_α D) N (⨂_α D)†) placed`. -/
private theorem piKron_lift_conj [DecidableEq α] {Y : Type} [Fintype X] [DecidableEq Y]
    {D : Matrix Y X ℂ} (hD : D * Dᴴ = 1) (ι : α ↪ β)
    (M : Matrix (α → X) (α → X) ℂ) :
    piKron (fun _ : β => D) * lift ι M * (piKron fun _ : β => D)ᴴ =
      lift ι (piKron (fun _ : α => D) * M * (piKron fun _ : α => D)ᴴ) := by
  have hc : (piKron fun _ : {b // b ∉ univ.map ι} => D) *
      (piKron fun _ : {b // b ∉ univ.map ι} => D)ᴴ = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [hD, piKron_one]
  rw [piKron_eq_cutE ι (fun _ => D), lift_eq_kron, lift_eq_kron, conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, hc]

end CutLift

/-! ### Placed operators in the decoded coordinates of all the blocks -/

section PlaceRegroup

variable {α B W E : Type} [Fintype α] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
  [DecidableEq E]

omit [Fintype Lb] in
/-- **An operator on the blocks `α` placed on the blocks `pos α`**, regrouped block by block, is
the regrouped operator placed along `pos`. -/
private theorem place_prodMap_regE (pos : α ↪ B)
    (N : Matrix ((α × W → Lb) × (α × W → E)) ((α × W → Lb) × (α × W → E)) ℂ) :
    (place (pos.prodMap (Function.Embedding.refl W)) N).submatrix
        (regE (Equiv.refl (B × W)) Lb E) (regE (Equiv.refl (B × W)) Lb E) =
      lift pos (N.submatrix (regE (Equiv.refl (α × W)) Lb E)
        (regE (Equiv.refl (α × W)) Lb E)) := by
  ext f g
  simp only [submatrix_apply, place, lift_apply]
  have hc : ∀ f g : B → (W → Lb) × (W → E),
      (∀ b : B × W, (∀ a : α × W, pos.prodMap (Function.Embedding.refl W) a ≠ b) →
        (BlockCode.pairEquiv (B × W) Lb E).symm (regE (Equiv.refl (B × W)) Lb E f) b =
          (BlockCode.pairEquiv (B × W) Lb E).symm (regE (Equiv.refl (B × W)) Lb E g) b) ↔
      ∀ b, (∀ a, pos a ≠ b) → f b = g b := by
    intro f g
    constructor
    · intro h b hb
      have hw : ∀ w, ((f b).1 w, (f b).2 w) = ((g b).1 w, (g b).2 w) := fun w =>
        h (b, w) fun a he => hb a.1 (congrArg Prod.fst he)
      exact Prod.ext (funext fun w => congrArg Prod.fst (hw w))
        (funext fun w => congrArg Prod.snd (hw w))
    · rintro h ⟨b, w⟩ hb
      have hfg := h b fun a he => hb (a, w) (by simp [he])
      change ((f b).1 w, (f b).2 w) = ((g b).1 w, (g b).2 w)
      rw [hfg]
  by_cases h : ∀ b, (∀ a, pos a ≠ b) → f b = g b
  · rw [ite_eq_left ((hc f g).2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (mt (hc f g).1 h), ite_eq_right h]

omit [Fintype Lb] in
/-- **An operator on one block placed on the block `b`**, regrouped block by block, is the
operator on the block `b`. -/
private theorem place_single_regE (b : B)
    (N : Matrix ((W → Lb) × (W → E)) ((W → Lb) × (W → E)) ℂ) :
    (place (⟨fun w => (b, w), Prod.mk_right_injective _⟩ : W ↪ B × W) N).submatrix
        (regE (Equiv.refl (B × W)) Lb E) (regE (Equiv.refl (B × W)) Lb E) =
      BlockCode.place1 b N := by
  ext f g
  simp only [submatrix_apply, place, lift_apply, BlockCode.place1, piKron_update_apply,
    Matrix.one_apply, Finset.prod_boole]
  have hc : (∀ q : B × W,
      (∀ w, ((⟨fun w => (b, w), Prod.mk_right_injective _⟩ : W ↪ B × W) w) ≠ q) →
        (BlockCode.pairEquiv (B × W) Lb E).symm (regE (Equiv.refl (B × W)) Lb E f) q =
          (BlockCode.pairEquiv (B × W) Lb E).symm (regE (Equiv.refl (B × W)) Lb E g) q) ↔
      ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c := by
    constructor
    · intro h c hc
      have hw : ∀ w, ((f c).1 w, (f c).2 w) = ((g c).1 w, (g c).2 w) := fun w =>
        h (c, w) fun w' he => by simp_all
      exact Prod.ext (funext fun w => congrArg Prod.fst (hw w))
        (funext fun w => congrArg Prod.snd (hw w))
    · rintro h ⟨c, w⟩ hb
      have hfg := h c (by simpa using fun he : c = b => hb w (by simp [he]))
      change ((f c).1 w, (f c).2 w) = ((g c).1 w, (g c).2 w)
      rw [hfg]
  by_cases h : ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, mul_one]
    rfl
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h, mul_zero]

end PlaceRegroup

section Decoded

variable {Lb' Rb W Eb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb]

/-- The syndromes of the blocks `α` with the environments of their systems, regrouped as the
syndromes and the environments of the systems `α × W`. -/
private def regS (α W Rb Eb : Type) : (α → Rb × (W → Eb)) ≃ (α → Rb) × (α × W → Eb) :=
  (BlockCode.pairEquiv α Rb (W → Eb)).trans
    (Equiv.prodCongr (Equiv.refl _) (cur (Equiv.refl (α × W)) Eb))

/-- The decoded register of the blocks `α` with environments, regrouped as the logical
register, the syndromes and the environments of the systems `α × W`. -/
private def regL (α W Lb Rb Eb : Type) :
    (α → Lb × (Rb × (W → Eb))) ≃ (α → Lb) × ((α → Rb) × (α × W → Eb)) :=
  (BlockCode.pairEquiv α Lb (Rb × (W → Eb))).trans
    (Equiv.prodCongr (Equiv.refl _) (regS α W Rb Eb))

/-- The product over blocks of the \*-decoder with environments is the \*-decoder of the blocks
times the identity on the environments, regrouped. -/
private theorem piKron_envExt_D {α : Type} [Fintype α] (Q : BlockCode (W → Lb') Lb Rb)
    (e₀ : W → Eb) :
    piKron (fun _ : α => (Q.envExt (W → Eb) e₀).D) =
      (gd Q (Equiv.refl (α × W)) ⊗ₖ (1 : Matrix (α × W → Eb) (α × W → Eb) ℂ)).submatrix
        ((regL α W Lb Rb Eb).trans (Equiv.prodAssoc _ _ _).symm)
        (regE (Equiv.refl (α × W)) Lb' Eb) := by
  ext x f
  simp only [piKron_apply, submatrix_apply, kroneckerMap_apply, gd, BlockCode.gDec,
    BlockCode.envExt]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← EnvCode.one_apply_pi]
  change (1 : Matrix (α → W → Eb) _ ℂ) _ _ = (1 : Matrix (α × W → Eb) _ ℂ)
    (cur (Equiv.refl (α × W)) Eb fun c => (x c).2.2) (cur (Equiv.refl (α × W)) Eb fun c => (f c).2)
  simp only [Matrix.one_apply, EquivLike.apply_eq_iff_eq]
  rfl

/-- **The decoded operator of the compiled circuit** is the product decoder of the blocks
conjugating the operator regrouped block by block. -/
private theorem dconj_eq {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
    (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconj Q eb e₀ X = ((piKron fun _ : B => (Q.envExt (W → Eb) e₀).D) *
        X.submatrix (regE eb Lb' Eb) (regE eb Lb' Eb) *
        (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D)ᴴ).submatrix
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm := by
  have hw : wd Q eb e₀ = (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D).submatrix
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm (regE eb Lb' Eb).symm := rfl
  rw [dconj, hw, conjTranspose_submatrix]
  conv_lhs => rw [show X = (X.submatrix (regE eb Lb' Eb) (regE eb Lb' Eb)).submatrix
    (regE eb Lb' Eb).symm (regE eb Lb' Eb).symm by simp]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

end Decoded

section OneBlock

variable {B R : Type} [Fintype B] [DecidableEq B]

omit [Fintype Lb] in
/-- The identity on the logical register times an operator on the syndromes of one block, as
the operator `1 ⊗ A` on the block, regrouped. -/
private theorem one_kronecker_place1 [DecidableEq R] (b : B) (A : Matrix R R ℂ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b A =
      (BlockCode.place1 b ((1 : Matrix Lb Lb ℂ) ⊗ₖ A)).submatrix
        (BlockCode.pairEquiv B Lb R).symm (BlockCode.pairEquiv B Lb R).symm := by
  rw [BlockCode.place1, BlockCode.place1, BlockCode.one_kronecker_piKron]
  congr 2
  funext c
  by_cases hc : c = b
  · subst hc
    simp
  · simp [hc]

/-- Operators on one block multiply, regrouped. -/
private theorem place1_submatrix_mul [Fintype R] {Y : Type} [Fintype Y] [DecidableEq Y]
    (e : (B → Y) ≃ R) (b : B) (N N' : Matrix Y Y ℂ) :
    (BlockCode.place1 b N).submatrix e.symm e.symm * (BlockCode.place1 b N').submatrix e.symm
      e.symm = (BlockCode.place1 b (N * N')).submatrix e.symm e.symm := by
  rw [submatrix_mul_equiv, BlockCode.place1_mul]

end OneBlock

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb)

section KitDecoded

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] {B : Type} [Fintype B] [DecidableEq B]

/-- **An operator of the EC gadget placed on the block `b`, in decoded coordinates**, is its
decoded operator on the block `b`. -/
private theorem dconj_place_single (e₀ : W → Eb) (b : B)
    (N : Matrix ((W → Lb) × (W → Eb)) ((W → Lb) × (W → Eb)) ℂ) :
    dconj K.code (Equiv.refl (B × W)) e₀
        (place (⟨fun w => (b, w), Prod.mk_right_injective _⟩ : W ↪ B × W) N) =
      (BlockCode.place1 b ((K.code.envExt (W → Eb) e₀).D * N *
        (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm := by
  rw [dconj_eq, place_single_regE, BlockCode.piKron_place1_conj
    (K.code.envExt (W → Eb) e₀).D_unitary]

end KitDecoded

variable [Inhabited Lb]
variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

/-- The EC gadgets of the level compiled from a fault-tolerant kit satisfy the ECRP and ECCP
inside every realization. -/
theorem level_ec {t : ℕ} (hK : K.ECFT t) (e₀ : W → Eb) (k : Layout.ULink C.blk)
    (m : M × (B → Sc)) (p : r.toViewRealization.PIdx (ecList (K.ce C) k)) :
    (nFaults F' (ecList (K.ce C) k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
          ((K.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList (K.ce C) k)))) *
        dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (ecList (K.ce C) k) m p)) ∧
    ∀ r₀, r₀ + nFaults F' (ecList (K.ce C) k) ≤ t →
      ∃ X : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ,
      dconj K.code (Equiv.refl (B × W)) e₀
          (r.toViewRealization.pOp (ecList (K.ce C) k) m p) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (C.layout.lblk k)
            ((K.code.envExt (W → Eb) e₀).filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ X := by
  obtain ⟨F, rs, φ, hF, hloc, hop⟩ := K.exists_alone_ec C r k m
  have hec := hK rs hloc e₀ (m.2 k.val.2) (φ p)
  rw [hF] at hec
  have hd : dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (ecList (K.ce C) k) m p) =
      (BlockCode.place1 k.val.2 ((K.code.envExt (W → Eb) e₀).D *
        rs.pOp (List.finRange (K.ne + 2)) (m.2 k.val.2) (φ p) *
        (K.code.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm := by
    rw [hop, dconj_place_single]
  rw [hd, show C.layout.lblk k = k.val.2 from rfl]
  refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
  · rw [one_kronecker_place1, place1_submatrix_mul, hec.ecrp hs]
  · obtain ⟨X, hX⟩ := hec.eccp r₀ hr₀
    refine ⟨BlockCode.place1 k.val.2 X, ?_⟩
    rw [one_kronecker_place1, place1_submatrix_mul, hX, one_kronecker_place1]

open scoped Classical in
-- SKEL unit=g14.tk_embed size=L route=exists_alone_gad and GadFTAt with the filters ρ ∘ pos j;
--   dconj of a placed operator is gdec of the operator placed on the blocks of j (the
--   syndromes and environments of the blocks of j regrouped); the ideal family of GadIdeal
--   placed is an ideal family of the instrument of j, block-local; the branches correspond by
--   φ and ψ; the identity on Hermitian filtered inputs extends from the blocks of j to all
--   blocks by linearity (an operator X with Fi X Fi = X is a combination of two Hermitian
--   ones); the clause on upd from the last clause of exists_alone_gad
/-- The gadgets of the level compiled from a fault-tolerant kit act as ideal locations on
filtered inputs inside every realization. -/
theorem level_gad {t : ℕ} (hK : ∀ σ p, K.GadFTAt t σ p) (e₀ : W → Eb) (j : Fin (n + 2))
    (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  sorry

variable [DecidableEq Out]

/-- **A fault-tolerant kit compiles every circuit into a level with fault-tolerant gadgets**
(Gottesman, Definitions 10.5, 10.6): the gadget properties of Definitions 10.10–10.18 for the
gadgets alone give them inside every realization of the compiled circuit. -/
theorem level_isFT {t : ℕ} (hK : K.IsFT t) : (K.level C).IsFT t where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ _ hρ := K.level_gad C r hK.gad e₀ j m ρ hρ

end Kit

end HilbertMB
