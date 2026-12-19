/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitEmbed
import FTQCLean.FT.ExRec.HilbertMemoryFragileLevel
import FTQCLean.FT.Generic.CompileProtocol

/-!
# Kits with fragile shapes: the level of a universal gate set by injection

A kit whose alphabet has a shape that cannot be made fault tolerant (the injection of a magic
state) is fault tolerant *with fragile shapes*: the gadgets of the fragile shapes are only
required to be correct without faults. The circuit compiled from such a kit is a level with
fragile gadget locations (`SegLevel.IsFTF`), and one level maps the rates of the ordinary and
of the fragile locations by `fragStep` (Gottesman, Section 13.5, Theorem 14.6 with two kinds of
locations).

## Main definitions

* `Kit.GadFT0`: the gadget of a shape is correct without faults.
* `Kit.IsFTF`: the kit is fault tolerant with fragile shapes.

## Main statements

* `Kit.level_isFTF`: the circuit compiled from such a kit is a level with fragile locations.
* `Kit.profileReducesF`: one level maps the two rates by `fragStep`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 13.3, 13.5, Theorem 14.6, Section 14.7.6.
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

/-- Placement along an embedding is additive. -/
private theorem lift_add (ι : α ↪ β) (N N' : Matrix (α → X) (α → X) ℂ) :
    lift ι (N + N') = lift ι N + lift ι N' := by
  ext σ τ
  simp only [lift_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- **The sum of the products `N_kᴴ N_k` of placed operators** is the sum placed. -/
private theorem sum_lift_conjTranspose_mul [Fintype X] {I T : Type} [Fintype T]
    (ι : α ↪ β) (e : (α → X) ≃ T) (s : Finset I) (f : I → Matrix T T ℂ) :
    ∑ k ∈ s, (lift ι ((f k).submatrix e e))ᴴ * lift ι ((f k).submatrix e e) =
      lift ι ((∑ k ∈ s, (f k)ᴴ * f k).submatrix e e) := by
  classical
  have hs : (∑ k ∈ s, (f k)ᴴ * f k).submatrix e e =
      ∑ k ∈ s, ((f k)ᴴ * f k).submatrix e e := by
    ext x y
    simp [Matrix.sum_apply]
  have h := map_sum (AddMonoidHom.mk' (lift ι) (lift_add ι))
    (fun k => ((f k)ᴴ * f k).submatrix e e) s
  simp only [AddMonoidHom.mk'_apply] at h
  rw [hs, h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lift_conjTranspose, ← lift_mul, conjTranspose_submatrix, submatrix_mul_equiv]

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

/-! ### Identities of Kraus sums on filtered inputs -/

section KrausSum

variable {S T I J : Type} [Fintype S]

/-- A Kraus sum is additive and homogeneous in its input. -/
private theorem sum_conj_add_smul (s : Finset I) (G : I → Matrix S S ℂ) (X Y : Matrix S S ℂ)
    (c : ℂ) :
    ∑ k ∈ s, G k * (X + c • Y) * (G k)ᴴ =
      ∑ k ∈ s, G k * X * (G k)ᴴ + c • ∑ k ∈ s, G k * Y * (G k)ᴴ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- **Two Kraus sums agreeing on the Hermitian inputs passing a filter agree on every input
passing it on both sides**: such an input is `H₁ + i H₂` with `H₁`, `H₂` Hermitian and passing
the filter. -/
private theorem sum_conj_eq_of_filt {P : Matrix S S ℂ} (hP : P.IsHermitian)
    {K : I → Matrix S S ℂ} {G : J → Matrix S S ℂ} (s : Finset I) (s' : Finset J)
    (h : ∀ σ : Matrix S S ℂ, P * σ = σ → σ.IsHermitian →
      ∑ k ∈ s, K k * σ * (K k)ᴴ = ∑ i ∈ s', G i * σ * (G i)ᴴ)
    {σ : Matrix S S ℂ} (h1 : P * σ = σ) (h2 : σ * P = σ) :
    ∑ k ∈ s, K k * σ * (K k)ᴴ = ∑ i ∈ s', G i * σ * (G i)ᴴ := by
  have hs : P * σᴴ = σᴴ := by
    rw [← hP.eq, ← conjTranspose_mul, h2]
  set H₁ : Matrix S S ℂ := (2⁻¹ : ℂ) • (σ + σᴴ)
  set H₂ : Matrix S S ℂ := (-(2⁻¹ * Complex.I)) • (σ - σᴴ)
  have he : σ = H₁ + Complex.I • H₂ := by
    ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (2⁻¹ * (σ i j - σᴴ i j)) * Complex.I_sq
  have hH₁ : H₁.IsHermitian := by
    simp only [H₁, IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      star_inv₀, star_ofNat, add_comm]
  have hH₂ : H₂.IsHermitian := by
    simp only [H₂, IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      star_neg, star_mul', star_inv₀, star_ofNat, Complex.star_def, Complex.conj_I]
    rw [← neg_sub, smul_neg, ← neg_smul]
    ring_nf
  have hP₁ : P * H₁ = H₁ := by simp only [H₁, Matrix.mul_smul, Matrix.mul_add, h1, hs]
  have hP₂ : P * H₂ = H₂ := by simp only [H₂, Matrix.mul_smul, Matrix.mul_sub, h1, hs]
  rw [he, sum_conj_add_smul, sum_conj_add_smul, h H₁ hP₁ hH₁, h H₂ hP₂ hH₂]

omit [Fintype S] in
/-- An environment slice of a sum is the sum of the slices. -/
private theorem esl_sum {α : Type} (s : Finset I) (N : I → Matrix (α × T) (α × T) ℂ)
    (t t' : T) : EnvSlice.esl t t' (∑ k ∈ s, N k) = ∑ k ∈ s, EnvSlice.esl t t' (N k) := by
  ext x y
  simp [EnvSlice.esl, Matrix.sum_apply]

/-- **Two Kraus sums agreeing on the Hermitian inputs passing a filter agree, tensored with the
identity, on the Hermitian inputs passing the filter tensored with the identity**: the
environment slices of such an input pass the filter on both sides. -/
private theorem sum_conj_kron_one [Fintype T] [DecidableEq T] {P : Matrix S S ℂ}
    (hP : P.IsHermitian)
    {K : I → Matrix S S ℂ} {G : J → Matrix S S ℂ} (s : Finset I) (s' : Finset J)
    (h : ∀ σ : Matrix S S ℂ, P * σ = σ → σ.IsHermitian →
      ∑ k ∈ s, K k * σ * (K k)ᴴ = ∑ i ∈ s', G i * σ * (G i)ᴴ)
    {τ : Matrix (S × T) (S × T) ℂ} (h1 : (P ⊗ₖ (1 : Matrix T T ℂ)) * τ = τ)
    (h2 : τ.IsHermitian) :
    ∑ k ∈ s, (K k ⊗ₖ (1 : Matrix T T ℂ)) * τ * (K k ⊗ₖ (1 : Matrix T T ℂ))ᴴ =
      ∑ i ∈ s', (G i ⊗ₖ (1 : Matrix T T ℂ)) * τ * (G i ⊗ₖ (1 : Matrix T T ℂ))ᴴ := by
  have h3 : τ * (P ⊗ₖ (1 : Matrix T T ℂ)) = τ := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hP.eq, h2.eq] at this
  refine EnvSlice.esl_ext fun t t' => ?_
  simp only [esl_sum, conjTranspose_kronecker, conjTranspose_one, EnvSlice.esl_mul_kron_one,
    EnvSlice.esl_kron_one_mul]
  refine sum_conj_eq_of_filt hP s s' h ?_ ?_
  · rw [← EnvSlice.esl_kron_one_mul, h1]
  · rw [← EnvSlice.esl_mul_kron_one, h3]

end KrausSum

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

/-! ### Operators on the blocks of a location, in decoded coordinates of all the blocks -/

section DLift

variable {Lb' Rb W Eb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb] {α B : Type} [Fintype α]
  [DecidableEq α] [Fintype B] [DecidableEq B]

/-- **An operator on the decoded register of the blocks `α`**, with the syndromes and the
environments of their systems, **placed on the blocks `pos α`**: the identity on the logical
systems, the syndromes and the environments of the other blocks. -/
private noncomputable def dlift (pos : α ↪ B)
    (M : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  (lift pos (M.submatrix (regL α W Lb Rb Eb) (regL α W Lb Rb Eb))).submatrix
    (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm
    (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm

/-- The decoded register of the blocks `B` cut into that of the blocks `pos α`, regrouped, and
that of the other blocks. -/
private noncomputable def dE (pos : α ↪ B) :
    (B → Lb) × (B → Rb × (W → Eb)) ≃ ((α → Lb) × ((α → Rb) × (α × W → Eb))) ×
      ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) :=
  (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm.trans
    ((cutE pos _).trans (Equiv.prodCongr (regL α W Lb Rb Eb) (Equiv.refl _)))

omit [Fintype Lb] [Fintype Rb] [DecidableEq W] [Fintype Eb] [DecidableEq α] in
/-- The placed operator is the operator tensor the identity on the other blocks. -/
private theorem dlift_eq_kron (pos : α ↪ B)
    (M : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ) :
    dlift pos M = (M ⊗ₖ (1 : Matrix ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))
      ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) ℂ)).submatrix (dE pos) (dE pos) := by
  rw [dlift, lift_eq_kron]
  rfl

/-- Placement on the blocks `pos α` is multiplicative. -/
private theorem dlift_mul (pos : α ↪ B)
    (M M' : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ) :
    dlift pos (M * M') = dlift pos M * dlift pos M' := by
  simp only [dlift_eq_kron, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype Lb] [Fintype Rb] [DecidableEq W] [Fintype Eb] [DecidableEq α] in
/-- The zero operator placed is zero. -/
private theorem dlift_zero (pos : α ↪ B) :
    dlift pos (0 : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ) = 0 := by
  rw [dlift_eq_kron, zero_kronecker, submatrix_zero]
  rfl

omit [Fintype Lb] [Fintype Rb] [DecidableEq W] [Fintype Eb] [DecidableEq α] in
/-- **A logical operator times an operator on the syndromes and environments, placed**, is the
logical operator placed times the other one placed. -/
private theorem dlift_kronecker (pos : α ↪ B) (U : Matrix (α → Lb) (α → Lb) ℂ)
    (A' : Matrix ((α → Rb) × (α × W → Eb)) ((α → Rb) × (α × W → Eb)) ℂ) :
    dlift pos (U ⊗ₖ A') =
      lift pos U ⊗ₖ lift pos (A'.submatrix (regS α W Rb Eb) (regS α W Rb Eb)) := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  have hr : ∀ (l : B → Lb) (s : B → Rb × (W → Eb)), regL α W Lb Rb Eb
      ((BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm (l, s) ∘ pos) =
        (l ∘ pos, regS α W Rb Eb (s ∘ pos)) := fun _ _ => rfl
  have hp : ∀ (l : B → Lb) (s : B → Rb × (W → Eb)) b,
      (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm (l, s) b = (l b, s b) := fun _ _ _ => rfl
  simp only [dlift, submatrix_apply, lift_apply, kroneckerMap_apply, hr, hp, Prod.mk.injEq]
  by_cases h1 : ∀ b, (∀ a, pos a ≠ b) → l b = l' b
  · by_cases h2 : ∀ b, (∀ a, pos a ≠ b) → s b = s' b
    · rw [ite_eq_left (fun b hb => ⟨h1 b hb, h2 b hb⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 fun b hb => (h b hb).2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 fun b hb => (h b hb).1), ite_eq_right h1, zero_mul]

/-- **A Kraus sum of placed operators** is the Kraus sum of the operators tensor the identity
on the other blocks, regrouped. -/
private theorem sum_dlift_conj {I : Type} (pos : α ↪ B) (s : Finset I)
    (M : I → Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ)
    (σ : Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ) :
    ∑ k ∈ s, dlift pos (M k) * σ * (dlift pos (M k))ᴴ =
      (∑ k ∈ s, (M k ⊗ₖ (1 : Matrix ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))
          ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) ℂ)) *
        σ.submatrix (dE pos).symm (dE pos).symm *
        (M k ⊗ₖ (1 : Matrix ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))
          ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) ℂ))ᴴ).submatrix (dE pos) (dE pos) := by
  have hσ : σ = (σ.submatrix (dE pos).symm (dE pos).symm).submatrix (dE pos) (dE pos) := by
    simp
  have hs : ∀ f : I → Matrix (((α → Lb) × ((α → Rb) × (α × W → Eb))) ×
      ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))))
      (((α → Lb) × ((α → Rb) × (α × W → Eb))) ×
      ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))) ℂ,
      (∑ k ∈ s, f k).submatrix (dE pos) (dE pos) = ∑ k ∈ s, (f k).submatrix (dE pos) (dE pos) := by
    intro f
    ext x y
    simp [Matrix.sum_apply]
  rw [hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [hσ]
  rw [dlift_eq_kron, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- An input passing a placed filter passes the filter tensor the identity, regrouped. -/
private theorem dlift_mul_eq {pos : α ↪ B}
    {P : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ}
    {σ : Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ}
    (h : dlift pos P * σ = σ) :
    (P ⊗ₖ (1 : Matrix ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))
        ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) ℂ)) *
        σ.submatrix (dE pos).symm (dE pos).symm =
      σ.submatrix (dE pos).symm (dE pos).symm := by
  rw [dlift_eq_kron] at h
  calc _ = (((P ⊗ₖ (1 : Matrix ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb)))
          ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) ℂ)).submatrix (dE pos)
          (dE pos)).submatrix (dE pos).symm (dE pos).symm) *
        σ.submatrix (dE pos).symm (dE pos).symm := by simp
    _ = _ := by rw [submatrix_mul_equiv, h]

/-- The filters of the code with environments on all the blocks `α`, regrouped. -/
private theorem gFilt_envExt_univ (Q : BlockCode (W → Lb') Lb Rb) (e₀ : W → Eb) (τ : α → ℕ) :
    (Q.envExt (W → Eb) e₀).gFilt univ τ =
      (Q.gFilt univ τ ⊗ₖ (1 : Matrix (α × W → Eb) (α × W → Eb) ℂ)).submatrix
        (regS α W Rb Eb) (regS α W Rb Eb) := by
  ext u u'
  simp only [BlockCode.gFilt, mem_univ, ↓reduceIte, piKron_apply, submatrix_apply,
    kroneckerMap_apply, BlockCode.envExt]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← EnvCode.one_apply_pi]
  change (1 : Matrix (α → W → Eb) _ ℂ) _ _ = (1 : Matrix (α × W → Eb) _ ℂ)
    (cur (Equiv.refl (α × W)) Eb fun c => (u c).2) (cur (Equiv.refl (α × W)) Eb fun c => (u' c).2)
  simp only [Matrix.one_apply, EquivLike.apply_eq_iff_eq]

/-- **The filters of a code on the blocks `pos α`** are its filters on all the blocks `α`,
placed. -/
private theorem gFilt_map {Y : Type} [Fintype Y] [DecidableEq Y] (Q : BlockCode Y Lb Rb)
    (pos : α ↪ B) (τ : B → ℕ) :
    Q.gFilt (univ.map pos) τ = lift pos (Q.gFilt univ fun c => τ (pos c)) := by
  rw [BlockCode.gFilt, BlockCode.gFilt, piKron_eq_cutE pos, lift_eq_kron]
  have h1 : (fun a => if pos a ∈ univ.map pos then Q.filt (τ (pos a)) else 1) =
      fun c => if c ∈ univ then Q.filt (τ (pos c)) else 1 := by
    funext a
    rw [ite_eq_left (mem_map_of_mem pos (mem_univ a)), ite_eq_left (mem_univ a)]
  have h2 : (piKron fun b : {b // b ∉ univ.map pos} =>
      if b.val ∈ univ.map pos then Q.filt (τ b) else 1) = 1 :=
    (congrArg piKron (funext fun b => ite_eq_right b.property)).trans piKron_one
  rw [h1, h2]

end DLift

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] (K : Kit A W Sc Rb)

section KitDecoded

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] {B : Type} [Fintype B] [DecidableEq B]

/-- **An operator of a gadget alone, placed, in decoded coordinates of all the blocks** is its
decoded operator placed on the blocks of the location. -/
private theorem gdec_conj {a : ℕ} (e₀ : W → Eb)
    (N : Matrix ((Fin a × W → Lb) × (Fin a × W → Eb)) ((Fin a × W → Lb) × (Fin a × W → Eb)) ℂ) :
    piKron (fun _ : Fin a => (K.code.envExt (W → Eb) e₀).D) *
        N.submatrix (regE (Equiv.refl (Fin a × W)) Lb Eb)
          (regE (Equiv.refl (Fin a × W)) Lb Eb) *
        (piKron fun _ : Fin a => (K.code.envExt (W → Eb) e₀).D)ᴴ =
      (K.gdec N).submatrix (regL (Fin a) W Lb Rb Eb) (regL (Fin a) W Lb Rb Eb) := by
  rw [piKron_envExt_D, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, gdec,
    submatrix_submatrix]
  rfl

/-- **An operator of a gadget alone, placed on the systems of the blocks `pos`, in decoded
coordinates of all the blocks**, is its decoded operator placed on the blocks `pos`. -/
private theorem dconj_place_gad {a : ℕ} (e₀ : W → Eb) (pos : Fin a ↪ B)
    (N : Matrix ((Fin a × W → Lb) × (Fin a × W → Eb)) ((Fin a × W → Lb) × (Fin a × W → Eb)) ℂ) :
    dconj K.code (Equiv.refl (B × W)) e₀ (place (pos.prodMap (Function.Embedding.refl W)) N) =
      dlift pos (K.gdec N) := by
  rw [dconj_eq, place_prodMap_regE, piKron_lift_conj (K.code.envExt (W → Eb) e₀).D_unitary,
    gdec_conj]
  rfl

/-- **The filters of the blocks of a gadget alone, placed**, are the filters of the blocks of
the location in decoded coordinates of all the blocks. -/
private theorem dlift_one_kronecker_gFilt {a : ℕ} (e₀ : W → Eb) (pos : Fin a ↪ B) (τ : B → ℕ) :
    dlift pos ((1 : Matrix (Fin a → Lb) (Fin a → Lb) ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => τ (pos c)) ⊗ₖ
          (1 : Matrix (Fin a × W → Eb) (Fin a × W → Eb) ℂ))) =
      (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (K.code.envExt (W → Eb) e₀).gFilt (univ.map pos) τ := by
  rw [dlift_kronecker, lift_one, ← gFilt_envExt_univ K.code e₀, gFilt_map]

end KitDecoded

variable [Inhabited Lb]

open scoped Classical in
/-- **The gadget of the shape `σ` for the parameter `p` is correct without faults**
(`Kit.GadFTAt` for realizations without faulty location): on the inputs passing the filters
`ρ c` of its blocks, `∑ c, ρ c ≤ t`, its Kraus operators act as the instrument of the shape
with outputs passing the `(∑ c, ρ c)`-filters. -/
def GadFT0 (t : ℕ) (σ : A.Sh) (p : A.P σ) : Prop :=
  ∀ {R : Type} [Fintype R] [DecidableEq R]
    (r : (K.gadC σ p).ViewRealization R (∅ : Finset (Fin (K.ng σ + 2)))),
    (∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i)) →
    ∀ (s : Fin (A.ar σ) → Sc) (ρ : Fin (A.ar σ) → ℕ), ∑ c, ρ c ≤ t →
      GadIdeal (A.gate σ p) (A.vis σ)
        (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
        (K.code.gFilt univ (fun _ => ∑ c, ρ c) ⊗ₖ (1 : Matrix R R ℂ))
        (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) s pth))
        (fun pth => r.pOut (List.finRange (K.ng σ + 2)) s pth)
        (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) s o))

/-- A fault-tolerant gadget is correct without faults. -/
theorem gadFT0_of_gadFTAt {t : ℕ} {σ : A.Sh} {p : A.P σ} (h : K.GadFTAt t σ p) :
    K.GadFT0 t σ p := fun r hr s ρ hρ => by
  simpa using h r hr s ρ (by simpa using hρ)

/-- **The kit is fault tolerant with the fragile shapes `fr`** (Gottesman, Definition 10.5
and Section 13.5): its EC gadget and the gadgets of the other shapes are fault tolerant, and
the gadgets of the fragile shapes are correct without faults. -/
structure IsFTF (t : ℕ) (fr : A.Sh → Bool) : Prop where
  ec : K.ECFT t
  gad : ∀ σ, fr σ = false → ∀ p, K.GadFTAt t σ p
  gad0 : ∀ σ, fr σ = true → ∀ p, K.GadFT0 t σ p

/-- A fault-tolerant kit is fault tolerant with any fragile shapes. -/
theorem IsFT.isFTF {t : ℕ} (h : K.IsFT t) (fr : A.Sh → Bool) : K.IsFTF t fr :=
  ⟨h.ec, fun σ _ p => h.gad σ p, fun σ _ p => K.gadFT0_of_gadFTAt (h.gad σ p)⟩

open scoped Classical in
/-- **The gadget of a shape acts as its instrument inside a realization with `s` faulty
locations** when the gadget is fault tolerant, or when it is correct without faults and
`s = 0`. -/
private theorem gadIdeal_of_or {t s : ℕ} {σ : A.Sh} {p : A.P σ}
    (hK : K.GadFTAt t σ p ∨ s = 0 ∧ K.GadFT0 t σ p) {R : Type} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (K.ng σ + 2))} (r : (K.gadC σ p).ViewRealization R F) (hF : s = #F)
    (hr : ∀ i m k, RegLocal (r.op i ((K.gadC σ p).gate i m) k) ((K.gadAt σ p).blk i))
    (sc : Fin (A.ar σ) → Sc) (ρ : Fin (A.ar σ) → ℕ) (hρ : ∑ c, ρ c + #F ≤ t) :
    GadIdeal (A.gate σ p) (A.vis σ)
      (K.code.gFilt univ ρ ⊗ₖ (1 : Matrix R R ℂ))
      (K.code.gFilt univ (fun _ => ∑ c, ρ c + #F) ⊗ₖ (1 : Matrix R R ℂ))
      (fun pth => K.gdec (r.pOp (List.finRange (K.ng σ + 2)) sc pth))
      (fun pth => r.pOut (List.finRange (K.ng σ + 2)) sc pth)
      (fun o => K.fin σ ((K.gadC σ p).runMem (List.finRange (K.ng σ + 2)) sc o)) := by
  rcases hK with h | ⟨h0, h⟩
  · exact h r hr sc ρ hρ
  · obtain rfl : F = ∅ := card_eq_zero.1 (hF.symm.trans h0)
    simpa using h r hr sc ρ (by simpa using hρ)

variable {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (K.nc C + 2))}
  (r : (K.compile C).cm.ViewLocalRealization (K.compile C).blk Eb F')

open scoped Classical in
/-- **The gadget of a location of the level compiled from a kit acts as an ideal location on
filtered inputs inside every realization**, when the gadget of its shape is fault tolerant, or
correct without faults and none of its locations is faulty. -/
private theorem level_gad_of {t : ℕ} (j : Fin (n + 2)) (e₀ : W → Eb) (m : M × (B → Sc))
    (hK : K.GadFTAt t (C.prog.sh j) (C.prog.sel j m.1) ∨
      nFaults F' (gadList (K.ce C) j) = 0 ∧ K.GadFT0 t (C.prog.sh j) (C.prog.sel j m.1))
    (ρ : B → ℕ) (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  obtain ⟨F, rs, φ, ψ, hF, hloc, hop, hout, hfin⟩ := K.exists_alone_gad C r j m
  have hsum : ∑ b ∈ C.layout.blk j, ρ b = ∑ c, ρ (C.prog.pos j c) := Finset.sum_map _ _ _
  have hρ' : ∑ c, ρ (C.prog.pos j c) + #F ≤ t := by
    rw [hF, ← hsum]
    exact hρ
  have hG0 := K.gadIdeal_of_or hK rs hF.symm hloc (fun c => m.2 (C.prog.pos j c))
    (fun c => ρ (C.prog.pos j c)) hρ'
  obtain ⟨hfilt, Ik, hIk, hIk', Kk, outc, kbr, ⟨Ak, hAk, hAs⟩, hKf, hKnone, hKvis, hKsum⟩ := hG0
  have hG : ∀ q, dconj K.code (Equiv.refl (B × W)) e₀
      (r.toViewRealization.pOp (gadList (K.ce C) j) m q) =
      dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
        (fun c => m.2 (C.prog.pos j c)) (φ q))) := fun q => by
    rw [hop q, dconj_place_gad]
  have hFi : (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A.ar (C.prog.sh j)) → Lb) _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
          (1 : Matrix (Fin (A.ar (C.prog.sh j)) × W → Eb) _ ℂ))) :=
    (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) ρ).symm
  have hFo : (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
      (K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        (fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j)) =
      dlift (C.prog.pos j) ((1 : Matrix (Fin (A.ar (C.prog.sh j)) → Lb) _ ℂ) ⊗ₖ
        (K.code.gFilt univ (fun _ => ∑ c, ρ (C.prog.pos j c) + #F) ⊗ₖ
          (1 : Matrix (Fin (A.ar (C.prog.sh j)) × W → Eb) _ ℂ))) := by
    rw [← hF, hsum]
    exact (dlift_one_kronecker_gFilt K e₀ (C.prog.pos j) _).symm
  have hP : ((1 : Matrix (Fin (A.ar (C.prog.sh j)) → Lb) _ ℂ) ⊗ₖ
      (K.code.gFilt univ (fun c => ρ (C.prog.pos j c)) ⊗ₖ
        (1 : Matrix (Fin (A.ar (C.prog.sh j)) × W → Eb) _ ℂ))).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      conjTranspose_one, (K.code.gFilt_isHermitian _ _).eq]
  refine ⟨fun q => ?_, Ik, hIk, hIk', fun k => dlift (C.prog.pos j) (Kk k), outc,
    fun k => (kbr k).map ψ.symm, ⟨fun k => lift (C.prog.pos j)
      ((Ak k).submatrix (regS _ W Rb Eb) (regS _ W Rb Eb)), fun k => ?_, fun o => ?_⟩,
    fun k => ?_, fun k => ?_, fun k hk => ?_, fun k x' hk d₂ _ => ?_, fun x' σ' h1 h2 => ?_⟩
  · dsimp only
    rw [hG, hFi, hFo, ← dlift_mul, ← dlift_mul, hfilt]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    rfl
  · dsimp only
    rw [sum_lift_conjTranspose_mul]
    erw [hAs o]
    rw [submatrix_one_equiv, lift_one]
  · have hA := hAk k
    dsimp only at hA ⊢
    rw [hA, dlift_kronecker]
    exact isBlockLocal_kronecker (isSupportedOn_lift _ _) (isSupportedOn_lift _ _)
  · rw [hFi, hFo, ← dlift_mul, ← dlift_mul, hKf k]
  · rw [hFi, ← dlift_mul, hKnone k (Option.map_eq_none_iff.1 hk), dlift_zero]
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hv : A.vis (C.prog.sh j) (outc k) = A.vis (C.prog.sh j) (K.dlab C j (ψ.symm a)) := by
      rw [hKvis k a ha, ← hfin, Equiv.apply_symm_apply]
    change C.prog.upd j d₂ (A.vis _ (outc k)) =
      C.prog.upd j d₂ (A.vis _ (K.dlab C j (ψ.symm a)))
    rw [hv]
  · have hL : (univ.filter fun k => (kbr k).map ψ.symm = some x') =
        univ.filter fun k => kbr k = some (ψ x') := by
      refine Finset.filter_congr fun k _ => ?_
      rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [ha, Equiv.apply_symm_apply]
      · exact fun h => ⟨ψ x', h, ψ.symm_apply_apply x'⟩
    have hR : ∑ i ∈ univ.filter fun i => r.toViewRealization.pOut (gadList (K.ce C) j) m i = x',
        dconj K.code (Equiv.refl (B × W)) e₀ (r.toViewRealization.pOp (gadList (K.ce C) j) m i) *
          σ' * (dconj K.code (Equiv.refl (B × W)) e₀
            (r.toViewRealization.pOp (gadList (K.ce C) j) m i))ᴴ =
        ∑ i ∈ univ.filter fun i =>
            rs.pOut (List.finRange (K.ng (C.prog.sh j) + 2)) (fun c => m.2 (C.prog.pos j c)) i =
              ψ x',
          dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)) * σ' *
          (dlift (C.prog.pos j) (K.gdec (rs.pOp (List.finRange (K.ng (C.prog.sh j) + 2))
            (fun c => m.2 (C.prog.pos j c)) i)))ᴴ := by
      refine Finset.sum_equiv φ (fun i => ?_) fun i _ => by rw [hG]
      simp only [mem_filter, mem_univ, true_and, hout, ψ.apply_eq_iff_eq]
    rw [hFi] at h1
    simp only [hL]
    rw [hR, sum_dlift_conj, sum_dlift_conj,
      sum_conj_kron_one hP _ _ (hKsum (ψ x')) (dlift_mul_eq h1) (h2.submatrix _)]

open scoped Classical in
/-- The gadget of a location of the level compiled from a kit acts as an ideal location on
filtered inputs inside every realization, when the gadgets of its shape are fault tolerant. -/
theorem level_gad_at {t : ℕ} (j : Fin (n + 2)) (hK : ∀ p, K.GadFTAt t (C.prog.sh j) p)
    (e₀ : W → Eb) (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) :=
  K.level_gad_of C r j e₀ m (Or.inl (hK _)) ρ hρ

open scoped Classical in
/-- The gadget of a location of a fragile shape acts as an ideal location on filtered inputs
inside every realization none of whose faulty locations is in the gadget. -/
theorem level_gad0 {t : ℕ} (j : Fin (n + 2)) (hK : ∀ p, K.GadFT0 t (C.prog.sh j) p)
    (hF : ∀ a : Fin K.glen, ∀ x ∈ F',
      K.ce C x ≠ DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a)
    (e₀ : W → Eb) (m : M × (B → Sc)) (ρ : B → ℕ)
    (hρ : ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j) ≤ t) :
    ChanIdeal C.cm C.layout j m.1 ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j) ρ)
      ((K.code.envExt (W → Eb) e₀).gFilt (C.layout.blk j)
        fun _ => ∑ b ∈ C.layout.blk j, ρ b + nFaults F' (gadList (K.ce C) j))
      (fun p => dconj K.code (Equiv.refl (B × W)) e₀
        (r.toViewRealization.pOp (gadList (K.ce C) j) m p))
      (fun p => r.toViewRealization.pOut (gadList (K.ce C) j) m p) (K.dlab C j) := by
  refine K.level_gad_of C r j e₀ m (Or.inr ⟨card_eq_zero.2 ?_, hK _⟩) ρ hρ
  refine filter_eq_empty_iff.2 fun x hx hl => ?_
  obtain ⟨a, ha⟩ := of_decide_eq_true (List.mem_filter.1 hl).2
  exact hF a x hx ha

variable [DecidableEq Out]

/-- **A kit fault tolerant with fragile shapes compiles every circuit into a level with
fragile locations** (Gottesman, Definitions 10.5, 10.6, Section 13.5): all the locations of
the gadget of a location of fragile shape are fragile. -/
theorem level_isFTF {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr) :
    (K.level C).IsFTF t fun j => if fr (C.prog.sh j) = true then univ else ∅ where
  ec r e₀ k m p := K.level_ec C r hK.ec e₀ k m p
  gad r e₀ j m ρ hfrag hρ := by
    by_cases hj : fr (C.prog.sh j) = true
    · refine K.level_gad0 C r j (hK.gad0 _ hj) (fun a x hx => hfrag a ?_ x hx) e₀ m ρ hρ
      rw [ite_eq_left hj]
      exact mem_univ a
    · exact K.level_gad_at C r j (hK.gad _ (by simpa using hj)) e₀ m ρ hρ

/-- **One level of a kit with fragile shapes maps the two rates by `fragStep`** (Gottesman,
Theorem 14.6 with two kinds of locations, Section 14.7.6): if the EC gadget and the gadgets of
the ordinary shapes are made of ordinary shapes and the gadget of a fragile shape has at most
one location of fragile shape, block-local CP noise of rates `r false` on the ordinary and
`r true` on the fragile locations of the compiled circuit is simulated by noise of rates
`fragStep C glen t r` on the circuit, `C` the number of sets of `t + 1` locations among
`2 * amax * (ne + 2) + glen`. -/
theorem profileReducesF [Nonempty B] [Nonempty W] [Fintype Sc] [DecidableEq Sc] [Fintype M]
    [DecidableEq M] [Fintype Out] {t : ℕ} {fr : A.Sh → Bool} (hK : K.IsFTF t fr)
    (hec : ∀ i, fr (K.ec.sh i) = false) (hg : ∀ σ, fr σ = false → ∀ i, fr (K.gsh σ i) = false)
    (h1 : ∀ σ, #{i | fr (K.gsh σ i) = true} ≤ 1) (I : Type*) [Fintype I] {r : Bool → ℝ}
    (hr : 0 ≤ r) :
    ProfileReduces I ((K.compile C).cm.noisyViewAny (K.compile C).blk)
      (C.cm.noisyViewAny C.layout.blk) (fun x => fr ((K.compile C).prog.sh x))
      (fun j => fr (C.prog.sh j)) r
      (fragStep ((2 * K.amax * (K.ne + 2) + K.glen).choose (t + 1)) K.glen t r) := by
  let H := (K.level C).cmLevelF (K.level_isFTF C hK)
  have hfr : ∀ j, H.frag j = if fr (C.prog.sh j) = true then univ else ∅ := fun _ => rfl
  have hmem : ∀ j x, x ∈ H.fragPre j ↔
      ∃ a ∈ H.frag j, H.e x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j a := fun j x => by
    simp [CMLevelF.fragPre]
  have hgad : ∀ x j' i, K.locE C x = Sum.inl ⟨j', i⟩ →
      H.e x = DagExRec.Site.gad (Lg := fun _ => Fin K.glen) j'
        (Fin.castLE (K.ng_le (C.prog.sh j')) i) := fun x j' i hx => by
    change K.csite C (K.locE C x) = _
    rw [hx]
    rfl
  have hfp : ∀ j x, x ∈ H.fragPre j → ∃ i, K.locE C x = Sum.inl ⟨j, i⟩ := fun j x hx => by
    obtain ⟨a, -, ha⟩ := (hmem j x).1 hx
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩
    · rw [hgad x j' i hl] at ha
      obtain rfl := (Sigma.mk.inj_iff.1 (Sum.inr_injective ha)).1
      exact ⟨i, rfl⟩
    · exact absurd (show H.e x = DagExRec.Site.ec k i by
        change K.csite C (K.locE C x) = _
        rw [hl]
        rfl).symm (fun h => DagExRec.Site.ec_ne_gad _ _ _ _ (h.trans ha))
  have hm : ∀ j, #(C.layout.blk j) ≤ K.amax := fun j => by
    change #(univ.map (C.prog.pos j)) ≤ _
    rw [card_map, card_univ, Fintype.card_fin]
    exact K.ar_le _
  refine H.profileReduces (fun j => ?_) _ _ (fun j hj => ?_) (fun j x hx hx' => ?_)
    (fun j => ?_) (fun j => ?_) I hr
  · have h := C.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2)) (Lg := Fin K.glen) hm j
      fun _ => false
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  · rw [hfr, ite_eq_right (by simp [hj])]
  · change fr (K.csh C (K.locE C x)) = false
    rcases hl : K.locE C x with ⟨j', i⟩ | ⟨k, i⟩
    · change fr (K.gsh (C.prog.sh j') i) = false
      have h := (mem_filter.1 hx).2
      rw [hgad x j' i hl, DagExRec.Wiring.mem_exRec, DagExRec.Wiring.inExRec_gad] at h
      subst h
      cases hf : fr (C.prog.sh j')
      · exact hg _ hf i
      · refine absurd ((hmem j' x).2 ⟨_, ?_, hgad x j' i hl⟩) hx'
        rw [hfr, ite_eq_left hf]
        exact mem_univ _
    · exact hec i
  · refine card_le_one.2 fun x hx y hy => ?_
    obtain ⟨hxf, hxk⟩ := mem_filter.1 hx
    obtain ⟨hyf, hyk⟩ := mem_filter.1 hy
    obtain ⟨i, hi⟩ := hfp j x hxf
    obtain ⟨i', hi'⟩ := hfp j y hyf
    have hk : ∀ z i, K.locE C z = Sum.inl ⟨j, i⟩ → fr ((K.compile C).prog.sh z) = true →
        i ∈ ({i | fr (K.gsh (C.prog.sh j) i) = true} : Finset _) := fun z i hz h => by
      change fr (K.csh C (K.locE C z)) = true at h
      rw [hz] at h
      exact mem_filter.2 ⟨mem_univ _, h⟩
    obtain rfl := card_le_one.1 (h1 _) i (hk x i hi hxk) i' (hk y i' hi' hyk)
    exact (K.locE C).injective (hi.trans hi'.symm)
  · calc #((H.fragPre j).filter fun x => fr ((K.compile C).prog.sh x) = false)
        ≤ #(H.fragPre j) := card_filter_le _ _
      _ ≤ #((univ : Finset (Fin K.glen)).image
          (DagExRec.Site.gad (Lk := Layout.ULink C.blk) (Le := Fin (K.ne + 2))
            (Lg := fun _ => Fin K.glen) j)) :=
        card_le_card_of_injOn H.e (fun x hx => by
          obtain ⟨a, -, ha⟩ := (hmem j x).1 hx
          exact mem_image.2 ⟨a, mem_univ _, ha.symm⟩) H.e.injective.injOn
      _ ≤ #(univ : Finset (Fin K.glen)) := card_image_le
      _ = K.glen := by rw [card_univ, Fintype.card_fin]

end Kit

end HilbertMB
