/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.KitFT
/-!
# Operators on some of the blocks of a kit, in decoded coordinates

An operator placed along an embedding of systems is the operator tensor the identity on the
other systems. The operators of a gadget of a kit placed on the blocks of its location are
therefore, in the decoded coordinates of all the blocks, the decoded operators of the gadget
alone tensor the identity on the other blocks, and Kraus sums that agree on the Hermitian inputs
passing the filters of the gadget agree on those passing the filters placed.

## Main definitions and statements

* `Kit.klift`: an operator tensored with the identity along an equivalence.
* `Kit.lift_eq_klift`: an operator placed along an embedding as such an operator.
* `Kit.sum_conj_kron_one`: two Kraus sums agreeing on the Hermitian inputs passing a filter agree
  tensored with the identity.
* `Kit.dconj_place_single`, `Kit.dconj_place_gad`: the operators on one block, and on the blocks
  of a location, in decoded coordinates of all the blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

/-- The identity on a product, entry by entry. -/
theorem one_apply_prod {a b : Type} [DecidableEq a] [DecidableEq b] (p q : a × b) :
    (1 : Matrix (a × b) (a × b) ℂ) p q =
      (1 : Matrix a a ℂ) p.1 q.1 * (1 : Matrix b b ℂ) p.2 q.2 := by
  rw [← one_kronecker_one, kroneckerMap_apply]

/-- The identity read through an equivalence. -/
theorem one_apply_equiv {a b : Type} [DecidableEq a] [DecidableEq b] (e : a ≃ b)
    (x y : a) : (1 : Matrix b b ℂ) (e x) (e y) = (1 : Matrix a a ℂ) x y := by
  rw [← submatrix_apply (1 : Matrix b b ℂ) e e, submatrix_one_equiv]

/-! ### Operators tensored with the identity along an equivalence -/

section KLift

variable {D G R : Type} [Fintype D] [Fintype G] [DecidableEq R]

/-- **An operator on `G` tensored with the identity on `R`**, read in the coordinates `D`
through an equivalence `D ≃ G × R`. -/
noncomputable def klift (e : D ≃ G × R) (M : Matrix G G ℂ) : Matrix D D ℂ :=
  (M ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e

/-- Tensoring with the identity is multiplicative. -/
theorem klift_mul [Finite R] (e : D ≃ G × R) (M M' : Matrix G G ℂ) :
    klift e (M * M') = klift e M * klift e M' := by
  have := Fintype.ofFinite R
  simp only [klift, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

omit [Fintype D] [Fintype G] in
/-- The zero operator tensored with the identity is zero. -/
theorem klift_zero (e : D ≃ G × R) : klift e (0 : Matrix G G ℂ) = 0 := by
  rw [klift, zero_kronecker, submatrix_zero]
  rfl

omit [Fintype D] [Fintype G] in
/-- The identity tensored with the identity is the identity. -/
theorem klift_one [DecidableEq D] [DecidableEq G] (e : D ≃ G × R) :
    klift e (1 : Matrix G G ℂ) = 1 := by
  rw [klift, one_kronecker_one, submatrix_one_equiv]

omit [Fintype D] [Fintype G] in
/-- Tensoring with the identity commutes with the adjoint. -/
theorem klift_conjTranspose (e : D ≃ G × R) (M : Matrix G G ℂ) :
    (klift e M)ᴴ = klift e Mᴴ := by
  rw [klift, klift, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

omit [Fintype D] [Fintype G] in
/-- Tensoring with the identity is additive over finite sums. -/
theorem klift_sum {I : Type} (e : D ≃ G × R) (s : Finset I) (M : I → Matrix G G ℂ) :
    klift e (∑ i ∈ s, M i) = ∑ i ∈ s, klift e (M i) := by
  ext x y
  simp only [klift, submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- **A Kraus sum of operators tensored with the identity** is the Kraus sum of the operators
tensor the identity on the input read in the coordinates `G × R`. -/
theorem sum_klift_conj [Fintype R] {I : Type} (e : D ≃ G × R) (s : Finset I)
    (M : I → Matrix G G ℂ) (σ : Matrix D D ℂ) :
    ∑ k ∈ s, klift e (M k) * σ * (klift e (M k))ᴴ =
      (∑ k ∈ s, (M k ⊗ₖ (1 : Matrix R R ℂ)) * σ.submatrix e.symm e.symm *
        (M k ⊗ₖ (1 : Matrix R R ℂ))ᴴ).submatrix e e := by
  have hσ : σ = (σ.submatrix e.symm e.symm).submatrix e e := by simp
  have hs : ∀ f : I → Matrix (G × R) (G × R) ℂ,
      (∑ k ∈ s, f k).submatrix e e = ∑ k ∈ s, (f k).submatrix e e := by
    intro f
    ext x y
    simp [Matrix.sum_apply]
  rw [hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs => rw [hσ]
  rw [klift, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- An input passing a filter tensored with the identity passes it in the coordinates
`G × R`. -/
theorem klift_mul_eq [Fintype R] {e : D ≃ G × R} {P : Matrix G G ℂ} {σ : Matrix D D ℂ}
    (h : klift e P * σ = σ) :
    (P ⊗ₖ (1 : Matrix R R ℂ)) * σ.submatrix e.symm e.symm = σ.submatrix e.symm e.symm := by
  calc _ = ((klift e P).submatrix e.symm e.symm) * σ.submatrix e.symm e.symm := by
        simp [klift]
    _ = _ := by rw [submatrix_mul_equiv, h]

end KLift

/-! ### Placement along an embedding as a Kronecker product -/

section CutLift

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- The systems `α` as the systems of the image of an embedding. -/
noncomputable def imEquiv (ι : α ↪ β) : α ≃ {b // b ∈ univ.map ι} :=
  Equiv.ofBijective (fun a => ⟨ι a, mem_map_of_mem ι (mem_univ a)⟩)
    ⟨fun a a' h => ι.injective (congrArg Subtype.val h), fun ⟨b, hb⟩ => by
      obtain ⟨a, -, rfl⟩ := mem_map.1 hb
      exact ⟨a, rfl⟩⟩

/-- A configuration of the systems `β` cut into its part on the image of an embedding, read
along the embedding, and its part off the image. -/
noncomputable def cutE (ι : α ↪ β) (X : Type) :
    (β → X) ≃ (α → X) × ({b // b ∉ univ.map ι} → X) :=
  (Register.cut (fun _ => X) (univ.map ι)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (imEquiv ι).symm (Equiv.refl X)) (Equiv.refl _))

/-- **An operator placed along an embedding is the operator tensor the identity** on the
systems off the image. -/
theorem lift_eq_klift {X : Type} [DecidableEq X] (ι : α ↪ β)
    (N : Matrix (α → X) (α → X) ℂ) : lift ι N = klift (cutE ι X) N := by
  ext σ τ
  have h : (∀ b, (∀ a, ι a ≠ b) → σ b = τ b) ↔
      (fun b : {b // b ∉ univ.map ι} => σ b.val) = fun b => τ b.val := by
    simp [funext_iff, mem_map]
  rw [lift_apply, klift, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  change _ = N (σ ∘ ι) (τ ∘ ι) * if (fun b : {b // b ∉ univ.map ι} => σ b.val) =
    fun b => τ b.val then 1 else 0
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rw [mul_zero]

/-- A product operator cut along the image of an embedding. -/
theorem piKron_eq_cutE {Y Z : Type} (ι : α ↪ β) (f : β → Matrix Y Z ℂ) :
    piKron f = (piKron (fun a => f (ι a)) ⊗ₖ
      piKron (fun b : {b // b ∉ univ.map ι} => f b)).submatrix (cutE ι Y) (cutE ι Z) := by
  ext x y
  change ∏ b, f b (x b) (y b) = (∏ a, f (ι a) (x (ι a)) (y (ι a))) *
    ∏ b : {b // b ∉ univ.map ι}, f b (x b) (y b)
  rw [← Finset.prod_mul_prod_compl (univ.map ι), Finset.prod_map,
    Finset.prod_subtype ((univ.map ι)ᶜ) (fun _ => mem_compl)]

variable {X : Type} [DecidableEq X]

/-- **The sum of the products `N_kᴴ N_k` of placed operators** is the sum placed. -/
theorem sum_lift_conjTranspose_mul [Fintype X] {I T : Type} [Fintype T]
    (ι : α ↪ β) (e : (α → X) ≃ T) (s : Finset I) (f : I → Matrix T T ℂ) :
    ∑ k ∈ s, (lift ι ((f k).submatrix e e))ᴴ * lift ι ((f k).submatrix e e) =
      lift ι ((∑ k ∈ s, (f k)ᴴ * f k).submatrix e e) := by
  classical
  have hs : (∑ k ∈ s, (f k)ᴴ * f k).submatrix e e =
      ∑ k ∈ s, ((f k)ᴴ * f k).submatrix e e := by
    ext x y
    simp [Matrix.sum_apply]
  rw [hs, lift_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lift_conjTranspose, ← lift_mul, conjTranspose_submatrix, submatrix_mul_equiv]

/-- **Conjugation by a product decoder commutes with placement**: for `D D† = 1`,
`(⨂_β D) (N placed) (⨂_β D)† = ((⨂_α D) N (⨂_α D)†) placed`. -/
theorem piKron_lift_conj [DecidableEq α] {Y : Type} [Fintype X] [DecidableEq Y]
    {D : Matrix Y X ℂ} (hD : D * Dᴴ = 1) (ι : α ↪ β)
    (M : Matrix (α → X) (α → X) ℂ) :
    piKron (fun _ : β => D) * lift ι M * (piKron fun _ : β => D)ᴴ =
      lift ι (piKron (fun _ : α => D) * M * (piKron fun _ : α => D)ᴴ) := by
  have hc : (piKron fun _ : {b // b ∉ univ.map ι} => D) *
      (piKron fun _ : {b // b ∉ univ.map ι} => D)ᴴ = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [hD, piKron_one]
  rw [piKron_eq_cutE ι (fun _ => D), lift_eq_klift, lift_eq_klift, klift, klift,
    conjTranspose_submatrix,
    submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, hc]

end CutLift

/-! ### Identities of Kraus sums on filtered inputs -/

section KrausSum

variable {S T I J : Type} [Fintype S]

/-- A Kraus sum is additive and homogeneous in its input. -/
theorem sum_conj_add_smul (s : Finset I) (G : I → Matrix S S ℂ) (X Y : Matrix S S ℂ)
    (c : ℂ) :
    ∑ k ∈ s, G k * (X + c • Y) * (G k)ᴴ =
      ∑ k ∈ s, G k * X * (G k)ᴴ + c • ∑ k ∈ s, G k * Y * (G k)ᴴ := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- **Two Kraus sums agreeing on the Hermitian inputs passing a filter agree on every input
passing it on both sides**: such an input is `H₁ + i H₂` with `H₁`, `H₂` Hermitian and passing
the filter. -/
theorem sum_conj_eq_of_filt {P : Matrix S S ℂ} (hP : P.IsHermitian)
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
theorem esl_sum {α : Type} (s : Finset I) (N : I → Matrix (α × T) (α × T) ℂ)
    (t t' : T) : EnvSlice.esl t t' (∑ k ∈ s, N k) = ∑ k ∈ s, EnvSlice.esl t t' (N k) := by
  ext x y
  simp [EnvSlice.esl, Matrix.sum_apply]

/-- **Two Kraus sums agreeing on the Hermitian inputs passing a filter agree, tensored with the
identity, on the Hermitian inputs passing the filter tensored with the identity**: the
environment slices of such an input pass the filter on both sides. -/
theorem sum_conj_kron_one [Fintype T] [DecidableEq T] {P : Matrix S S ℂ}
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

variable {Lb : Type} [DecidableEq Lb] {α B W E : Type} [Fintype α] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] [DecidableEq E]

/-- **An operator on the blocks `α` placed on the blocks `pos α`**, regrouped block by block, is
the regrouped operator placed along `pos`. -/
theorem place_prodMap_regE (pos : α ↪ B)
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

section OneBlock

variable {Lb' Lb Rb W Eb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  [Fintype Rb] [DecidableEq Rb] [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb]
  {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

/-- **The decoded operator of the compiled circuit** is the product decoder of the blocks
conjugating the operator regrouped block by block. -/
theorem dconj_eq (Q : BlockCode (W → Lb) Lb' Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)
    (X : Matrix ((B' → Lb) × (B' → Eb)) ((B' → Lb) × (B' → Eb)) ℂ) :
    dconj Q eb e₀ X = ((piKron fun _ : B => (Q.envExt (W → Eb) e₀).D) *
        X.submatrix (regE eb Lb Eb) (regE eb Lb Eb) *
        (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D)ᴴ).submatrix
      (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm
      (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm := by
  have hw : wd Q eb e₀ = (piKron fun _ : B => (Q.envExt (W → Eb) e₀).D).submatrix
      (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm (regE eb Lb Eb).symm := rfl
  rw [dconj, hw, conjTranspose_submatrix]
  conv_lhs => rw [show X = (X.submatrix (regE eb Lb Eb) (regE eb Lb Eb)).submatrix
    (regE eb Lb Eb).symm (regE eb Lb Eb).symm by simp]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

omit [Fintype Lb] [Fintype Rb] [DecidableEq Rb] [DecidableEq W] [Fintype Eb] in
/-- **An operator on the systems of the block `b` placed on them**, regrouped block by block,
is the operator on the block `b`. -/
theorem place_regE (eb : B' ≃ B × W) (ι : W ↪ B') (b : B)
    (hι : ∀ w, eb (ι w) = (b, w)) (N : Matrix ((W → Lb) × (W → Eb)) ((W → Lb) × (W → Eb)) ℂ) :
    (place ι N).submatrix (regE eb Lb Eb) (regE eb Lb Eb) = BlockCode.place1 b N := by
  have hι' : ∀ w, ι w = eb.symm (b, w) := fun w => by rw [← hι w, Equiv.symm_apply_apply]
  ext f g
  simp only [submatrix_apply, place, lift_apply, BlockCode.place1, piKron_update_apply,
    Matrix.one_apply, Finset.prod_boole]
  have hc : (∀ q : B', (∀ w, ι w ≠ q) →
        (BlockCode.pairEquiv B' Lb Eb).symm (regE eb Lb Eb f) q =
          (BlockCode.pairEquiv B' Lb Eb).symm (regE eb Lb Eb g) q) ↔
      ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c := by
    constructor
    · intro h c hc
      have hw : ∀ w, ((f c).1 w, (f c).2 w) = ((g c).1 w, (g c).2 w) := fun w => by
        have := h (eb.symm (c, w)) fun w' he => by
          rw [hι', eb.symm_apply_eq, Equiv.apply_symm_apply] at he
          simp_all
        simpa [regE, cur, BlockCode.pairEquiv] using this
      exact Prod.ext (funext fun w => congrArg Prod.fst (hw w))
        (funext fun w => congrArg Prod.snd (hw w))
    · intro h q hq
      have hb : (eb q).1 ≠ b := fun he => hq (eb q).2 (by
        rw [hι', eb.symm_apply_eq, ← he])
      have hfg := h (eb q).1 (by simpa using hb)
      simp only [regE, cur, BlockCode.pairEquiv]
      exact Prod.ext (congrFun (congrArg Prod.fst hfg) _) (congrFun (congrArg Prod.snd hfg) _)
  by_cases h : ∀ c ∈ ({b} : Finset B)ᶜ, f c = g c
  · rw [ite_eq_left (hc.2 h), ite_eq_left h, mul_one]
    simp [regE, cur, BlockCode.pairEquiv, hι, Function.comp_def]
  · rw [ite_eq_right (mt hc.1 h), ite_eq_right h, mul_zero]

/-- **An operator on the systems of the block `b`, placed, in decoded coordinates**, is its
decoded operator on the block `b`. -/
theorem dconj_place_single (Q : BlockCode (W → Lb) Lb' Rb) (eb : B' ≃ B × W)
    (e₀ : W → Eb) (ι : W ↪ B') (b : B) (hι : ∀ w, eb (ι w) = (b, w))
    (N : Matrix ((W → Lb) × (W → Eb)) ((W → Lb) × (W → Eb)) ℂ) :
    dconj Q eb e₀ (place ι N) =
      (BlockCode.place1 b ((Q.envExt (W → Eb) e₀).D * N * (Q.envExt (W → Eb) e₀).Dᴴ)).submatrix
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm
        (BlockCode.pairEquiv B Lb' (Rb × (W → Eb))).symm := by
  rw [dconj_eq, place_regE eb ι b hι,
    BlockCode.piKron_place1_conj fun _ => (Q.envExt (W → Eb) e₀).D_unitary]

omit [Fintype Lb] [Fintype Rb] [Fintype W] [DecidableEq W] [Fintype Eb] [Fintype B']
  [DecidableEq B'] [DecidableEq Eb] in
/-- The identity on the logical register times an operator on the syndromes of one block, as
the operator `1 ⊗ A` on the block, regrouped. -/
theorem one_kronecker_place1 {R : Type} [DecidableEq R] (b : B) (A : Matrix R R ℂ) :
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

omit [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] [Fintype W] [DecidableEq W]
  [Fintype Eb] [DecidableEq Eb] [Fintype B'] [DecidableEq B'] in
/-- Operators on one block multiply, regrouped. -/
theorem place1_submatrix_mul {R Y : Type} [Fintype R] [Fintype Y] [DecidableEq Y]
    (e : (B → Y) ≃ R) (b : B) (N N' : Matrix Y Y ℂ) :
    (BlockCode.place1 b N).submatrix e.symm e.symm * (BlockCode.place1 b N').submatrix e.symm
      e.symm = (BlockCode.place1 b (N * N')).submatrix e.symm e.symm := by
  rw [submatrix_mul_equiv, BlockCode.place1_mul]

end OneBlock

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section Decoded

variable {Lb' Rb W Eb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb]

/-- The syndromes of the blocks `α` with the environments of their systems, regrouped as the
syndromes and the environments of the systems `α × W`. -/
def regS (α W Rb Eb : Type) : (α → Rb × (W → Eb)) ≃ (α → Rb) × (α × W → Eb) :=
  (BlockCode.pairEquiv α Rb (W → Eb)).trans
    (Equiv.prodCongr (Equiv.refl _) (cur (Equiv.refl (α × W)) Eb))

/-- The decoded register of the blocks `α` with environments, regrouped as the logical
register, the syndromes and the environments of the systems `α × W`. -/
def regL (α W Lb Rb Eb : Type) :
    (α → Lb × (Rb × (W → Eb))) ≃ (α → Lb) × ((α → Rb) × (α × W → Eb)) :=
  (BlockCode.pairEquiv α Lb (Rb × (W → Eb))).trans
    (Equiv.prodCongr (Equiv.refl _) (regS α W Rb Eb))

/-- The product over blocks of the \*-decoder with environments is the \*-decoder of the blocks
times the identity on the environments, regrouped. -/
theorem piKron_envExt_D {α : Type} [Fintype α] (Q : BlockCode (W → Lb') Lb Rb)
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

end Decoded

/-! ### Operators on the blocks of a location, in decoded coordinates of all the blocks -/

section DLift

variable {Lb' Rb W Eb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
  [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb] {α B : Type} [Fintype α]
  [DecidableEq α] [Fintype B] [DecidableEq B]

/-- The decoded register of the blocks `B` cut into that of the blocks `pos α`, regrouped, and
that of the other blocks. -/
noncomputable def dE (pos : α ↪ B) :
    (B → Lb) × (B → Rb × (W → Eb)) ≃ ((α → Lb) × ((α → Rb) × (α × W → Eb))) ×
      ({b // b ∉ univ.map pos} → Lb × (Rb × (W → Eb))) :=
  (BlockCode.pairEquiv B Lb (Rb × (W → Eb))).symm.trans
    ((cutE pos _).trans (Equiv.prodCongr (regL α W Lb Rb Eb) (Equiv.refl _)))

/-- **An operator on the decoded register of the blocks `α`**, with the syndromes and the
environments of their systems, **placed on the blocks `pos α`**: the identity on the logical
systems, the syndromes and the environments of the other blocks. -/
noncomputable abbrev dlift (pos : α ↪ B)
    (M : Matrix ((α → Lb) × ((α → Rb) × (α × W → Eb)))
      ((α → Lb) × ((α → Rb) × (α × W → Eb))) ℂ) :
    Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ :=
  klift (dE pos) M

omit [Fintype Lb] [Fintype Rb] [DecidableEq W] [Fintype Eb] [DecidableEq α] in
/-- **A logical operator times an operator on the syndromes and environments, placed**, is the
logical operator placed times the other one placed. -/
theorem dlift_kronecker (pos : α ↪ B) (U : Matrix (α → Lb) (α → Lb) ℂ)
    (A' : Matrix ((α → Rb) × (α × W → Eb)) ((α → Rb) × (α × W → Eb)) ℂ) :
    dlift pos (U ⊗ₖ A') =
      lift pos U ⊗ₖ lift pos (A'.submatrix (regS α W Rb Eb) (regS α W Rb Eb)) := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  rw [lift_eq_klift, lift_eq_klift]
  simp only [dlift, klift, submatrix_apply, kroneckerMap_apply]
  rw [← one_apply_equiv (BlockCode.pairEquiv {b // b ∉ univ.map pos} Lb (Rb × (W → Eb))),
    one_apply_prod]
  exact mul_mul_mul_comm _ _ _ _

/-- The filters of the code with environments on all the blocks `α`, regrouped. -/
theorem gFilt_envExt_univ (Q : BlockCode (W → Lb') Lb Rb) (e₀ : W → Eb) (τ : α → ℕ) :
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
theorem gFilt_map {Y : Type} [Fintype Y] [DecidableEq Y] (Q : BlockCode Y Lb Rb)
    (pos : α ↪ B) (τ : B → ℕ) :
    Q.gFilt (univ.map pos) τ = lift pos (Q.gFilt univ fun c => τ (pos c)) := by
  rw [BlockCode.gFilt, BlockCode.gFilt, piKron_eq_cutE pos, lift_eq_klift, klift]
  have h1 : (fun a => if pos a ∈ univ.map pos then Q.filt (τ (pos a)) else 1) =
      fun c => if c ∈ univ then Q.filt (τ (pos c)) else 1 := by
    funext a
    rw [ite_eq_left (mem_map_of_mem pos (mem_univ a)), ite_eq_left (mem_univ a)]
  have h2 : (piKron fun b : {b // b ∉ univ.map pos} =>
      if b.val ∈ univ.map pos then Q.filt (τ b) else 1) = 1 :=
    (congrArg piKron (funext fun b => ite_eq_right b.property)).trans piKron_one
  rw [h1, h2]

end DLift

section KitDecoded

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  (K : Kit A' A W Sc Rb) {Eb : Type} [Fintype Eb] [DecidableEq Eb] {B : Type}
  [Fintype B] [DecidableEq B]

/-- **An operator of a gadget alone, placed, in decoded coordinates of all the blocks** is its
decoded operator placed on the blocks of the location. -/
theorem gdec_conj {a : ℕ} (e₀ : W → Eb)
    (N : Matrix ((Fin a × W → Lb) × (Fin a × W → Eb)) ((Fin a × W → Lb) × (Fin a × W → Eb)) ℂ) :
    piKron (fun _ : Fin a => (K.code.envExt (W → Eb) e₀).D) *
        N.submatrix (regE (Equiv.refl (Fin a × W)) Lb Eb)
          (regE (Equiv.refl (Fin a × W)) Lb Eb) *
        (piKron fun _ : Fin a => (K.code.envExt (W → Eb) e₀).D)ᴴ =
      (K.gdec N).submatrix (regL (Fin a) W Lb' Rb Eb) (regL (Fin a) W Lb' Rb Eb) := by
  rw [piKron_envExt_D, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, gdec,
    submatrix_submatrix]
  rfl

/-- **An operator of a gadget alone, placed on the systems of the blocks `pos`, in decoded
coordinates of all the blocks**, is its decoded operator placed on the blocks `pos`. -/
theorem dconj_place_gad {a : ℕ} (e₀ : W → Eb) (pos : Fin a ↪ B)
    (N : Matrix ((Fin a × W → Lb) × (Fin a × W → Eb)) ((Fin a × W → Lb) × (Fin a × W → Eb)) ℂ) :
    dconj K.code (Equiv.refl (B × W)) e₀ (place (pos.prodMap (Function.Embedding.refl W)) N) =
      dlift pos (K.gdec N) := by
  rw [dconj_eq, place_prodMap_regE, piKron_lift_conj (K.code.envExt (W → Eb) e₀).D_unitary,
    gdec_conj, lift_eq_klift]
  rfl

/-- **The filters of the blocks of a gadget alone, placed**, are the filters of the blocks of
the location in decoded coordinates of all the blocks. -/
theorem dlift_one_kronecker_gFilt {a : ℕ} (e₀ : W → Eb) (pos : Fin a ↪ B) (τ : B → ℕ) :
    dlift pos ((1 : Matrix (Fin a → Lb') (Fin a → Lb') ℂ) ⊗ₖ
        (K.code.gFilt univ (fun c => τ (pos c)) ⊗ₖ
          (1 : Matrix (Fin a × W → Eb) (Fin a × W → Eb) ℂ))) =
      (1 : Matrix (B → Lb') (B → Lb') ℂ) ⊗ₖ (K.code.envExt (W → Eb) e₀).gFilt (univ.map pos) τ := by
  rw [dlift_kronecker, lift_one, ← gFilt_envExt_univ K.code e₀, gFilt_map]

end KitDecoded

end Kit

end HilbertMB
