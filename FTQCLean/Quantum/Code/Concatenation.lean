/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Encoder
import FTQCLean.Quantum.Code.Distance
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Concatenation of quantum codes

Let a first code encode into `ι₁` sites of basis type `α₁`, and let a second code encode one
system of basis type `α₁` into `ι₂` sites of basis type `α₂`. The concatenated code replaces
each site of the first code by a block of the second: it lives on the sites `ι₁ × ι₂`, the
site `(i, j)` being site `j` of block `i`, and its encoder is the encoder of the first code
followed by the encoder of the second code applied to every site. Distances multiply.

The two codes are named here by their role, the *top* code (whose sites are replaced) and the
*block* code (which replaces a site), because the words "inner" and "outer" are used in
opposite ways in the literature and in the book.

Source: Gottesman, Section 9.1: Definition 9.1 (p. 141), Proposition 9.1 (p. 143),
Definition 9.2 (p. 143).

## Main definitions

* `Matrix.blockPower V`: the encoder `V` applied to every site, `V^{⊗ ι₁}`, with the output
  blocks laid out on the sites `ι₁ × ι₂`.
* `Matrix.concatEncoder U V`: the encoder of the concatenated code, `V^{⊗ ι₁} U`.
* `QCode.concat Q V`: the concatenated code, the image of the top code `Q` under `V^{⊗ ι₁}`.
* `Matrix.concatPower V l`: the encoder of the `l`-fold concatenation of a code with itself,
  on the sites `Fin l → ι`.

## Main statements

* `Matrix.blockPower_isometry`, `Matrix.concatEncoder_isometry`: the concatenated encoder is
  an isometry.
* `Matrix.conjTranspose_blockPower_mul_mul`: the compression of a product of block operators
  by `V^{⊗ ι₁}` is the product of the compressions.
* `QCode.finrank_concat`: concatenation preserves the dimension of the top code.
* `QCode.DistGE.concat`: Proposition 9.1: the distance of the concatenated code is at least
  the product of the distances; `QCode.HasParams.concat` is the same with the dimension.
* `QCode.distGE_range_concatPower`: Definition 9.2: `l` levels of an `((n, q, d))_q` code give
  an `((n^l, q, ≥ d^l))_q` code.
-/

open Matrix

variable {ι₁ ι₂ α₁ α₂ κ : Type*}

namespace Matrix

section Product

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, DecidableEq (X i)]

/-- An operator `K ⊗ 1` placed on the sites of `S` is a linear combination of product
operators: the factor at a site of `S` is a matrix unit, the factor at a site outside `S` is
the identity. -/
theorem placeOn_eq_sum_piKron [DecidableEq ι] [∀ i, Fintype (X i)] (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    placeOn S K = ∑ a, ∑ b, K a b • piKron fun p ↦
      if h : p ∈ S then single (a ⟨p, h⟩) (b ⟨p, h⟩) (1 : ℂ) else 1 := by
  ext σ τ
  have hfac : ∀ (a b : ∀ i : {i // i ∈ S}, X i) (p : ι),
      (if h : p ∈ S then single (a ⟨p, h⟩) (b ⟨p, h⟩) (1 : ℂ) else 1) (σ p) (τ p) =
        if (if h : p ∈ S then a ⟨p, h⟩ = σ p ∧ b ⟨p, h⟩ = τ p else σ p = τ p) then 1
        else 0 := by
    intro a b p
    by_cases hp : p ∈ S <;> simp [hp, single, Matrix.one_apply]
  have hcond : ∀ a b : (∀ i : {i // i ∈ S}, X i),
      (∀ p, if h : p ∈ S then a ⟨p, h⟩ = σ p ∧ b ⟨p, h⟩ = τ p else σ p = τ p) ↔
        ((a = fun v : {i // i ∈ S} ↦ σ v) ∧ (b = fun v : {i // i ∈ S} ↦ τ v)) ∧
          ∀ v ∉ S, σ v = τ v := by
    intro a b
    refine ⟨fun h ↦ ⟨⟨funext fun v ↦ ?_, funext fun v ↦ ?_⟩, fun v hv ↦ ?_⟩, ?_⟩
    · have := h v
      simp only [v.property, dite_true] at this
      exact this.1
    · have := h v
      simp only [v.property, dite_true] at this
      exact this.2
    · simpa [hv] using h v
    · rintro ⟨⟨rfl, rfl⟩, h⟩ p
      by_cases hp : p ∈ S <;> simp [hp, h]
  simp only [placeOn_apply, Matrix.sum_apply, Matrix.smul_apply, piKron_apply, hfac,
    Finset.prod_ite_zero,
    Finset.prod_const_one, smul_eq_mul, Finset.mem_univ, true_implies, hcond, ite_and,
    mul_ite, mul_one, mul_zero]
  by_cases hst : ∀ v ∉ S, σ v = τ v <;> simp [hst, Finset.sum_ite_eq']

/-- A product operator whose factors outside `T` are multiples of the identity is supported
on `T`. -/
theorem isSupportedOn_piKron (K : ∀ i, Matrix (X i) (X i) ℂ) {T : Finset ι}
    (hK : ∀ i ∉ T, ∃ c : ℂ, K i = c • 1) : (piKron K).IsSupportedOn T := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hK v hv
    rw [piKron_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hc, one_apply_ne hne])
  · simp only [piKron_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ T
    · rw [h1 v hv, h2 v hv]
    · obtain ⟨c, hc⟩ := hK v hv
      rw [← h3 v hv, ← h4 v hv, hc]
      simp

end Product

/-- A product operator over the sites `κ × ι` is the product over the blocks of the product
operators of the blocks. -/
theorem piKron_prod {κ ι : Type*} [Fintype κ] [Fintype ι] {Y Z : κ × ι → Type*}
    (M : ∀ p, Matrix (Y p) (Z p) ℂ) :
    piKron M = (piKron fun k ↦ piKron fun i ↦ M (k, i)).submatrix (Register.blocks Y)
      (Register.blocks Z) := by
  ext x y
  simp [Fintype.prod_prod_type]

/-- Relabelling the sites of a register along a bijection `g` carries an operator supported
on `S` to an operator supported on the image of `S`. -/
theorem IsSupportedOn.submatrix_comp_equiv {ι ι' α : Type*}
    {A : Matrix (ι → α) (ι → α) ℂ} {S : Finset ι} (hA : A.IsSupportedOn S) (g : ι ≃ ι') :
    (A.submatrix (· ∘ g) (· ∘ g) : Matrix (ι' → α) (ι' → α) ℂ).IsSupportedOn
      (S.map g.toEmbedding) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Finset.mem_map_equiv] at hv
    refine hA.1 _ _ ⟨g.symm v, hv, fun h ↦ hne ?_⟩
    change (σ : ι' → α) (g (g.symm v)) = (τ : ι' → α) (g (g.symm v)) at h
    rwa [g.apply_symm_apply] at h
  · refine hA.2 _ _ _ _ (fun u hu ↦ h1 (g u) ?_) (fun u hu ↦ h2 (g u) ?_)
      (fun u hu ↦ h3 (g u) ?_) (fun u hu ↦ h4 (g u) ?_) <;> simpa [Finset.mem_map_equiv]

/-- Reindexing the rows of an isometry along a bijection gives an isometry. -/
theorem isometry_submatrix_equiv {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq k]
    {M : Matrix n k ℂ} (hM : Mᴴ * M = 1) (e : m ≃ n) :
    (M.submatrix e id)ᴴ * M.submatrix e id = 1 := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hM, submatrix_id_id]

end Matrix

/-- The size of a set of sites `ι₁ × ι₂` is the sum over the blocks `i` of the number of sites
`j` with `(i, j)` in the set. -/
theorem Finset.card_eq_sum_card_slice [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] (S : Finset (ι₁ × ι₂)) :
    S.card = ∑ i, (Finset.univ.filter fun j ↦ (i, j) ∈ S).card := by
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type (f := fun p ↦ if p ∈ S then 1 else 0), ← Finset.card_filter]
  simp

namespace QCode

/-- An operator `E` is detectable by the image of a code `Q` under an isometry `P` when its
compression `Pᴴ E P` is detectable by `Q`. -/
theorem mem_detectable_map_of {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {Q : QCode m} {P : Matrix n m ℂ} (hP : Pᴴ * P = 1) {E : Matrix n n ℂ}
    (hE : Pᴴ * E * P ∈ detectable Q) : E ∈ detectable (Q.map P.mulVecLin) := by
  obtain ⟨c, hc⟩ := hE
  refine ⟨c, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  rw [mulVecLin_apply, mulVecLin_apply, ← star_dotProduct_conjTranspose_mul_mul_mulVec,
    hc ψ hψ φ hφ, star_mulVec_dotProduct_mulVec_of_isometry hP]

/-- The distance of the range of an isometry is invariant under a relabelling `g` of the
sites. -/
theorem DistGE.range_submatrix_comp {ι ι' α k : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] [Fintype α] [DecidableEq α] [Fintype k] [DecidableEq k]
    {M : Matrix (ι → α) k ℂ} (hM : Mᴴ * M = 1) {d : ℕ}
    (h : DistGE (LinearMap.range M.mulVecLin) d) (g : ι ≃ ι') :
    DistGE (LinearMap.range (M.submatrix (· ∘ g) id).mulVecLin) d := by
  intro S hS E hE
  let e : (ι' → α) ≃ (ι → α) := g.symm.arrowCongr (Equiv.refl α)
  obtain ⟨c, hc⟩ := (mem_detectable_range_iff hM).mp
    (h _ (by rwa [Finset.card_map]) (hE.submatrix_comp_equiv g.symm))
  refine (mem_detectable_range_iff (isometry_submatrix_equiv hM e)).mpr ⟨c, ?_⟩
  have hE' : E = (E.submatrix (· ∘ g.symm) (· ∘ g.symm)).submatrix e e := by
    ext x y
    simp only [submatrix_apply]
    congr 1 <;> funext i
    · exact congrArg (x : ι' → α) (g.apply_symm_apply i).symm
    · exact congrArg (y : ι' → α) (g.apply_symm_apply i).symm
  rw [hE', conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hc,
    submatrix_id_id]

end QCode

namespace Matrix

/-- The matrix `V` applied to every site of the register of sites `ι₁` with basis type `α₁`:
the tensor power `V^{⊗ ι₁}`. Each site is expanded into a block of sites `ι₂` with basis type
`α₂`, and the result lives on the sites `ι₁ × ι₂`, where `(i, j)` is site `j` of block
`i`. -/
def blockPower [Fintype ι₁] (V : Matrix (ι₂ → α₂) α₁ ℂ) :
    Matrix (ι₁ × ι₂ → α₂) (ι₁ → α₁) ℂ :=
  (piKron fun _ : ι₁ ↦ V).submatrix (Register.blocks fun _ : ι₁ × ι₂ ↦ α₂) id

theorem blockPower_apply [Fintype ι₁] (V : Matrix (ι₂ → α₂) α₁ ℂ) (x : ι₁ × ι₂ → α₂)
    (y : ι₁ → α₁) : blockPower V x y = ∏ i, V (fun j ↦ x (i, j)) (y i) :=
  rfl

/-- The tensor power of an isometry is an isometry. -/
theorem blockPower_isometry [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α₂] [DecidableEq α₁] {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) :
    (blockPower (ι₁ := ι₁) V)ᴴ * blockPower (ι₁ := ι₁) V = 1 := by
  rw [blockPower, conjTranspose_submatrix, submatrix_mul_equiv, piKron_conjTranspose,
    piKron_mul]
  simp only [hV, piKron_one, submatrix_id_id]

/-- The compression of a product of block operators by the tensor power of `V` is the product
of the compressions: `(V^{⊗ ι₁})ᴴ (⨂ i, A i) V^{⊗ ι₁} = ⨂ i, Vᴴ A i V`. -/
theorem conjTranspose_blockPower_mul_mul [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] [Fintype α₂] (V : Matrix (ι₂ → α₂) α₁ ℂ)
    (A : ι₁ → Matrix (ι₂ → α₂) (ι₂ → α₂) ℂ) :
    (blockPower (ι₁ := ι₁) V)ᴴ * (piKron A).submatrix (Register.blocks fun _ ↦ α₂)
      (Register.blocks fun _ ↦ α₂) * blockPower (ι₁ := ι₁) V =
      piKron fun i ↦ Vᴴ * A i * V := by
  rw [blockPower, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    piKron_conjTranspose, piKron_mul, piKron_mul, submatrix_id_id]

/-- The encoder of the concatenated code: the encoder `U` of the top code followed by the
encoder `V` of the block code applied to every site (Gottesman, Definition 9.1, p. 141). The
logical basis type `α₁` of the block code must be the local basis type of the top code. -/
def concatEncoder [Fintype ι₁] [DecidableEq ι₁] [Fintype α₁] (U : Matrix (ι₁ → α₁) κ ℂ)
    (V : Matrix (ι₂ → α₂) α₁ ℂ) : Matrix (ι₁ × ι₂ → α₂) κ ℂ :=
  blockPower V * U

/-- The encoder of the concatenated code is an isometry. -/
theorem concatEncoder_isometry [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype α₁] [DecidableEq α₁] [Fintype α₂] [DecidableEq κ] {U : Matrix (ι₁ → α₁) κ ℂ}
    {V : Matrix (ι₂ → α₂) α₁ ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (concatEncoder U V)ᴴ * concatEncoder U V = 1 := by
  rw [concatEncoder, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ U,
    blockPower_isometry hV, Matrix.one_mul, hU]

end Matrix

namespace QCode

section Concat

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype α₁]
  [DecidableEq α₁] [Fintype α₂]

/-- The concatenation of the top code `Q`, on the sites `ι₁` of basis type `α₁`, with the
block code given by its encoder `V` from one system of basis type `α₁` into the sites `ι₂` of
basis type `α₂` (Gottesman, Definition 9.1, p. 141): the image of `Q` under `V^{⊗ ι₁}`, a code
on the sites `ι₁ × ι₂`.

**Book ambiguity:** Definition 9.1 calls the code whose sites are replaced the "inner" code
and the code that replaces them the "outer" code, the reverse of the common usage. The
arguments here are named by their role instead. -/
def concat (Q : QCode (ι₁ → α₁)) (V : Matrix (ι₂ → α₂) α₁ ℂ) : QCode (ι₁ × ι₂ → α₂) :=
  Q.map (blockPower V).mulVecLin

omit [Fintype ι₂] [DecidableEq ι₂] [DecidableEq α₁] [Fintype α₂] in
/-- The concatenated code is the range of the concatenated encoder. -/
theorem concat_range [Fintype κ] (U : Matrix (ι₁ → α₁) κ ℂ) (V : Matrix (ι₂ → α₂) α₁ ℂ) :
    concat (LinearMap.range U.mulVecLin) V = LinearMap.range (concatEncoder U V).mulVecLin := by
  rw [concat, concatEncoder, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- The concatenated encoder as an encoder of the concatenated code. -/
def _root_.Encoder.concat [Fintype κ] [DecidableEq κ] {Q : QCode (ι₁ → α₁)} (U : Encoder Q κ)
    {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) : Encoder (concat Q V) κ where
  toMatrix := concatEncoder U.toMatrix V
  isometry := concatEncoder_isometry U.isometry hV
  range_eq := by rw [← concat_range, U.range_eq]

/-- Concatenation with an isometric block encoder preserves the dimension of the top code. -/
theorem finrank_concat (Q : QCode (ι₁ → α₁)) {V : Matrix (ι₂ → α₂) α₁ ℂ} (hV : Vᴴ * V = 1) :
    Module.finrank ℂ (concat Q V) = Module.finrank ℂ Q :=
  (Submodule.equivMapOfInjective _ (mulVec_injective_of_isometry
    (blockPower_isometry (ι₁ := ι₁) hV)) Q).finrank_eq.symm

/-- **Distance of a concatenated code** (Gottesman, Proposition 9.1, p. 143): if the top code
has distance at least `d₁` and the block code, the range of the isometry `V`, has distance at
least `d₂`, then the concatenated code has distance at least `d₁ * d₂`. -/
theorem DistGE.concat [DecidableEq α₂] {Q : QCode (ι₁ → α₁)} {V : Matrix (ι₂ → α₂) α₁ ℂ}
    {d₁ d₂ : ℕ} (h₁ : DistGE Q d₁) (hV : Vᴴ * V = 1)
    (h₂ : DistGE (LinearMap.range V.mulVecLin) d₂) :
    DistGE (QCode.concat Q V) (d₁ * d₂) := by
  intro S hS E hE
  let B : Finset ι₁ :=
    Finset.univ.filter fun i ↦ d₂ ≤ (Finset.univ.filter fun j ↦ (i, j) ∈ S).card
  have hB : B.card < d₁ := by
    refine Nat.lt_of_mul_lt_mul_right (a := d₂) (lt_of_le_of_lt ?_ hS)
    rw [Finset.card_eq_sum_card_slice S, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    exact (Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ B))
  obtain ⟨K, rfl⟩ := isSupportedOn_iff_exists_placeOn.mp hE
  refine mem_detectable_map_of (blockPower_isometry hV) ?_
  rw [placeOn_eq_sum_piKron]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
  rw [piKron_prod, conjTranspose_blockPower_mul_mul]
  refine h₁ B hB (isSupportedOn_piKron _ fun i hi ↦ ?_)
  refine (mem_detectable_range_iff hV).mp (h₂ _ (by simpa [B] using hi)
    (isSupportedOn_piKron _ fun j hj ↦ ⟨1, ?_⟩))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  simp [hj]

/-- **Parameters of a concatenated code** (Gottesman, Proposition 9.1, p. 143): concatenating
an `((n₁, K, d₁))` top code with a block code of distance at least `d₂` gives an
`((n₁ n₂, K, d₁ d₂))` code. -/
theorem HasParams.concat [DecidableEq α₂] {Q : QCode (ι₁ → α₁)} {V : Matrix (ι₂ → α₂) α₁ ℂ}
    {K d₁ d₂ : ℕ} (h₁ : HasParams Q K d₁) (hV : Vᴴ * V = 1)
    (h₂ : DistGE (LinearMap.range V.mulVecLin) d₂) :
    HasParams (QCode.concat Q V) K (d₁ * d₂) :=
  ⟨(finrank_concat Q hV).trans h₁.finrank_eq, h₁.distGE.concat hV h₂⟩

end Concat

end QCode

/-- The sites of `l + 1` levels of concatenation as pairs: the sites of `l` levels and a
position at the finest level, which becomes the last coordinate. -/
def Register.snocSites (ι : Type*) (l : ℕ) : (Fin l → ι) × ι ≃ (Fin (l + 1) → ι) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ ι)

namespace Matrix

section Power

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The encoder of the `l`-fold concatenation of a code with itself
(Gottesman, Definition 9.2, p. 143). The code encodes one system of basis type `α` into the
sites `ι` of basis type `α`, with encoder `V`; its `l`-fold concatenation encodes one system
into the sites `Fin l → ι`, a site being addressed by its position at each level, the last
coordinate being the finest level. Level `0` is the trivial code on one site. -/
def concatPower (V : Matrix (ι → α) α ℂ) : (l : ℕ) → Matrix ((Fin l → ι) → α) α ℂ
  | 0 => Matrix.of fun x a ↦ if x Fin.elim0 = a then 1 else 0
  | l + 1 =>
    (concatEncoder (concatPower V l) V).submatrix
      (fun x p ↦ x (Fin.snoc p.1 p.2)) id

/-- The defining equation of the `l + 1`-fold concatenation: the `l`-fold concatenation
followed by the encoder `V` on every site, with the new level as the last coordinate. -/
theorem concatPower_succ (V : Matrix (ι → α) α ℂ) (l : ℕ) :
    concatPower V (l + 1) = (concatEncoder (concatPower V l) V).submatrix
      (fun x p ↦ x (Fin.snoc p.1 p.2)) id :=
  rfl

/-- Level `0` of concatenation is the identity encoder on the register of one site. -/
theorem concatPower_zero (V : Matrix (ι → α) α ℂ) :
    concatPower V 0 = (1 : Matrix α α ℂ).submatrix (Equiv.funUnique (Fin 0 → ι) α) id := by
  ext x a
  simp [concatPower, Matrix.one_apply, Subsingleton.elim Fin.elim0 default]

/-- The encoder of the `l`-fold concatenation is an isometry. -/
theorem concatPower_isometry {V : Matrix (ι → α) α ℂ} (hV : Vᴴ * V = 1) (l : ℕ) :
    (concatPower V l)ᴴ * concatPower V l = 1 := by
  induction l with
  | zero => rw [concatPower_zero]; exact isometry_submatrix_equiv (by simp) _
  | succ l ih =>
    exact isometry_submatrix_equiv (concatEncoder_isometry ih hV)
      ((Register.snocSites ι l).symm.arrowCongr (Equiv.refl α))

end Power

end Matrix

namespace QCode

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **Levels of concatenation** (Gottesman, Definition 9.2, p. 143): if the code with encoder
`V`, one system of basis type `α` into the sites `ι`, has distance at least `d`, then its
`l`-fold concatenation has distance at least `d ^ l`; it is an `((n^l, q, ≥ d^l))_q` code. -/
theorem distGE_range_concatPower {V : Matrix (ι → α) α ℂ} (hV : Vᴴ * V = 1) {d : ℕ}
    (h : DistGE (LinearMap.range V.mulVecLin) d) (l : ℕ) :
    DistGE (LinearMap.range (concatPower V l).mulVecLin) (d ^ l) := by
  induction l with
  | zero => rw [pow_zero]; exact distGE_one _
  | succ l ih =>
    rw [pow_succ, concatPower_succ]
    have hc : DistGE (LinearMap.range (concatEncoder (concatPower V l) V).mulVecLin)
        (d ^ l * d) := by
      rw [← concat_range]
      exact ih.concat hV h
    exact hc.range_submatrix_comp (concatEncoder_isometry (concatPower_isometry hV l) hV)
      (Register.snocSites ι l)

end QCode
