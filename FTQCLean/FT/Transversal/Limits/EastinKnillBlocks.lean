/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Transversal.Limits.EastinKnill

/-!
# Eastin–Knill for gadgets on several blocks

Theorem 11.7 of Gottesman's book (p. 190) is stated for the logical gates that have transversal
gadgets, and the first paragraph of its proof reduces gadgets on several blocks to gadgets on one
block: an `m`-block transversal gadget for `Q` is a single-block transversal gadget for the code
`Q^{⊗m}`, read as a code on `n` registers, the register `i` consisting of the registers `i` of
all blocks, and this code again has distance at least `2`.

Here the blocks are indexed by a finite type `β`. The `β`-fold block code `blockCode Q β` lives
on the register whose site `i` is the grouped register `β → X i`; it is spanned by the products
`y ↦ ∏ b, ψ b (fun i ↦ y i b)` of codewords `ψ b ∈ Q`. It detects every operator on one grouped
register: such an operator is a linear combination of products `⊗_b E_b` with `E_b` on site `i`
of block `b`, and each product acts on the block code as `∏_b c_b` (`blockOp_mem_detectable`).
After this the single-block theorem applies.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 11.7 and
the first paragraph of its proof; B. Eastin, E. Knill, *Restrictions on transversal encoded
quantum gate sets*, PRL 102 (2009) 110502, arXiv:0811.4262, Corollary 1.

## Main definitions

* `EastinKnill.blockVec ψ`: the product vector of a family of vectors, one per block.
* `EastinKnill.blockOp F`: the product operator of a family of operators, one per block.
* `EastinKnill.blockCode Q β`: the `β`-fold block code, a code on the grouped registers.

## Main statements

* `EastinKnill.blockCode_distGE_two`: if `Q` has distance at least `2`, so has the block code
  as a code on the grouped registers (first paragraph of the proof of Theorem 11.7).
* `EastinKnill.finite_logicalQuotient_blockCode`: Theorem 11.7 for gadgets on several blocks
  (discreteness): the transversal gates on the blocks modulo those acting as a phase form a
  finite group.
* `EastinKnill.not_dense_logicalAction_blockCode`: Theorem 11.7 for gadgets on several blocks
  (non-universality): for a code of dimension at least `2` and at least one block, the
  transversal logical gates on the blocks are not dense in the logical unitary group.
-/


open Matrix

namespace EastinKnill

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
variable {β : Type*} [Fintype β] [DecidableEq β]

/-- The configuration of block `b` read off a configuration of the grouped registers. -/
def blockConfig (y : ∀ i, β → X i) (b : β) : ∀ i, X i := fun i ↦ y i b

/-- The product vector `⊗_b ψ_b` of a family of vectors, one per block, as a vector on the
grouped registers. -/
def blockVec (ψ : β → (∀ i, X i) → ℂ) : (∀ i, β → X i) → ℂ :=
  fun y ↦ ∏ b, ψ b (blockConfig y b)

/-- The product operator `⊗_b F_b` of a family of operators, one per block, as an operator on
the grouped registers. -/
def blockOp (F : β → Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Matrix (∀ i, β → X i) (∀ i, β → X i) ℂ :=
  fun y y' ↦ ∏ b, F b (blockConfig y b) (blockConfig y' b)

/-- The `β`-fold block code `Q^{⊗β}` of `Q`: the span of the product vectors of codewords, as a
code on the register whose site `i` is the grouped register `β → X i` (proof of Theorem 11.7). -/
def blockCode (Q : QCode (∀ i, X i)) (β : Type*) [Fintype β] [DecidableEq β] :
    QCode (∀ i, β → X i) :=
  Submodule.span ℂ {v | ∃ ψ : β → (∀ i, X i) → ℂ, (∀ b, ψ b ∈ Q) ∧ v = blockVec ψ}

omit [Fintype ι] [DecidableEq ι] [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
/-- A product of codewords lies in the block code. -/
theorem blockVec_mem_blockCode {Q : QCode (∀ i, X i)} {ψ : β → (∀ i, X i) → ℂ}
    (hψ : ∀ b, ψ b ∈ Q) : blockVec ψ ∈ blockCode Q β :=
  Submodule.subset_span ⟨ψ, hψ, rfl⟩

/-- The grouped registers of the blocks are the blocks of the grouped registers. -/
private def partsEquiv : (∀ i, β → X i) ≃ (β → ∀ i, X i) where
  toFun y b := blockConfig y b
  invFun u i b := u b i
  left_inv _ := rfl
  right_inv _ := rfl

omit [(i : ι) → DecidableEq (X i)] in
/-- A double sum over the grouped registers of a product over the blocks factorizes. -/
private theorem sum_sum_prod_blockConfig (g : β → (∀ i, X i) → (∀ i, X i) → ℂ) :
    ∑ y : ∀ i, β → X i, ∑ y' : ∀ i, β → X i, ∏ b, g b (blockConfig y b) (blockConfig y' b) =
      ∏ b, ∑ z : ∀ i, X i, ∑ z' : ∀ i, X i, g b z z' := by
  calc ∑ y : ∀ i, β → X i, ∑ y' : ∀ i, β → X i, ∏ b, g b (blockConfig y b) (blockConfig y' b)
      = ∑ u : β → ∀ i, X i, ∑ u' : β → ∀ i, X i, ∏ b, g b (u b) (u' b) := by
        refine Fintype.sum_equiv (partsEquiv (X := X) (β := β)) _ _ fun y ↦ ?_
        exact Fintype.sum_equiv (partsEquiv (X := X) (β := β)) _ _ fun _ ↦ rfl
    _ = ∑ w : β → (∀ i, X i) × (∀ i, X i), ∏ b, g b (w b).1 (w b).2 := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv
          (Equiv.arrowProdEquivProdArrow β (fun _ ↦ ∀ i, X i) (fun _ ↦ ∀ i, X i)).symm _ _
          fun _ ↦ rfl
    _ = ∏ b, ∑ p : (∀ i, X i) × (∀ i, X i), g b p.1 p.2 :=
        (Fintype.prod_sum (fun b (p : (∀ i, X i) × (∀ i, X i)) ↦ g b p.1 p.2)).symm
    _ = ∏ b, ∑ z : ∀ i, X i, ∑ z' : ∀ i, X i, g b z z' :=
        Finset.prod_congr rfl fun b _ ↦ Fintype.sum_prod_type' _

omit [(i : ι) → DecidableEq (X i)] in
/-- The matrix element of a product operator between product vectors is the product of the
matrix elements. -/
theorem star_blockVec_dotProduct_blockOp_mulVec (ψ φ : β → (∀ i, X i) → ℂ)
    (F : β → Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    star (blockVec ψ) ⬝ᵥ (blockOp F *ᵥ blockVec φ) = ∏ b, star (ψ b) ⬝ᵥ (F b *ᵥ φ b) := by
  have hl : star (blockVec ψ) ⬝ᵥ (blockOp F *ᵥ blockVec φ) =
      ∑ y : ∀ i, β → X i, ∑ y' : ∀ i, β → X i, ∏ b,
        (star (ψ b (blockConfig y b)) * F b (blockConfig y b) (blockConfig y' b) *
          φ b (blockConfig y' b)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, blockVec, blockOp, star_prod,
      Finset.prod_mul_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
    ring
  rw [hl, sum_sum_prod_blockConfig (fun b z z' ↦ star (ψ b z) * F b z z' * φ b z')]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ ?_
  ring

omit [DecidableEq ι] [(i : ι) → Fintype (X i)] [DecidableEq β] in
/-- The product of identities is the identity. -/
theorem blockOp_one : blockOp (fun _ : β ↦ (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ)) = 1 := by
  ext y y'
  by_cases h : y = y'
  · subst h; simp [blockOp]
  · rw [one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hi
    refine Finset.prod_eq_zero (Finset.mem_univ b) (one_apply_ne fun h' ↦ hb ?_)
    exact congrFun h' i

omit [(i : ι) → DecidableEq (X i)] in
/-- The inner product of product vectors is the product of the inner products. -/
theorem star_blockVec_dotProduct_blockVec (ψ φ : β → (∀ i, X i) → ℂ) :
    star (blockVec ψ) ⬝ᵥ blockVec φ = ∏ b, star (ψ b) ⬝ᵥ φ b := by
  classical
  have := star_blockVec_dotProduct_blockOp_mulVec ψ φ (fun _ ↦ 1)
  simpa [blockOp_one] using this

/-- A detectability identity on a spanning set extends to the span. -/
private theorem detect_span {n : Type*} [Fintype n] {S : Set (n → ℂ)} {E : Matrix n n ℂ}
    {c : ℂ} (h : ∀ ψ ∈ S, ∀ φ ∈ S, star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ)) :
    ∀ ψ ∈ Submodule.span ℂ S, ∀ φ ∈ Submodule.span ℂ S,
      star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
  have hright : ∀ ψ ∈ S, ∀ φ ∈ Submodule.span ℂ S,
      star ψ ⬝ᵥ (E *ᵥ φ) = c * (star ψ ⬝ᵥ φ) := by
    intro ψ hψ φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ hφ => exact h ψ hψ φ hφ
    | zero => simp
    | add φ φ' _ _ h1 h2 => rw [mulVec_add, dotProduct_add, dotProduct_add, h1, h2, mul_add]
    | smul a φ _ h1 =>
      rw [mulVec_smul, dotProduct_smul, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul]
      ring
  intro ψ hψ φ hφ
  induction hψ using Submodule.span_induction with
  | mem ψ hψ => exact hright ψ hψ φ hφ
  | zero => simp
  | add ψ ψ' _ _ h1 h2 => rw [star_add, add_dotProduct, add_dotProduct, h1, h2, mul_add]
  | smul a ψ _ h1 =>
    rw [star_smul, smul_dotProduct, smul_dotProduct, h1, smul_eq_mul, smul_eq_mul]
    ring

omit [(i : ι) → DecidableEq (X i)] in
/-- A product of operators each detectable by `Q` is detectable by the block code: on product
codewords it acts as the product of the constants. -/
theorem blockOp_mem_detectable {Q : QCode (∀ i, X i)} {F : β → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hF : ∀ b, F b ∈ QCode.detectable Q) : blockOp F ∈ QCode.detectable (blockCode Q β) := by
  choose c hc using hF
  refine ⟨∏ b, c b, detect_span ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨φ, hφ, rfl⟩
  rw [star_blockVec_dotProduct_blockOp_mulVec, star_blockVec_dotProduct_blockVec,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ ↦ hc b _ (hψ b) _ (hφ b)

omit [(i : ι) → Fintype (X i)] [DecidableEq β] in
/-- The matrix unit `|a⟩⟨a'|` on the grouped register `i`, as a product over the blocks of the
matrix units `|a b⟩⟨a' b|` on subsystem `i` of block `b`. -/
private theorem blockOp_onSite_single_apply (i : ι) (a a' : β → X i)
    (y y' : ∀ j, β → X j) :
    blockOp (fun b ↦ onSite (X := X) i (single (a b) (a' b) (1 : ℂ))) y y' =
      if y i = a ∧ y' i = a' ∧ ∀ j, j ≠ i → y j = y' j then 1 else 0 := by
  simp only [blockOp, onSite, piKron_update_apply, blockConfig]
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [h1, h2, single_apply_same, one_mul]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    change (1 : Matrix (X j) (X j) ℂ) (y j b) (y' j b) = 1
    rw [h3 j (by simpa using hj), one_apply_eq]
  · simp only [not_and_or, not_forall] at h
    rcases h with h | h | ⟨j, hj, hne⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ b)
        (by rw [single_apply_of_row_ne (Ne.symm hb), zero_mul])
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ b)
        (by rw [single_apply_of_col_ne _ _ (Ne.symm hb), zero_mul])
    · obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
      refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j) (by simpa using hj) ?_)
      change (1 : Matrix (X j) (X j) ℂ) (y j b) (y' j b) = 0
      exact one_apply_ne hb

/-- An operator on one grouped register is a linear combination of products over the blocks of
operators on one subsystem. -/
private theorem eq_sum_blockOp_of_isSupportedOn {i : ι}
    {E : Matrix (∀ j, β → X j) (∀ j, β → X j) ℂ} (hE : Matrix.IsSupportedOn E {i})
    (y₀ : ∀ j, β → X j) :
    E = ∑ a : β → X i, ∑ a' : β → X i,
      E (Function.update y₀ i a) (Function.update y₀ i a') •
        blockOp (fun b ↦ onSite (X := X) i (single (a b) (a' b) (1 : ℂ))) := by
  ext y y'
  simp only [Matrix.sum_apply, Matrix.smul_apply, blockOp_onSite_single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  by_cases hoff : ∀ j, j ≠ i → y j = y' j
  · rw [Finset.sum_eq_single (y i) (fun a _ ha ↦ Finset.sum_eq_zero fun a' _ ↦
      ite_eq_right fun h ↦ ha h.1.symm) (by simp)]
    rw [Finset.sum_eq_single (y' i) (fun a' _ ha ↦ ite_eq_right fun h ↦ ha h.2.1.symm) (by simp)]
    rw [ite_eq_left ⟨rfl, rfl, hoff⟩]
    refine hE.2 _ _ _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ hoff v (by simpa using hv))
      (fun v hv ↦ ?_)
    · rw [Finset.mem_singleton.mp hv, Function.update_self]
    · rw [Finset.mem_singleton.mp hv, Function.update_self]
    · have hv' : v ≠ i := by simpa using hv
      rw [Function.update_of_ne hv', Function.update_of_ne hv']
  · push Not at hoff
    obtain ⟨j, hj, hne⟩ := hoff
    rw [hE.1 y y' ⟨j, by simpa using hj, hne⟩]
    exact (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun a' _ ↦
      ite_eq_right fun h ↦ hne (h.2.2 j hj)).symm

/-- An operator on one grouped register is detectable by the block code of a code of distance
at least `2`. -/
theorem mem_detectable_blockCode_of_isSupportedOn {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2)
    {i : ι} {E : Matrix (∀ j, β → X j) (∀ j, β → X j) ℂ} (hE : Matrix.IsSupportedOn E {i}) :
    E ∈ QCode.detectable (blockCode Q β) := by
  rcases isEmpty_or_nonempty (∀ j, β → X j) with h | ⟨⟨y₀⟩⟩
  · rw [show E = 0 from ext fun y ↦ (IsEmpty.false y).elim]
    exact zero_mem _
  rw [eq_sum_blockOp_of_isSupportedOn hE y₀]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun a' _ ↦
    Submodule.smul_mem _ _ (blockOp_mem_detectable fun b ↦ ?_)
  exact hDist {i} (by simp) (onSite_isSupportedOn i _)

/-- **The block code has distance at least `2` on the grouped registers.** If `Q` detects every
error on one subsystem, its `β`-fold block code detects every error on one grouped register
(first paragraph of the proof of Theorem 11.7). -/
theorem blockCode_distGE_two {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2) :
    (blockCode Q β).DistGE 2 := by
  intro S hS E hE
  have hE' : Matrix.IsSupportedOn E S := hE
  rcases Nat.lt_succ_iff.mp hS |>.lt_or_eq with h0 | h1
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
    obtain ⟨c, rfl⟩ := hE'.exists_eq_smul_one_of_empty
    exact Submodule.smul_mem _ c (QCode.one_mem_detectable _)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    exact mem_detectable_blockCode_of_isSupportedOn hDist hE'

/-- **Theorem 11.7, gadgets on several blocks (discreteness).** For a code `Q` of distance at
least `2` and any finite set `β` of blocks, the group of product unitaries `⊗_i V_i`, with
`V_i` acting on the grouped register `(X i)^β`, that preserve the block code is finite modulo
those acting on it as a global phase (Eastin–Knill, arXiv:0811.4262, Corollary 1). -/
theorem finite_logicalQuotient_blockCode {Q : QCode (∀ i, X i)} (hDist : Q.DistGE 2) :
    Finite (TransversalGroup (blockCode Q β) ⧸ ScalarKernel (blockCode Q β)) :=
  finite_logicalQuotient (blockCode_distGE_two hDist)

/-- Embedding `Q` into its block code by tensoring with a fixed codeword on the other
blocks. -/
private def blockEmbed (b₀ : β) (φ₀ : (∀ i, X i) → ℂ) :
    ((∀ i, X i) → ℂ) →ₗ[ℂ] ((∀ i, β → X i) → ℂ) where
  toFun ψ := blockVec (Function.update (fun _ ↦ φ₀) b₀ ψ)
  map_add' ψ ψ' := by
    funext y
    simp only [blockVec, Pi.add_apply]
    rw [Fintype.prod_eq_mul_prod_compl b₀, Fintype.prod_eq_mul_prod_compl b₀,
      Fintype.prod_eq_mul_prod_compl b₀]
    simp only [Function.update_self, Pi.add_apply, add_mul]
    congr 1 <;> congr 1 <;> refine Finset.prod_congr rfl fun b hb ↦ ?_ <;>
      rw [Function.update_of_ne (by simpa using hb), Function.update_of_ne (by simpa using hb)]
  map_smul' a ψ := by
    funext y
    simp only [blockVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Fintype.prod_eq_mul_prod_compl b₀, Fintype.prod_eq_mul_prod_compl b₀]
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [Function.update_of_ne (by simpa using hb), Function.update_of_ne (by simpa using hb)]

omit [Fintype ι] [DecidableEq ι] [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
/-- The embedding of `Q` into its block code along a nonzero vector is injective. -/
private theorem blockEmbed_injective (b₀ : β) {φ₀ : (∀ i, X i) → ℂ} (hφ₀ : φ₀ ≠ 0) :
    Function.Injective (blockEmbed (X := X) b₀ φ₀) := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hφ₀
  intro ψ ψ' h
  funext x
  let y : ∀ i, β → X i := fun i b ↦ if b = b₀ then x i else z i
  have hy := congrFun h y
  simp only [blockEmbed, LinearMap.coe_mk, AddHom.coe_mk, blockVec] at hy
  rw [Fintype.prod_eq_mul_prod_compl b₀, Fintype.prod_eq_mul_prod_compl b₀] at hy
  have hc : ∀ b ∈ ({b₀}ᶜ : Finset β), blockConfig y b = z := fun b hb ↦ by
    funext i; simp [blockConfig, y, show b ≠ b₀ by simpa using hb]
  have hb₀ : blockConfig y b₀ = x := by funext i; simp [blockConfig, y]
  simp only [Function.update_self, hb₀] at hy
  have hprod : ∀ f : (∀ i, X i) → ℂ, ∏ b ∈ ({b₀}ᶜ : Finset β),
      Function.update (fun _ ↦ φ₀) b₀ f b (blockConfig y b) = ∏ _b ∈ ({b₀}ᶜ : Finset β), φ₀ z :=
    fun f ↦ Finset.prod_congr rfl fun b hb ↦ by
      rw [Function.update_of_ne (by simpa using hb), hc b hb]
  rw [hprod, hprod] at hy
  have hne : ∏ _b ∈ ({b₀}ᶜ : Finset β), φ₀ z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hz
  exact mul_right_cancel₀ hne hy

omit [Fintype ι] [DecidableEq ι] [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
/-- With at least one block, the block code is at least as large as the code. -/
theorem finrank_le_finrank_blockCode [Finite ι] [∀ i, Finite (X i)] [Nonempty β]
    (Q : QCode (∀ i, X i)) :
    Module.finrank ℂ Q ≤ Module.finrank ℂ (blockCode Q β) := by
  obtain ⟨b₀⟩ := ‹Nonempty β›
  by_cases hQ : Q = ⊥
  · subst hQ; simp
  obtain ⟨φ₀, hφ₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  let f : Q →ₗ[ℂ] blockCode Q β :=
    ((blockEmbed b₀ φ₀).comp Q.subtype).codRestrict _ fun ψ ↦
      blockVec_mem_blockCode fun b ↦ by
        by_cases hb : b = b₀
        · subst hb; simp
        · simp [Function.update_of_ne hb, hφ₀]
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun ψ ψ' h ↦ ?_
  have h' := congrArg Subtype.val h
  exact Subtype.ext (blockEmbed_injective b₀ hne h')

/-- **Theorem 11.7, gadgets on several blocks (not dense).** For a code `Q` of dimension at
least `2` and distance at least `2`, and a nonempty finite set `β` of blocks, the transversal
gates on the blocks, even up to arbitrary global phases, are not dense in the logical unitary
group of the block code, for every encoder `V` of the block code (Eastin–Knill, arXiv:0811.4262,
Corollary 1). -/
theorem not_dense_logicalAction_blockCode [Nonempty β] {Q : QCode (∀ i, X i)} {κ : Type*}
    [Fintype κ] [DecidableEq κ] (V : Encoder (blockCode Q β) κ)
    (hdim : 2 ≤ Module.finrank ℂ Q) (hDist : Q.DistGE 2) :
    ¬ Dense (transversalLogicalSet V) :=
  not_dense_logicalAction V (hdim.trans (finrank_le_finrank_blockCode Q))
    (blockCode_distGE_two hDist)

end EastinKnill
