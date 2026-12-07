/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Distance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Degenerate codes and bounds for general quantum codes

A code that corrects a set of errors is *degenerate* for it when some nonzero error in the
span of the set annihilates the code, so that distinct errors act in the same way on
codewords. For a nondegenerate code the images of the code under a basis of the errors are
linearly independent subspaces, which gives the quantum Hamming bound.

Source: Gottesman, Definition 2.2 (p. 37), Definition 2.5 (p. 38), Theorem 7.2 (p. 111).

## Main definitions

* `QCode.IsDegenerate Q 𝓔`: some nonzero element of the span of `𝓔` annihilates `Q`.
* `QCode.IsDegenerateFor Q t`: `Q` is degenerate for the `t`-site errors (Definition 2.5).

## Main statements

* `QCode.isDegenerate_iff_rank_lt`: for a linearly independent family of errors, degeneracy
  means that the matrix `C` of the error-correction conditions has rank less than the number
  of errors (the form of Definition 2.2).
* `QCode.Corrects.finrank_mul_finrank_span_le`: the Hamming bound for an arbitrary error set:
  `K * dim (span 𝓔) ≤ dim` of the space the errors map into.
* `finrank_siteErrors`: the number of independent errors of weight at most `t`.
* `QCode.hamming_bound`: Theorem 7.2.
-/

open Matrix

namespace QCode

section Degenerate

variable {m n : Type*} [Fintype n]

/-- The code `Q` is degenerate for the set `𝓔` of errors: some nonzero error in the span of
`𝓔` annihilates every codeword. For a code that corrects `𝓔` and a linearly independent
`𝓔`, this is the condition that the matrix `C` of the error-correction conditions has rank
less than the number of errors (Gottesman, Definition 2.2, p. 37; see
`QCode.isDegenerate_iff_rank_lt`). The definition depends only on the span of `𝓔`, which is
what the second sentence of Definition 2.2 asks for.

For the zero code the matrix `C` is not determined; with this definition the zero code is
degenerate for every error set with a nonzero element. -/
def IsDegenerate (Q : QCode n) (𝓔 : Set (Matrix m n ℂ)) : Prop :=
  ∃ E ∈ Submodule.span ℂ 𝓔, E ≠ 0 ∧ ∀ ψ ∈ Q, E *ᵥ ψ = 0

@[simp]
theorem isDegenerate_span_iff {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)} :
    IsDegenerate Q (Submodule.span ℂ 𝓔 : Set (Matrix m n ℂ)) ↔ IsDegenerate Q 𝓔 := by
  rw [IsDegenerate, IsDegenerate, Submodule.span_eq]

variable [Fintype m]

section Constants

variable {κ : Type*} [Fintype κ] {Q : QCode n} {E : κ → Matrix m n ℂ} {C : Matrix κ κ ℂ}

/-- The inner product of `E a ψ` with `(∑ b, x b • E b) φ` is `(C x) a ⟨ψ, φ⟩` when `C` is the
matrix of constants of the error-correction conditions for the errors `E`. -/
theorem star_mulVec_dotProduct_sum_mulVec
    (hC : ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ))
    (x : κ → ℂ) (a : κ) {ψ φ : n → ℂ} (hψ : ψ ∈ Q) (hφ : φ ∈ Q) :
    star (E a *ᵥ ψ) ⬝ᵥ ((∑ b, x b • E b) *ᵥ φ) = (C *ᵥ x) a * (star ψ ⬝ᵥ φ) := by
  rw [sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, hC a _ ψ hψ φ hφ, smul_eq_mul]
  change _ = (∑ b, C a b * x b) * _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- A combination `∑ b, x b • E b` of the errors annihilates the code when `C x = 0`, where `C`
is the matrix of constants of the error-correction conditions. -/
theorem sum_smul_mulVec_eq_zero
    (hC : ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ))
    {x : κ → ℂ} (hx : C *ᵥ x = 0) {ψ : n → ℂ} (hψ : ψ ∈ Q) :
    (∑ b, x b • E b) *ᵥ ψ = 0 := by
  rw [← star_dotProduct_self_eq_zero]
  conv_lhs => enter [1]; rw [sum_mulVec]
  simp only [smul_mulVec, star_sum, star_smul, sum_dotProduct, smul_dotProduct,
    star_mulVec_dotProduct_sum_mulVec hC x _ hψ hψ, hx, Pi.zero_apply, zero_mul, smul_zero,
    Finset.sum_const_zero]

omit [Fintype n] [Fintype m] in
/-- A combination of the errors with coefficients `z` lies in the span of the errors. -/
theorem sum_smul_mem_span (z : κ → ℂ) :
    ∑ b, z b • E b ∈ Submodule.span ℂ (Set.range E) :=
  Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- For a code that corrects a linearly independent family `E` of errors and is not degenerate
for it, the images `E a ψ_a` of codewords are linearly independent in the following sense: if
`∑ a, E a ψ_a = 0` with every `ψ_a` in the code, then every `ψ_a` vanishes. -/
theorem eq_zero_of_sum_mulVec_eq_zero (hE : LinearIndependent ℂ E)
    (hC : ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ))
    (hnd : ¬ IsDegenerate Q (Set.range E)) {ψ : κ → n → ℂ} (hψ : ∀ a, ψ a ∈ Q)
    (h0 : ∑ a, E a *ᵥ ψ a = 0) (a : κ) : ψ a = 0 := by
  have key : ∀ φ ∈ Q, ∀ a, star φ ⬝ᵥ ψ a = 0 := by
    intro φ hφ
    have hz : C *ᵥ (fun a ↦ star φ ⬝ᵥ ψ a) = 0 := by
      funext c
      have := congrArg (star (E c *ᵥ φ) ⬝ᵥ ·) h0
      simp only [dotProduct_sum, hC c _ φ hφ _ (hψ _), dotProduct_zero] at this
      simpa [mulVec, dotProduct] using this
    by_contra hne
    refine hnd ⟨_, sum_smul_mem_span _, fun h ↦ ?_, fun χ hχ ↦ sum_smul_mulVec_eq_zero hC hz hχ⟩
    exact hne (Fintype.linearIndependent_iff.mp hE _ h)
  exact star_dotProduct_self_eq_zero.mp (key _ (hψ a) a)

end Constants

/-- Degeneracy in the form of Definition 2.2 (Gottesman, p. 37): for a nonzero code `Q` that
corrects a linearly independent finite family `E` of errors, with matrix `C` of constants in
the error-correction conditions, the code is degenerate exactly when the rank of `C` is less
than the number of errors.

**Book ambiguity:** Definition 2.2 treats a linearly dependent error set through "a minimal
spanning set"; that the answer does not depend on the choice is not argued. Here it is
immediate, because `QCode.IsDegenerate` depends only on the span. -/
theorem isDegenerate_iff_rank_lt {κ : Type*} [Fintype κ] {Q : QCode n}
    (hQ : Q ≠ ⊥) {E : κ → Matrix m n ℂ} (hE : LinearIndependent ℂ E) {C : Matrix κ κ ℂ}
    (hC : ∀ a b, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = C a b * (star ψ ⬝ᵥ φ)) :
    IsDegenerate Q (Set.range E) ↔ C.rank < Fintype.card κ := by
  have hdeg : IsDegenerate Q (Set.range E) ↔ ∃ x : κ → ℂ, x ≠ 0 ∧ C *ᵥ x = 0 := by
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
    constructor
    · rintro ⟨F, hF, hF0, hFQ⟩
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hF
      refine ⟨x, fun hx ↦ hF0 (by simp [hx]), funext fun a ↦ ?_⟩
      have := star_mulVec_dotProduct_sum_mulVec hC x a hψ hψ
      rw [hFQ ψ hψ, dotProduct_zero, eq_comm, mul_eq_zero] at this
      exact this.resolve_right (star_dotProduct_self_eq_zero.not.mpr hψ0)
    · rintro ⟨x, hx0, hx⟩
      refine ⟨_, sum_smul_mem_span x,
        fun h ↦ hx0 (funext (Fintype.linearIndependent_iff.mp hE x h)),
        fun χ hχ ↦ sum_smul_mulVec_eq_zero hC hx hχ⟩
  have h := C.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at h
  rw [hdeg, Matrix.rank, ← h, lt_add_iff_pos_right, Module.finrank_pos_iff_exists_ne_zero]
  simp [and_comm]

/-- **Hamming bound for an arbitrary error set** (Gottesman, proof of Theorem 7.2, p. 111):
if the code `Q` corrects the set `𝓔` of errors and is not degenerate for it, then the
dimension of `Q` times the dimension of the span of `𝓔` is at most the dimension of the
space the errors map into. -/
theorem Corrects.finrank_mul_finrank_span_le {Q : QCode n} {𝓔 : Set (Matrix m n ℂ)}
    (h : Corrects Q 𝓔) (hnd : ¬ IsDegenerate Q 𝓔) :
    Module.finrank ℂ Q * Module.finrank ℂ (Submodule.span ℂ 𝓔) ≤ Fintype.card m := by
  set V := Submodule.span ℂ 𝓔
  let F := Module.finBasis ℂ V
  let b := Module.finBasis ℂ Q
  let E : Fin (Module.finrank ℂ V) → Matrix m n ℂ := fun a ↦ F a
  have hspan : Submodule.span ℂ (Set.range E) = V := by
    rw [show E = V.subtype ∘ F from rfl, Set.range_comp, Submodule.span_image, F.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hE : LinearIndependent ℂ E := F.linearIndependent.map' V.subtype V.ker_subtype
  have hcorr : Corrects Q (Set.range E) := by
    rw [← corrects_span_iff, hspan, corrects_span_iff]
    exact h
  have hnd' : ¬ IsDegenerate Q (Set.range E) := by
    rwa [← isDegenerate_span_iff, hspan, isDegenerate_span_iff]
  have hC : ∀ a b, ∃ c : ℂ, ∀ ψ ∈ Q, ∀ φ ∈ Q,
      star (E a *ᵥ ψ) ⬝ᵥ (E b *ᵥ φ) = c * (star ψ ⬝ᵥ φ) :=
    fun a b ↦ corrects_iff_forall_exists.mp hcorr _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  choose C hC using hC
  have hf : LinearIndependent ℂ
      (fun p : Fin (Module.finrank ℂ V) × Fin (Module.finrank ℂ Q) ↦ E p.1 *ᵥ (b p.2 : n → ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hψ : ∀ a, ∑ j, g (a, j) • (b j : n → ℂ) = 0 := by
      refine eq_zero_of_sum_mulVec_eq_zero hE hC hnd' (fun a ↦ ?_) ?_
      · exact Q.sum_mem fun j _ ↦ Q.smul_mem _ (b j).2
      · rw [← hg, Fintype.sum_prod_type]
        simp [mulVec_sum, mulVec_smul]
    rintro ⟨a, j⟩
    refine Fintype.linearIndependent_iff.mp b.linearIndependent (fun j ↦ g (a, j)) ?_ j
    exact Subtype.ext (by simpa using hψ a)
  simpa [Fintype.card_prod, mul_comm] using hf.fintype_card_le_finrank

end Degenerate

section Register

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The code `Q` on a register is degenerate for the `t`-site errors. For a code of distance
`2 t + 1` this is the notion of a degenerate code (Gottesman, Definition 2.5, p. 38).

**Book ambiguity:** Definition 2.5 covers only odd distances and leaves the even case to an
informal remark. The predicate here takes `t` as an argument and makes no choice. -/
def IsDegenerateFor {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Q : QCode (∀ i, X i)) (t : ℕ) : Prop :=
  IsDegenerate Q (siteErrors X t : Set (Matrix (∀ i, X i) (∀ i, X i) ℂ))

end Register

end QCode

namespace Matrix

section PiKronSpan

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

omit [DecidableEq ι] in
/-- Scalars factor out of a product operator: `⨂ i, c i • K i = (∏ i, c i) • ⨂ i, K i`. -/
theorem piKron_smul {Y : ι → Type*} (c : ι → ℂ) (K : ∀ i, Matrix (X i) (Y i) ℂ) :
    piKron (fun i ↦ c i • K i) = (∏ i, c i) • piKron K := by
  ext x y
  simp [Finset.prod_mul_distrib]

variable [∀ i, DecidableEq (X i)]

omit [DecidableEq ι] in
/-- A matrix unit of the register is the product of the matrix units of the sites. -/
theorem single_eq_piKron (x y : ∀ i, X i) :
    single x y (1 : ℂ) = piKron fun i ↦ single (x i) (y i) 1 := by
  ext σ τ
  simp only [single_apply, piKron_apply, Finset.prod_ite_zero, Finset.prod_const_one,
    Finset.mem_univ, forall_const, funext_iff, forall_and]

omit [DecidableEq ι] [∀ i, DecidableEq (X i)] in
/-- The product operators span all operators on the register. -/
theorem span_range_piKron [∀ i, Finite (X i)] :
    Submodule.span ℂ (Set.range fun K : ∀ i, Matrix (X i) (X i) ℂ ↦ piKron K) = ⊤ := by
  classical
  have := fun i ↦ Fintype.ofFinite (X i)
  refine eq_top_iff.mpr fun A _ ↦ ?_
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun x _ ↦ Submodule.sum_mem _ fun y _ ↦ ?_
  rw [show single x y (A x y) = A x y • single x y 1 by rw [smul_single, smul_eq_mul, mul_one],
    single_eq_piKron]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end PiKronSpan

section PlaceOn

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, DecidableEq (X i)]

/-- Placing a product operator on the sites of `S` gives the product operator with the
identity at the other sites. -/
theorem placeOn_piKron (S : Finset ι) (L : ∀ v : {i // i ∈ S}, Matrix (X v) (X v) ℂ) :
    placeOn S (piKron L) = piKron fun i ↦ if h : i ∈ S then L ⟨i, h⟩ else 1 := by
  ext σ τ
  rw [placeOn_apply, piKron_apply, piKron_apply, ← Finset.prod_mul_prod_compl S,
    ← Finset.prod_coe_sort S]
  symm
  rw [Finset.prod_congr rfl fun (i : {i // i ∈ S}) _ ↦ by rw [dite_eq_left i.2]]
  split_ifs with h
  · rw [Finset.prod_eq_one (s := Sᶜ) fun i hi ↦ by
      rw [dite_eq_right (Finset.mem_compl.mp hi), h i (Finset.mem_compl.mp hi), one_apply_eq],
      mul_one]
  · obtain ⟨v, hv, hne⟩ := not_forall₂.mp h
    rw [Finset.prod_eq_zero (i := v) (Finset.mem_compl.mpr hv)
      (by rw [dite_eq_right hv, one_apply_ne hne]), mul_zero]

end PlaceOn

section BasisWithOne

variable {α : Type*} [DecidableEq α]

/-- The matrices `1` and `single a b 1` for `(a, b) ≠ (a₀, a₀)`, indexed by `α × α`; they form a
basis of the matrices on `α` (`Matrix.basisWithOne`). -/
noncomputable def withOneFamily (a₀ : α) (p : α × α) : Matrix α α ℂ :=
  if p = (a₀, a₀) then 1 else single p.1 p.2 1

/-- The matrices `withOneFamily a₀` span all matrices. -/
theorem span_range_withOneFamily [Finite α] (a₀ : α) :
    Submodule.span ℂ (Set.range (withOneFamily a₀)) = ⊤ := by
  have := Fintype.ofFinite α
  set V := Submodule.span ℂ (Set.range (withOneFamily a₀))
  have hmem : ∀ p : α × α, p ≠ (a₀, a₀) → single p.1 p.2 (1 : ℂ) ∈ V := fun p hp ↦
    Submodule.subset_span ⟨p, ite_eq_right hp⟩
  have h1 : (1 : Matrix α α ℂ) ∈ V := Submodule.subset_span ⟨(a₀, a₀), ite_eq_left rfl⟩
  have hsingle : ∀ a b, single a b (1 : ℂ) ∈ V := by
    intro a b
    by_cases hab : (a, b) = (a₀, a₀)
    · rw [(Prod.mk.inj hab).1, (Prod.mk.inj hab).2]
      have : single a₀ a₀ (1 : ℂ) = 1 - ∑ c ∈ Finset.univ.erase a₀, single c c 1 := by
        rw [← sum_single_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
          add_sub_cancel_right]
      rw [this]
      refine sub_mem h1 (Submodule.sum_mem _ fun c hc ↦ hmem (c, c) ?_)
      simpa using Finset.ne_of_mem_erase hc
    · exact hmem (a, b) hab
  refine eq_top_iff.mpr fun A _ ↦ ?_
  rw [matrix_eq_sum_single A]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
  rw [show single a b (A a b) = A a b • single a b 1 by rw [smul_single, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (hsingle a b)

variable [Fintype α]

/-- A basis of the matrices on `α` whose member at `(a₀, a₀)` is the identity. -/
noncomputable def basisWithOne (a₀ : α) : Module.Basis (α × α) ℂ (Matrix α α ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (withOneFamily a₀) (span_range_withOneFamily a₀).ge
    (by simp [Module.finrank_matrix])

/-- The members of `Matrix.basisWithOne a₀` are the matrices `Matrix.withOneFamily a₀`. -/
theorem basisWithOne_apply (a₀ : α) (p : α × α) :
    basisWithOne a₀ p = withOneFamily a₀ p := by
  simp [basisWithOne]

/-- The member of `Matrix.basisWithOne a₀` at `(a₀, a₀)` is the identity. -/
theorem basisWithOne_self (a₀ : α) : basisWithOne a₀ (a₀, a₀) = 1 := by
  simp [basisWithOne_apply, withOneFamily]

end BasisWithOne

end Matrix

section ProductBasis

variable {ι : Type*} [Fintype ι] {α β : Type*}

/-- Expansion of a product operator in the product basis built from a basis `e` of the
single-site matrices. -/
theorem Matrix.piKron_eq_sum_basis [DecidableEq ι] [Fintype β] (e : Module.Basis β ℂ (Matrix α α ℂ))
    (M : ι → Matrix α α ℂ) :
    piKron M = ∑ s : ι → β, (∏ i, e.repr (M i) (s i)) • piKron fun i ↦ e (s i) := by
  conv_lhs => rw [show M = fun i ↦ ∑ k, e.repr (M i) k • e k from
    funext fun i ↦ (e.sum_repr (M i)).symm]
  rw [← piKron_sum]
  simp only [piKron_smul]

/-- The products `⨂ i, e (s i)` of the members of a basis `e` of the single-site matrices are
linearly independent. -/
theorem Matrix.linearIndependent_piKron_basis [Finite α] [Finite β]
    (e : Module.Basis β ℂ (Matrix α α ℂ)) :
    LinearIndependent ℂ fun s : ι → β ↦ piKron fun i ↦ e (s i) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← span_range_piKron]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, rfl⟩
    dsimp only
    rw [piKron_eq_sum_basis e]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · rw [Fintype.card_fun, ← Module.finrank_eq_card_basis e]
    simp [Module.finrank_matrix, mul_pow]

/-- A sum `∑ j ≤ n, (n choose j) f j` with `f` vanishing above `t` is the sum over `j ≤ t`. -/
theorem sum_range_choose_mul_ite (n t c : ℕ) :
    ∑ j ∈ Finset.range (n + 1), n.choose j * (if j ≤ t then c ^ j else 0) =
      ∑ j ∈ Finset.range (t + 1), n.choose j * c ^ j := by
  have h₁ : Finset.range (n + 1) ⊆ Finset.range (n + t + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have h₂ : Finset.range (t + 1) ⊆ Finset.range (n + t + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [Finset.sum_subset h₁ fun j _ hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), zero_mul],
    ← Finset.sum_subset h₂ fun j _ hj ↦ by rw [ite_eq_right (by simp at hj; omega), mul_zero]]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [ite_eq_left (by simp at hj; omega)]

/-- The number of functions `s : ι → β` that differ from a fixed value `b₀` at no more than `t`
points is `∑ j ≤ t, (|ι| choose j) (|β| - 1)^j`. -/
theorem card_filter_card_ne_le [DecidableEq ι] [Fintype β] [DecidableEq β] (b₀ : β) (t : ℕ) :
    Fintype.card {s : ι → β // (Finset.univ.filter fun i ↦ s i ≠ b₀).card ≤ t} =
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * (Fintype.card β - 1) ^ j := by
  set supp : (ι → β) → Finset ι := fun s ↦ Finset.univ.filter fun i ↦ s i ≠ b₀
  have hfib : ∀ S : Finset ι, S.card ≤ t →
      ((Finset.univ.filter fun s ↦ (supp s).card ≤ t).filter fun s ↦ supp s = S).card =
        (Fintype.card β - 1) ^ S.card := by
    intro S hS
    rw [show ((Finset.univ.filter fun s ↦ (supp s).card ≤ t).filter fun s ↦ supp s = S) =
        Fintype.piFinset fun i ↦ if i ∈ S then Finset.univ.erase b₀ else {b₀} from ?_]
    · rw [Fintype.card_piFinset]
      simp only [apply_ite Finset.card, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_singleton]
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    · ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, rfl⟩ i
        by_cases h : s i = b₀ <;> simp [supp, h]
      · intro h
        have hs : supp s = S := by
          ext i
          specialize h i
          split_ifs at h with hi <;> simp_all [supp]
        exact ⟨hs ▸ hS, hs⟩
  rw [Fintype.card_subtype, Finset.card_eq_sum_card_fiberwise (f := supp)
    (t := Finset.univ.filter fun S : Finset ι ↦ S.card ≤ t) (fun s hs ↦ by simpa using hs),
    Finset.sum_congr rfl fun S hS ↦ hfib S (Finset.mem_filter.mp hS).2, Finset.sum_filter,
    ← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun j ↦ if j ≤ t then (Fintype.card β - 1) ^ j else 0),
    Finset.card_univ]
  simp only [smul_eq_mul]
  exact sum_range_choose_mul_ite _ _ _

/-- The `t`-site errors are spanned by the products of members of `Matrix.basisWithOne a₀` with
at most `t` factors different from the identity. -/
theorem siteErrors_eq_span_piKron_basisWithOne [DecidableEq ι] [Fintype α] [DecidableEq α]
    (a₀ : α) (t : ℕ) :
    siteErrors (fun _ : ι ↦ α) t = Submodule.span ℂ (Set.range
      fun s : {s : ι → α × α // (Finset.univ.filter fun i ↦ s i ≠ (a₀, a₀)).card ≤ t} ↦
        piKron fun i ↦ Matrix.basisWithOne a₀ (s.1 i)) := by
  set e := Matrix.basisWithOne a₀
  apply le_antisymm
  · refine iSup_le fun S A hA ↦ ?_
    obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.mp hA
    clear hA
    have hK : K ∈ Submodule.span ℂ (Set.range fun L ↦ piKron L) := by
      rw [span_range_piKron]
      trivial
    induction hK using Submodule.span_induction with
    | mem K hK =>
      obtain ⟨L, rfl⟩ := hK
      rw [placeOn_piKron, piKron_eq_sum_basis e]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      by_cases hs : (Finset.univ.filter fun i ↦ s i ≠ (a₀, a₀)).card ≤ t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
      · obtain ⟨i, hiS, hi⟩ : ∃ i ∉ S.1, s i ≠ (a₀, a₀) := by
          by_contra! h
          refine hs ((Finset.card_le_card fun i hi ↦ ?_).trans S.2)
          by_contra hiS
          exact (Finset.mem_filter.mp hi).2 (h i hiS)
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
          rw [dite_eq_right hiS, ← Matrix.basisWithOne_self a₀, e.repr_self,
            Finsupp.single_apply, ite_eq_right (Ne.symm hi)]), zero_smul]
        exact zero_mem _
    | zero =>
      rw [← zero_smul ℂ (0 : Matrix _ _ ℂ), placeOn_smul, zero_smul]
      exact zero_mem _
    | add K L _ _ hK hL => rw [placeOn_add]; exact add_mem hK hL
    | smul c K _ hK => rw [placeOn_smul]; exact Submodule.smul_mem _ _ hK
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨s, hs⟩, rfl⟩
    refine Matrix.IsSupportedOn.mem_siteErrors ?_ hs
    have : (piKron fun i ↦ e (s i)) =
        placeOn (Finset.univ.filter fun i ↦ s i ≠ (a₀, a₀)) (piKron fun v ↦ e (s v)) := by
      rw [placeOn_piKron]
      congr 1
      funext i
      split_ifs with h
      · rfl
      · rw [show s i = (a₀, a₀) by simpa using h, Matrix.basisWithOne_self]
    dsimp only
    rw [this]
    exact isSupportedOn_placeOn _ _

end ProductBasis

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- The dimension of the space of `t`-site errors on `n` sites of local dimension `q ≥ 1` is
`∑ j ≤ t, (n choose j) (q² - 1)^j` (Gottesman, proof of Theorem 7.2, p. 111, where the
count is made with Pauli operators for `q = 2`). -/
theorem finrank_siteErrors [Nonempty α] (t : ℕ) :
    Module.finrank ℂ (siteErrors (fun _ : ι ↦ α) t) =
      ∑ j ∈ Finset.range (t + 1),
        (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  rw [siteErrors_eq_span_piKron_basisWithOne a₀, finrank_span_eq_card
    (b := fun s : {s : ι → α × α // (Finset.univ.filter fun i ↦ s i ≠ (a₀, a₀)).card ≤ t} ↦
      piKron fun i ↦ Matrix.basisWithOne a₀ (s.1 i))
    ((Matrix.linearIndependent_piKron_basis _).comp _ Subtype.val_injective),
    card_filter_card_ne_le, Fintype.card_prod, sq]

end Count

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

/-- **Quantum Hamming bound** (Gottesman, Theorem 7.2, p. 111): a code on `n` sites of local
dimension `q`, of dimension `K` and distance at least `2 t + 1`, that is not degenerate for
the `t`-site errors satisfies `K * ∑ j ≤ t, (n choose j) (q² - 1)^j ≤ q^n`. -/
theorem hamming_bound {Q : QCode (ι → α)} {t : ℕ} (h : DistGE Q (2 * t + 1))
    (hnd : ¬ IsDegenerateFor Q t) :
    Module.finrank ℂ Q *
      ∑ j ∈ Finset.range (t + 1), (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j ≤
      Fintype.card α ^ Fintype.card ι := by
  have hQ : Module.finrank ℂ Q ≤ Fintype.card α ^ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le Q
  rcases isEmpty_or_nonempty α with hα | hα
  · simpa [Finset.sum_range_succ'] using hQ
  have h' := (distGE_iff_corrects_siteErrors.mp h).finrank_mul_finrank_span_le hnd
  rw [Submodule.span_eq, finrank_siteErrors, Fintype.card_fun] at h'
  exact h'

end QCode
