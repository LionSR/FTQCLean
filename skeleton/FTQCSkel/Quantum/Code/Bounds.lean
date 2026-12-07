/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Quantum.Code.Distance
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Nat.Choose.Basic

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

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [Fintype α] [DecidableEq α]

-- SKEL unit=quantum.bounds size=L route=fix a basis of `Matrix α α ℂ` that contains `1`
--   (matrix units off the diagonal, `1`, and `single a a 1 - single a₀ a₀ 1`); the products
--   `piKron` of basis elements are a basis of all operators, and those with at most `t`
--   factors different from `1` are a basis of `siteErrors`; count them by the set of sites
--   carrying a factor different from `1`
/-- The dimension of the space of `t`-site errors on `n` sites of local dimension `q ≥ 1` is
`∑ j ≤ t, (n choose j) (q² - 1)^j` (Gottesman, proof of Theorem 7.2, p. 111, where the
count is made with Pauli operators for `q = 2`). -/
theorem finrank_siteErrors [Nonempty α] (t : ℕ) :
    Module.finrank ℂ (siteErrors (fun _ : ι ↦ α) t) =
      ∑ j ∈ Finset.range (t + 1),
        (Fintype.card ι).choose j * (Fintype.card α ^ 2 - 1) ^ j := by
  sorry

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
