/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Basic
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.CompleteLattice.Basic

/-!
# Support and weight of an operator on a register

An operator on the register `X` is *supported on* a set `S` of sites when it acts as the
identity outside `S`, that is, when it has the form `K ⊗ 1` for an operator `K` on the sites of
`S`. This is the primitive notion; it is stated entrywise, so that it needs no tensor product.
The operators supported on `S` form a `*`-subalgebra, supports are closed under intersection,
and therefore every operator has a least support. The *weight* of an operator is the number of
sites in its least support, equivalently the least size of a set on which it is supported.
A *`t`-site error* is a sum of operators of weight at most `t`.

The predicate `Matrix.IsSupportedOn` is spelled exactly as the predicate of the same name in
the sites layer of the companion library, so the two agree by `Iff.rfl`. The proof that
products of supported operators are supported follows the proof given there.

Source: Gottesman, Definition 1.9 (p. 18) and Section 2.4.2 (registers, p. 32).

## Main definitions

* `Matrix.IsSupportedOn A S`: the operator `A` acts as the identity outside `S`.
* `supportedOperators X S`: the `*`-subalgebra of operators supported on `S`.
* `Matrix.opSupport A`: the least set of sites on which `A` is supported.
* `Matrix.opWeight A`: the weight of `A`, the number of sites of its least support.
* `siteErrors X t`: the subspace of `t`-site errors, spanned by the operators of weight at
  most `t`.

## Main statements

* `Matrix.IsSupportedOn.mul`, `Matrix.IsSupportedOn.conjTranspose`: closure under products
  and adjoints.
* `Matrix.IsSupportedOn.inter`: an operator supported on `S` and on `T` is supported on
  `S ∩ T`.
* `Matrix.opSupport_subset_iff`: `A` is supported on `S` exactly when `S` contains the least
  support of `A`.
* `Matrix.opWeight_le_iff`: weight at most `t` means supported on some set of at most `t`
  sites.
* `Matrix.isSupportedOn_iff_exists_placeOn`: supported on `S` means of the form `K ⊗ 1`.
* `Matrix.opWeight_mul_le`: the weight of a product is at most the sum of the weights.
* `Matrix.isSupportedOn_piKron_ite`, `supportedOperators_eq_span_piKron`: the operators
  supported on `S` are spanned by the product operators that are the identity off `S`.
* `Matrix.IsSupportedOn.submatrix_equiv`, `Matrix.IsSupportedOn.submatrix_perm`: relabelling
  the sites moves the support along.
* `Matrix.opSupport_eq_empty_iff`: the operators of weight `0` are the scalars.
* `mul_mem_siteErrors`, `siteErrors_add_le_span_mul`: products of an `s`-site error and a
  `t`-site error are `(s + t)`-site errors, and span them.
-/

open Matrix

variable {ι : Type*} {X : ι → Type*}

namespace Matrix

/-- The operator `A` on the register `X` is supported on the set `S` of sites: its entries
vanish between configurations that differ somewhere outside `S`, and between configurations
that agree outside `S` they depend only on the parts on `S`. Equivalently, `A = K ⊗ 1` for an
operator `K` on the sites of `S` (`Matrix.isSupportedOn_iff_exists_placeOn`).

This is the notion "`A` has support on the sites of `S`" (Gottesman, Definition 1.9, p. 18).

**Book ambiguity:** Definition 1.9 says that an operator "has weight `t`" when it is the
tensor product of the identity on `n - t` sites with a matrix on the remaining `t` sites, which
makes "weight `t`" a monotone property, and then uses "the weight" for the least such `t`.
Here `IsSupportedOn` is the monotone notion and `Matrix.opWeight` is the least value. -/
def IsSupportedOn (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) (S : Finset ι) : Prop :=
  (∀ σ τ : ∀ i, X i, (∃ v ∉ S, σ v ≠ τ v) → A σ τ = 0) ∧
    ∀ σ τ σ' τ' : ∀ i, X i, (∀ v ∈ S, σ v = σ' v) → (∀ v ∈ S, τ v = τ' v) →
      (∀ v ∉ S, σ v = τ v) → (∀ v ∉ S, σ' v = τ' v) → A σ τ = A σ' τ'

namespace IsSupportedOn

variable {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S T : Finset ι}

/-- Entries of a supported operator between configurations that differ outside the support
vanish. -/
theorem apply_eq_zero (hA : A.IsSupportedOn S) {σ τ : ∀ i, X i} {v : ι} (hv : v ∉ S)
    (hne : σ v ≠ τ v) : A σ τ = 0 :=
  hA.1 σ τ ⟨v, hv, hne⟩

/-- Entries of a supported operator depend only on the parts of the configurations on the
support, provided the two pairs agree outside the support in the same places. -/
theorem apply_eq (hA : A.IsSupportedOn S) {σ τ σ' τ' : ∀ i, X i} (h1 : ∀ v ∈ S, σ v = σ' v)
    (h2 : ∀ v ∈ S, τ v = τ' v) (h3 : ∀ v ∉ S, (σ v = τ v ↔ σ' v = τ' v)) :
    A σ τ = A σ' τ' := by
  by_cases h : ∃ v ∉ S, σ v ≠ τ v
  · obtain ⟨v, hv, hne⟩ := h
    rw [hA.1 σ τ ⟨v, hv, hne⟩, hA.1 σ' τ' ⟨v, hv, fun h' ↦ hne ((h3 v hv).mpr h')⟩]
  · have h' : ∀ v ∉ S, σ v = τ v := fun v hv ↦ by
      by_contra hne
      exact h ⟨v, hv, hne⟩
    exact hA.2 σ τ σ' τ' h1 h2 h' fun v hv ↦ (h3 v hv).mp (h' v hv)

/-- Support on a set implies support on every larger set. -/
theorem mono (hA : A.IsSupportedOn S) (hST : S ⊆ T) : A.IsSupportedOn T := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ hA.1 σ τ ⟨v, fun hvS ↦ hv (hST hvS), hne⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  refine hA.apply_eq (fun v hv ↦ h1 v (hST hv)) (fun v hv ↦ h2 v (hST hv)) fun v _ ↦ ?_
  by_cases hv' : v ∈ T
  · rw [h1 v hv', h2 v hv']
  · exact ⟨fun _ ↦ h4 v hv', fun _ ↦ h3 v hv'⟩

/-- **Intersection of supports.** An operator supported on `S` and on `T` is supported on
`S ∩ T`. -/
theorem inter [DecidableEq ι] (hS : A.IsSupportedOn S) (hT : A.IsSupportedOn T) :
    A.IsSupportedOn (S ∩ T) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · by_cases hvS : v ∈ S
    · exact hT.1 σ τ ⟨v, fun hvT ↦ hv (Finset.mem_inter.mpr ⟨hvS, hvT⟩), hne⟩
    · exact hS.1 σ τ ⟨v, hvS, hne⟩
  · -- change the configurations outside `T` first, then outside `S`
    let σ₁ : ∀ i, X i := fun v ↦ if v ∈ T then σ v else σ' v
    let τ₁ : ∀ i, X i := fun v ↦ if v ∈ T then τ v else τ' v
    have hσ₁T : ∀ v ∈ T, σ₁ v = σ v := fun v hv ↦ ite_eq_left hv
    have hτ₁T : ∀ v ∈ T, τ₁ v = τ v := fun v hv ↦ ite_eq_left hv
    have hσ₁T' : ∀ v ∉ T, σ₁ v = σ' v := fun v hv ↦ ite_eq_right hv
    have hτ₁T' : ∀ v ∉ T, τ₁ v = τ' v := fun v hv ↦ ite_eq_right hv
    have hnot : ∀ {v}, v ∉ T → v ∉ S ∩ T := fun hv h ↦ hv (Finset.mem_inter.mp h).2
    have hnot' : ∀ {v}, v ∉ S → v ∉ S ∩ T := fun hv h ↦ hv (Finset.mem_inter.mp h).1
    have step₁ : A σ τ = A σ₁ τ₁ :=
      hT.2 σ τ σ₁ τ₁ (fun v hv ↦ (hσ₁T v hv).symm) (fun v hv ↦ (hτ₁T v hv).symm)
        (fun v hv ↦ h3 v (hnot hv))
        (fun v hv ↦ by rw [hσ₁T' v hv, hτ₁T' v hv]; exact h4 v (hnot hv))
    have step₂ : A σ₁ τ₁ = A σ' τ' := by
      refine hS.2 σ₁ τ₁ σ' τ' (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
        (fun v hv ↦ h4 v (hnot' hv))
      · by_cases hvT : v ∈ T
        · rw [hσ₁T v hvT]; exact h1 v (Finset.mem_inter.mpr ⟨hv, hvT⟩)
        · exact hσ₁T' v hvT
      · by_cases hvT : v ∈ T
        · rw [hτ₁T v hvT]; exact h2 v (Finset.mem_inter.mpr ⟨hv, hvT⟩)
        · exact hτ₁T' v hvT
      · by_cases hvT : v ∈ T
        · rw [hσ₁T v hvT, hτ₁T v hvT]; exact h3 v (hnot' hv)
        · rw [hσ₁T' v hvT, hτ₁T' v hvT]; exact h4 v (hnot hvT)
    exact step₁.trans step₂

theorem zero (S : Finset ι) : (0 : Matrix (∀ i, X i) (∀ i, X i) ℂ).IsSupportedOn S :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩

theorem add (hA : A.IsSupportedOn S) (hB : B.IsSupportedOn S) : (A + B).IsSupportedOn S := by
  refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.add_apply, hA.1 σ τ h, hB.1 σ τ h, add_zero]
  · rw [Matrix.add_apply, Matrix.add_apply, hA.2 σ τ σ' τ' h1 h2 h3 h4, hB.2 σ τ σ' τ' h1 h2 h3 h4]

theorem smul (c : ℂ) (hA : A.IsSupportedOn S) : (c • A).IsSupportedOn S := by
  refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.smul_apply, hA.1 σ τ h, smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 σ τ σ' τ' h1 h2 h3 h4]

theorem neg (hA : A.IsSupportedOn S) : (-A).IsSupportedOn S := by
  simpa using hA.smul (-1)

theorem sub (hA : A.IsSupportedOn S) (hB : B.IsSupportedOn S) : (A - B).IsSupportedOn S := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

/-- The adjoint of an operator supported on `S` is supported on `S`. -/
theorem conjTranspose (hA : A.IsSupportedOn S) : Aᴴ.IsSupportedOn S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [conjTranspose_apply, hA.1 τ σ ⟨v, hv, hne.symm⟩, star_zero]
  · rw [conjTranspose_apply, conjTranspose_apply,
      hA.2 τ σ τ' σ' h2 h1 (fun v hv ↦ (h3 v hv).symm) fun v hv ↦ (h4 v hv).symm]

end IsSupportedOn

/-- The identity is supported on every set of sites. -/
theorem isSupportedOn_one [Fintype ι] [∀ i, DecidableEq (X i)] (S : Finset ι) :
    (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ).IsSupportedOn S := by
  refine ⟨fun σ τ ⟨v, _, hne⟩ ↦ one_apply_ne fun h ↦ hne (congrFun h v),
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  have h : σ = τ ↔ σ' = τ' := by
    refine ⟨fun h ↦ funext fun v ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩
    · by_cases hv : v ∈ S
      · rw [← h1 v hv, ← h2 v hv, h]
      · exact h4 v hv
    · by_cases hv : v ∈ S
      · rw [h1 v hv, h2 v hv, h]
      · exact h3 v hv
  simp only [Matrix.one_apply, h]

/-- Every operator is supported on the set of all sites. -/
theorem isSupportedOn_univ [Fintype ι] (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    A.IsSupportedOn Finset.univ := by
  refine ⟨fun σ τ ⟨v, hv, _⟩ ↦ absurd (Finset.mem_univ v) hv, fun σ τ σ' τ' h1 h2 _ _ ↦ ?_⟩
  rw [funext fun v ↦ h1 v (Finset.mem_univ v), funext fun v ↦ h2 v (Finset.mem_univ v)]

section Mul

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
  {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι}

/-- Only the intermediate configurations that agree with `σ` outside `S` contribute to an
entry of `A * B` when `A` is supported on `S`. -/
theorem IsSupportedOn.mul_apply (hA : A.IsSupportedOn S) (σ τ : ∀ i, X i) :
    (A * B) σ τ = ∑ a : (∀ i : {i // i ∈ S}, X i),
      A σ ((Register.cut X S).symm (a, (Register.cut X S σ).2)) *
        B ((Register.cut X S).symm (a, (Register.cut X S σ).2)) τ := by
  rw [Matrix.mul_apply, ← (Register.cut X S).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_eq_single _ (fun y _ hy ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hy
  rw [hA.1 _ _ ⟨v.val, v.property, ?_⟩, zero_mul]
  rw [Register.cut_symm_apply_of_notMem _ _ v.property]
  exact fun h ↦ hv h.symm

/-- The product of two operators supported on `S` is supported on `S`. -/
theorem IsSupportedOn.mul (hA : A.IsSupportedOn S) (hB : B.IsSupportedOn S) :
    (A * B).IsSupportedOn S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    by_cases hρ : σ v = ρ v
    · rw [hB.1 ρ τ ⟨v, hv, fun h ↦ hne (hρ.trans h)⟩, mul_zero]
    · rw [hA.1 σ ρ ⟨v, hv, hρ⟩, zero_mul]
  · rw [hA.mul_apply, hA.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hmem : ∀ (ρ : ∀ i, X i) (v) (hv : v ∈ S),
        (Register.cut X S).symm (a, (Register.cut X S ρ).2) v = a ⟨v, hv⟩ :=
      fun ρ v hv ↦ Register.cut_symm_apply_of_mem _ _ hv
    have hnot : ∀ (ρ : ∀ i, X i) (v) (_ : v ∉ S),
        (Register.cut X S).symm (a, (Register.cut X S ρ).2) v = ρ v :=
      fun ρ v hv ↦ Register.cut_symm_apply_of_notMem _ _ hv
    rw [hA.2 σ _ σ' _ h1 (fun v hv ↦ by rw [hmem σ v hv, hmem σ' v hv])
        (fun v hv ↦ (hnot σ v hv).symm) (fun v hv ↦ (hnot σ' v hv).symm),
      hB.2 _ τ _ τ' (fun v hv ↦ by rw [hmem σ v hv, hmem σ' v hv]) h2
        (fun v hv ↦ (hnot σ v hv).trans (h3 v hv)) (fun v hv ↦ (hnot σ' v hv).trans (h4 v hv))]

end Mul

/-- A matrix unit of a register is the product of the matrix units of the sites. -/
theorem single_one_eq_piKron {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ i, DecidableEq (Y i)]
    (a b : ∀ i, Y i) : single a b (1 : ℂ) = piKron fun i ↦ single (a i) (b i) 1 := by
  ext x y
  simp [single, Fintype.prod_boole, funext_iff, forall_and]

section Relabel

variable {κ α : Type*}

/-- **Relabelling the sites.** If `A` is supported on `S`, then the operator obtained by moving
the site `i` to `e i` is supported on the image of `S`. -/
theorem IsSupportedOn.submatrix_equiv {A : Matrix (ι → α) (ι → α) ℂ} {S : Finset ι}
    (hA : A.IsSupportedOn S) (e : ι ≃ κ) :
    (A.submatrix (· ∘ e) (· ∘ e)).IsSupportedOn (S.map e.toEmbedding) := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ hA.1 _ _ ⟨e.symm v, ?_, ?_⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 ↦ hA.2 _ _ _ _ (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun w hw ↦ ?_)
      fun w hw ↦ ?_⟩
  · rwa [← Finset.mem_map_equiv]
  · change σ (e (e.symm v)) ≠ τ (e (e.symm v))
    rwa [e.apply_symm_apply]
  all_goals
    have hw' : e w ∈ S.map e.toEmbedding ↔ w ∈ S := by simp
  · exact h1 (e w) (hw'.mpr hw)
  · exact h2 (e w) (hw'.mpr hw)
  · exact h3 (e w) (mt hw'.mp hw)
  · exact h4 (e w) (mt hw'.mp hw)

/-- **Permuting the sites.** If `A` is supported on `S`, then the operator obtained by moving
the site `i` to `σ i` is supported on the image of `S` under `σ`. -/
theorem IsSupportedOn.submatrix_perm {A : Matrix (ι → α) (ι → α) ℂ} {S : Finset ι}
    (hA : A.IsSupportedOn S) (σ : Equiv.Perm ι) :
    (A.submatrix (· ∘ σ) (· ∘ σ)).IsSupportedOn (S.map σ.toEmbedding) :=
  hA.submatrix_equiv σ

/-- Relabelling the sites along `e` maps the operators supported on `S` exactly onto the
operators supported on the image of `S`. -/
theorem isSupportedOn_submatrix_equiv_iff {A : Matrix (ι → α) (ι → α) ℂ} {S : Finset ι}
    (e : ι ≃ κ) :
    (A.submatrix (· ∘ e) (· ∘ e)).IsSupportedOn (S.map e.toEmbedding) ↔ A.IsSupportedOn S := by
  refine ⟨fun h ↦ ?_, fun hA ↦ hA.submatrix_equiv e⟩
  convert h.submatrix_equiv e.symm using 2
  · ext σ τ
    simp [Function.comp_def]
  · ext v
    simp

end Relabel

section Place

variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)]

/-- The operator `K ⊗ 1` is supported on `S`. -/
theorem isSupportedOn_placeOn (S : Finset ι)
    (K : Matrix (∀ i : {i // i ∈ S}, X i) (∀ i : {i // i ∈ S}, X i) ℂ) :
    (placeOn S K).IsSupportedOn S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [placeOn_apply, ite_eq_right fun h ↦ hne (h v hv)]
  · rw [placeOn_apply, placeOn_apply, ite_eq_left h3, ite_eq_left h4]
    congr 1 <;> funext v
    · exact h1 v v.property
    · exact h2 v v.property

/-- An operator is supported on `S` exactly when it has the form `K ⊗ 1` for an operator `K` on
the sites of `S` (Gottesman, Definition 1.9, p. 18). -/
theorem isSupportedOn_iff_exists_placeOn {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι} :
    A.IsSupportedOn S ↔ ∃ K, A = placeOn S K := by
  refine ⟨fun hA ↦ ?_, fun ⟨K, hK⟩ ↦ hK ▸ isSupportedOn_placeOn S K⟩
  rcases isEmpty_or_nonempty (∀ i : {i // i ∉ S}, X i) with hY | ⟨⟨y₀⟩⟩
  · have : IsEmpty (∀ i, X i) := (Register.cut X S).isEmpty
    exact ⟨0, Subsingleton.elim _ _⟩
  refine ⟨of fun a b ↦ A ((Register.cut X S).symm (a, y₀)) ((Register.cut X S).symm (b, y₀)),
    ext fun σ τ ↦ ?_⟩
  rw [placeOn_apply]
  split_ifs with h
  · refine hA.2 _ _ _ _ (fun v hv ↦ ?_) (fun v hv ↦ ?_) h fun v hv ↦ ?_
    · rw [Register.cut_symm_apply_of_mem _ _ hv]
    · rw [Register.cut_symm_apply_of_mem _ _ hv]
    · rw [Register.cut_symm_apply_of_notMem _ _ hv, Register.cut_symm_apply_of_notMem _ _ hv]
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    exact hA.1 σ τ ⟨v, hv, hne⟩

/-- The operator `(⨂_{i ∈ S} L i) ⊗ 1` is the product operator whose factor is `L i` on `S` and
the identity off `S`. -/
theorem placeOn_piKron (S : Finset ι) (L : ∀ i : {i // i ∈ S}, Matrix (X i) (X i) ℂ) :
    placeOn S (piKron L) = piKron fun i ↦ if h : i ∈ S then L ⟨i, h⟩ else 1 := by
  ext σ τ
  set f : ι → ℂ := fun i ↦
    (if h : i ∈ S then L ⟨i, h⟩ else (1 : Matrix (X i) (X i) ℂ)) (σ i) (τ i) with hf
  have h₁ : ∏ i : {i // i ∈ S}, f i = ∏ i : {i // i ∈ S}, L i (σ i) (τ i) :=
    Finset.prod_congr rfl fun i _ ↦ by simp only [hf, i.property, ↓reduceDIte]
  have h₂ : ∏ i : {i // i ∉ S}, f i = if ∀ v ∉ S, σ v = τ v then 1 else 0 := by
    have h : ∀ i : {i // i ∉ S}, f i = if σ i = τ i then 1 else 0 := fun i ↦ by
      simp only [hf, i.property, ↓reduceDIte, Matrix.one_apply]
    rw [Finset.prod_congr rfl fun i _ ↦ h i, Fintype.prod_boole]
    simp only [Subtype.forall]
  calc placeOn S (piKron L) σ τ = (∏ i : {i // i ∈ S}, f i) * ∏ i : {i // i ∉ S}, f i := by
        rw [placeOn_apply, piKron_apply, h₁, h₂, mul_ite, mul_one, mul_zero]
    _ = ∏ i, f i := by
      convert Fintype.prod_subtype_mul_prod_subtype (· ∈ S) f
    _ = _ := (piKron_apply _ σ τ).symm

/-- The product operator with factor `B i` on the sites of `S` and the identity elsewhere is
`(⨂_{i ∈ S} B i) ⊗ 1`. -/
theorem piKron_ite_eq_placeOn (S : Finset ι) (B : ∀ i, Matrix (X i) (X i) ℂ) :
    (piKron fun i ↦ if i ∈ S then B i else 1) = placeOn S (piKron fun i ↦ B i) := by
  rw [placeOn_piKron]
  rfl

/-- The product operator with factor `B i` on the sites of `S` and the identity elsewhere is
supported on `S`. -/
theorem isSupportedOn_piKron_ite (S : Finset ι) (B : ∀ i, Matrix (X i) (X i) ℂ) :
    (piKron fun i ↦ if i ∈ S then B i else 1).IsSupportedOn S := by
  rw [piKron_ite_eq_placeOn]
  exact isSupportedOn_placeOn S _

end Place

end Matrix

section Subalgebra

variable [Fintype ι] [DecidableEq ι]

/-- The operators on the register `X` supported on the set `S` of sites, as a unital
`*`-subalgebra of the matrix algebra of the register. -/
def supportedOperators (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (S : Finset ι) : StarSubalgebra ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) where
  carrier := {A | A.IsSupportedOn S}
  zero_mem' := Matrix.IsSupportedOn.zero S
  add_mem' hA hB := hA.add hB
  one_mem' := isSupportedOn_one S
  mul_mem' hA hB := hA.mul hB
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isSupportedOn_one S).smul c
  star_mem' hA := hA.conjTranspose

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

@[simp]
theorem mem_supportedOperators_iff {S : Finset ι} {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    A ∈ supportedOperators X S ↔ A.IsSupportedOn S :=
  Iff.rfl

theorem supportedOperators_mono {S T : Finset ι} (h : S ⊆ T) :
    supportedOperators X S ≤ supportedOperators X T :=
  fun _ hA ↦ Matrix.IsSupportedOn.mono hA h

theorem supportedOperators_inter (S T : Finset ι) :
    supportedOperators X (S ∩ T) = supportedOperators X S ⊓ supportedOperators X T :=
  le_antisymm
    (le_inf (supportedOperators_mono Finset.inter_subset_left)
      (supportedOperators_mono Finset.inter_subset_right))
    fun _ hA ↦ Matrix.IsSupportedOn.inter hA.1 hA.2

@[simp]
theorem supportedOperators_univ : supportedOperators X (Finset.univ : Finset ι) = ⊤ :=
  eq_top_iff.mpr fun A _ ↦ isSupportedOn_univ A

/-- The operators supported on `S` are spanned by the product operators whose factors are the
identity off `S`. -/
theorem supportedOperators_eq_span_piKron (S : Finset ι) :
    Subalgebra.toSubmodule (supportedOperators X S).toSubalgebra =
      Submodule.span ℂ (Set.range fun B : (∀ i, Matrix (X i) (X i) ℂ) ↦
        piKron fun i ↦ if i ∈ S then B i else 1) := by
  refine le_antisymm (fun A hA ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.mp hA
    rw [matrix_eq_sum_single K]
    change AddMonoidHom.mk' (placeOn (X := X) S) (placeOn_add S) _ ∈ _
    rw [map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [AddMonoidHom.mk'_apply, ← mul_one (K a b), ← smul_eq_mul, ← smul_single, placeOn_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fun i ↦ if h : i ∈ S then single (a ⟨i, h⟩) (b ⟨i, h⟩) 1 else 1, ?_⟩)
    dsimp only
    rw [Matrix.piKron_ite_eq_placeOn, single_one_eq_piKron]
    refine congrArg (placeOn S) (congrArg piKron (funext fun i ↦ ?_))
    simp [i.property]
  · rintro _ ⟨B, rfl⟩
    exact Matrix.isSupportedOn_piKron_ite S B

omit [∀ i, DecidableEq (X i)] in
/-- Operators supported on disjoint sets of sites commute: this is clear for product operators,
which span. -/
theorem Matrix.IsSupportedOn.commute_of_disjoint {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S T : Finset ι} (hA : A.IsSupportedOn S) (hB : B.IsSupportedOn T) (hST : Disjoint S T) :
    A * B = B * A := by
  classical
  have hA' : A ∈ Subalgebra.toSubmodule (supportedOperators X S).toSubalgebra := hA
  have hB' : B ∈ Subalgebra.toSubmodule (supportedOperators X T).toSubalgebra := hB
  rw [supportedOperators_eq_span_piKron] at hA' hB'
  refine Submodule.span_induction₂ (p := fun A B _ _ => A * B = B * A) ?_ (by simp) (by simp)
    (fun _ _ _ _ _ _ h h' => by rw [add_mul, mul_add, h, h'])
    (fun _ _ _ _ _ _ h h' => by rw [add_mul, mul_add, h, h'])
    (fun _ _ _ _ _ h => by rw [smul_mul_assoc, mul_smul_comm, h])
    (fun _ _ _ _ _ h => by rw [smul_mul_assoc, mul_smul_comm, h]) hA' hB'
  rintro _ _ ⟨K, rfl⟩ ⟨L, rfl⟩
  rw [piKron_mul, piKron_mul]
  refine congrArg piKron (funext fun i => ?_)
  by_cases hi : i ∈ S
  · simp [hi, Finset.disjoint_left.1 hST hi]
  · simp [hi]

end Subalgebra

namespace Matrix

section Weight

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The least set of sites on which the operator `A` is supported: the intersection of all
its supports. -/
noncomputable def opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Finset ι :=
  (Finset.univ.filter fun S : Finset ι ↦ A.IsSupportedOn S).inf id

/-- Every operator is supported on its least support. -/
theorem isSupportedOn_opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    A.IsSupportedOn A.opSupport := by
  classical
  unfold opSupport
  refine Finset.inf_induction ?_ (fun S hS T hT ↦ hS.inter hT) fun S hS ↦ ?_
  · exact isSupportedOn_univ A
  · exact (Finset.mem_filter.mp hS).2

/-- `A` is supported on `S` exactly when `S` contains the least support of `A`. -/
theorem opSupport_subset_iff {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι} :
    A.opSupport ⊆ S ↔ A.IsSupportedOn S := by
  classical
  refine ⟨fun h ↦ (isSupportedOn_opSupport A).mono h, fun h ↦ ?_⟩
  exact Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, h⟩)

/-- The weight of an operator on a register: the number of sites of its least support, that
is, the least size of a set of sites on which it is supported
(Gottesman, Definition 1.9, p. 18). Scalar multiples of the identity have weight `0`. -/
noncomputable def opWeight (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) : ℕ :=
  A.opSupport.card

/-- Weight at most `t` means supported on some set of at most `t` sites. -/
theorem opWeight_le_iff {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ} :
    A.opWeight ≤ t ↔ ∃ S : Finset ι, S.card ≤ t ∧ A.IsSupportedOn S :=
  ⟨fun h ↦ ⟨A.opSupport, h, isSupportedOn_opSupport A⟩,
    fun ⟨_, hS, hA⟩ ↦ (Finset.card_le_card (opSupport_subset_iff.mpr hA)).trans hS⟩

theorem IsSupportedOn.opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι}
    (hA : A.IsSupportedOn S) : A.opWeight ≤ S.card :=
  Finset.card_le_card (opSupport_subset_iff.mpr hA)

theorem opWeight_le_card (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    A.opWeight ≤ Fintype.card ι :=
  (isSupportedOn_univ A).opWeight_le

@[simp]
theorem opSupport_conjTranspose (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Aᴴ.opSupport = A.opSupport := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact opSupport_subset_iff.mpr (isSupportedOn_opSupport A).conjTranspose
  · have h := (isSupportedOn_opSupport Aᴴ).conjTranspose
    rw [conjTranspose_conjTranspose] at h
    exact opSupport_subset_iff.mpr h

@[simp]
theorem opWeight_conjTranspose (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Aᴴ.opWeight = A.opWeight := by
  rw [opWeight, opWeight, opSupport_conjTranspose]

/-- The least support of a product is contained in the union of the least supports. -/
theorem opSupport_mul_subset [∀ i, Fintype (X i)] (A B : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (A * B).opSupport ⊆ A.opSupport ∪ B.opSupport :=
  opSupport_subset_iff.mpr
    (((isSupportedOn_opSupport A).mono Finset.subset_union_left).mul
      ((isSupportedOn_opSupport B).mono Finset.subset_union_right))

/-- The weight of a product is at most the sum of the weights. -/
theorem opWeight_mul_le [∀ i, Fintype (X i)] (A B : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (A * B).opWeight ≤ A.opWeight + B.opWeight :=
  (Finset.card_le_card (opSupport_mul_subset A B)).trans (Finset.card_union_le _ _)

@[simp]
theorem opWeight_one [∀ i, DecidableEq (X i)] :
    (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ).opWeight = 0 :=
  Nat.le_zero.mp ((isSupportedOn_one (∅ : Finset ι)).opWeight_le.trans (by simp))

/-- An operator has empty least support exactly when it is a scalar multiple of the
identity. -/
theorem opSupport_eq_empty_iff [∀ i, DecidableEq (X i)] {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} :
    A.opSupport = ∅ ↔ ∃ c : ℂ, A = c • 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hA := isSupportedOn_opSupport A
    rw [h] at hA
    obtain ⟨K, rfl⟩ := isSupportedOn_iff_exists_placeOn.mp hA
    have : Subsingleton (∀ i : {i // i ∈ (∅ : Finset ι)}, X i) :=
      ⟨fun a b ↦ funext fun i ↦ absurd i.property (Finset.notMem_empty _)⟩
    let x : ∀ i : {i // i ∈ (∅ : Finset ι)}, X i :=
      fun i ↦ absurd i.property (Finset.notMem_empty _)
    refine ⟨K x x, ?_⟩
    rw [← placeOn_one ∅, ← placeOn_smul]
    congr 1
    ext a b
    rw [Subsingleton.elim a x, Subsingleton.elim b x]
    simp
  · rw [hc]
    exact Finset.subset_empty.mp (opSupport_subset_iff.mpr ((isSupportedOn_one ∅).smul c))

end Weight

end Matrix

section SiteErrors

variable [Fintype ι] [DecidableEq ι]

/-- The space of `t`-site errors on the register `X`: the sums of operators each of which is
supported on some set of at most `t` sites, the sets being allowed to differ from term to term
(Gottesman, Definition 1.9, p. 18). For the register of the qubits `ι` these are the
`t`-qubit errors. -/
def siteErrors (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (t : ℕ) :
    Submodule ℂ (Matrix (∀ i, X i) (∀ i, X i) ℂ) :=
  ⨆ S : {S : Finset ι // S.card ≤ t},
    Subalgebra.toSubmodule (supportedOperators X S).toSubalgebra

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem Matrix.IsSupportedOn.mem_siteErrors {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S : Finset ι} {t : ℕ} (hA : A.IsSupportedOn S) (hS : S.card ≤ t) : A ∈ siteErrors X t :=
  Submodule.mem_iSup_of_mem (⟨S, hS⟩ : {S : Finset ι // S.card ≤ t}) hA

/-- An operator of weight at most `t` is a `t`-site error. -/
theorem mem_siteErrors_of_opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hA : A.opWeight ≤ t) : A ∈ siteErrors X t :=
  (isSupportedOn_opSupport A).mem_siteErrors hA

/-- The `t`-site errors are the span of the operators of weight at most `t`. -/
theorem siteErrors_eq_span (t : ℕ) :
    siteErrors X t = Submodule.span ℂ {A : Matrix (∀ i, X i) (∀ i, X i) ℂ | A.opWeight ≤ t} := by
  refine le_antisymm (iSup_le fun S A hA ↦ ?_) (Submodule.span_le.mpr fun A hA ↦ ?_)
  · exact Submodule.subset_span (Matrix.IsSupportedOn.opWeight_le hA |>.trans S.property)
  · exact mem_siteErrors_of_opWeight_le hA

theorem siteErrors_mono {s t : ℕ} (h : s ≤ t) : siteErrors X s ≤ siteErrors X t :=
  iSup_le fun S _ hA ↦ Matrix.IsSupportedOn.mem_siteErrors hA (S.property.trans h)

theorem one_mem_siteErrors (t : ℕ) : (1 : Matrix (∀ i, X i) (∀ i, X i) ℂ) ∈ siteErrors X t :=
  (isSupportedOn_one (∅ : Finset ι)).mem_siteErrors (by simp)

/-- The adjoint of a `t`-site error is a `t`-site error. -/
theorem conjTranspose_mem_siteErrors {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hA : A ∈ siteErrors X t) : Aᴴ ∈ siteErrors X t := by
  rw [siteErrors_eq_span] at hA ⊢
  induction hA using Submodule.span_induction with
  | mem A hA => exact Submodule.subset_span (by simpa using hA)
  | zero => simp
  | add A B _ _ hA hB => rw [conjTranspose_add]; exact add_mem hA hB
  | smul c A _ hA => rw [conjTranspose_smul]; exact Submodule.smul_mem _ _ hA

/-- If the register has at most `t` sites, every operator is a `t`-site error. -/
theorem siteErrors_eq_top {t : ℕ} (h : Fintype.card ι ≤ t) : siteErrors X t = ⊤ :=
  eq_top_iff.mpr fun A _ ↦ (isSupportedOn_univ A).mem_siteErrors (by rwa [Finset.card_univ])

/-- The product of an `s`-site error and a `t`-site error is an `(s + t)`-site error. -/
theorem mul_mem_siteErrors {A B : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s t : ℕ}
    (hA : A ∈ siteErrors X s) (hB : B ∈ siteErrors X t) : A * B ∈ siteErrors X (s + t) := by
  rw [siteErrors_eq_span] at *
  have h := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact (Matrix.opWeight_mul_le A B).trans (add_le_add hA hB)

/-- Every `(s + t)`-site error is a sum of products `Eᴴ * F` of an `s`-site error and a `t`-site
error. This is the fact behind the converse of Corollary 2.8: products of pairs of errors of
weight at most `t` span the errors of weight at most `2 t`
(Gottesman, Section 2.5.4, p. 38). -/
theorem siteErrors_add_le_span_mul (s t : ℕ) :
    siteErrors X (s + t) ≤ Submodule.span ℂ
      {G | ∃ E ∈ siteErrors X s, ∃ F ∈ siteErrors X t, G = Eᴴ * F} := by
  refine iSup_le fun S ↦ ?_
  rw [supportedOperators_eq_span_piKron, Submodule.span_le]
  rintro _ ⟨B, rfl⟩
  obtain ⟨S₁, hS₁, hcard⟩ := Finset.exists_subset_card_eq (min_le_right s S.val.card)
  have hS := S.property
  refine Submodule.subset_span ⟨(piKron fun i ↦ if i ∈ S₁ then B i else 1)ᴴ,
    (Matrix.isSupportedOn_piKron_ite S₁ B).conjTranspose.mem_siteErrors
      (hcard ▸ min_le_left _ _),
    piKron fun i ↦ if i ∈ S.val \ S₁ then B i else 1,
    (Matrix.isSupportedOn_piKron_ite _ B).mem_siteErrors
      (by rw [Finset.card_sdiff_of_subset hS₁]; omega), ?_⟩
  rw [conjTranspose_conjTranspose, piKron_mul]
  refine congrArg piKron (funext fun i ↦ ?_)
  by_cases h₁ : i ∈ S₁
  · simp [h₁, hS₁ h₁]
  · by_cases h : i ∈ S.val <;> simp [h₁, h]

end SiteErrors
