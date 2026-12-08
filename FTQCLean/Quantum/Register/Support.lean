/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.PiKronecker
import FTQCLean.Quantum.Register.RegionMatrix
import QICLean.ManyBody.Sites.Placement.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Support and weight of an operator on a register

An operator on a register (a system of sites `V` with basis types `X v`) is *supported on* a set
`S` of sites when it acts as the identity outside `S`, that is, when it has the form `K ⊗ 1` for
an operator `K` on the sites of `S`. The predicate is QICLean's `ManyBody.IsSupportedOn`, and the
operators supported on `S` form QICLean's `*`-subalgebra `ManyBody.supportedOperators X S`.
Supports are closed under intersection, and therefore every operator has a least support. The
*weight* of an operator is the number of sites in its least support, equivalently the least size
of a set on which it is supported. A *`t`-site error* is a sum of operators of weight at most `t`.

This is the notion "`A` has support on the sites of `S`" (Gottesman, Definition 1.9, p. 18).

**Book ambiguity:** Definition 1.9 says that an operator "has weight `t`" when it is the
tensor product of the identity on `n - t` sites with a matrix on the remaining `t` sites, which
makes "weight `t`" a monotone property, and then uses "the weight" for the least such `t`.
Here `ManyBody.IsSupportedOn` is the monotone notion and `Matrix.opWeight` is the least value.

Everything in this file is generic and is to move upstream to QICLean: the closure lemmas of
`ManyBody.IsSupportedOn` and the relabelling lemma to `QICLean/ManyBody/Sites/Support.lean`, the
least support, the weight and the `t`-site errors to a new file
`QICLean/ManyBody/Sites/LeastSupport.lean`.

Source: Gottesman, Definition 1.9 (p. 18) and Section 2.4.2 (registers, p. 32).

## Main definitions

* `Matrix.opSupport A`: the least set of sites on which `A` is supported.
* `Matrix.opWeight A`: the weight of `A`, the number of sites of its least support.
* `siteErrors X t`: the subspace of `t`-site errors, spanned by the operators of weight at
  most `t`.

## Main statements

* `ManyBody.IsSupportedOn.inter`: an operator supported on `S` and on `T` is supported on
  `S ∩ T`.
* `ManyBody.IsSupportedOn.submatrix_equiv`: relabelling the sites moves the support along.
* `Matrix.opSupport_subset_iff`: `A` is supported on `S` exactly when `S` contains the least
  support of `A`.
* `Matrix.opWeight_le_iff`: weight at most `t` means supported on some set of at most `t`
  sites.
* `Matrix.opWeight_mul_le`: the weight of a product is at most the sum of the weights.
* `Matrix.opSupport_eq_empty_iff`: the operators of weight `0` are the scalars.
* `mul_mem_siteErrors`, `siteErrors_add_le_span_mul`: products of an `s`-site error and a
  `t`-site error are `(s + t)`-site errors, and span them.
-/

open Matrix ManyBody

variable {ι : Type*} {X : ι → Type*}

namespace ManyBody

namespace IsSupportedOn

variable {A B : Matrix (Config X) (Config X) ℂ} {S T : Finset ι}

/-- Entries of a supported operator between configurations that differ outside the support
vanish. -/
theorem apply_eq_zero (hA : IsSupportedOn A S) {σ τ : Config X} {v : ι} (hv : v ∉ S)
    (hne : σ v ≠ τ v) : A σ τ = 0 :=
  hA.1 σ τ ⟨v, hv, hne⟩

/-- **Intersection of supports.** An operator supported on `S` and on `T` is supported on
`S ∩ T`. -/
theorem inter [DecidableEq ι] (hS : IsSupportedOn A S) (hT : IsSupportedOn A T) :
    IsSupportedOn A (S ∩ T) := by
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

theorem zero (S : Finset ι) : IsSupportedOn (0 : Matrix (Config X) (Config X) ℂ) S :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ _ ↦ rfl⟩

theorem add (hA : IsSupportedOn A S) (hB : IsSupportedOn B S) : IsSupportedOn (A + B) S := by
  refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.add_apply, hA.1 σ τ h, hB.1 σ τ h, add_zero]
  · rw [Matrix.add_apply, Matrix.add_apply, hA.2 σ τ σ' τ' h1 h2 h3 h4, hB.2 σ τ σ' τ' h1 h2 h3 h4]

theorem smul (c : ℂ) (hA : IsSupportedOn A S) : IsSupportedOn (c • A) S := by
  refine ⟨fun σ τ h ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [Matrix.smul_apply, hA.1 σ τ h, smul_zero]
  · rw [Matrix.smul_apply, Matrix.smul_apply, hA.2 σ τ σ' τ' h1 h2 h3 h4]

theorem neg (hA : IsSupportedOn A S) : IsSupportedOn (-A) S := by
  simpa using hA.smul (-1)

theorem sub (hA : IsSupportedOn A S) (hB : IsSupportedOn B S) : IsSupportedOn (A - B) S := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

/-- The adjoint of an operator supported on `S` is supported on `S`. -/
theorem conjTranspose (hA : IsSupportedOn A S) : IsSupportedOn Aᴴ S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · rw [conjTranspose_apply, hA.1 τ σ ⟨v, hv, hne.symm⟩, star_zero]
  · rw [conjTranspose_apply, conjTranspose_apply,
      hA.2 τ σ τ' σ' h2 h1 (fun v hv ↦ (h3 v hv).symm) fun v hv ↦ (h4 v hv).symm]

/-- **Relabelling the sites.** If `A` is supported on `S`, then the operator obtained by moving
the site `i` to `e i` is supported on the image of `S`. -/
theorem submatrix_equiv {κ α : Type*} {A : Matrix (ι → α) (ι → α) ℂ} {S : Finset ι}
    (hA : IsSupportedOn A S) (e : ι ≃ κ) :
    IsSupportedOn (A.submatrix (· ∘ e) (· ∘ e) : Matrix (κ → α) (κ → α) ℂ)
      (S.map e.toEmbedding) := by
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

/-- An operator supported on the empty set of sites is a multiple of the identity: its entries
vanish off the diagonal and are constant on it. -/
theorem exists_eq_smul_one_of_empty [Fintype ι] [∀ i, DecidableEq (X i)] (hA : IsSupportedOn A ∅) :
    ∃ c : ℂ, A = c • 1 := by
  rcases isEmpty_or_nonempty (Config X) with h | ⟨⟨σ₀⟩⟩
  · exact ⟨0, ext fun σ ↦ (IsEmpty.false σ).elim⟩
  refine ⟨A σ₀ σ₀, ext fun σ τ ↦ ?_⟩
  by_cases hστ : σ = τ
  · subst hστ
    simpa using hA.2 σ σ σ₀ σ₀ (by simp) (by simp) (by simp) (by simp)
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hστ
    simp [hA.apply_eq_zero (Finset.notMem_empty v) hv, hστ]

end IsSupportedOn

/-- The identity is supported on every set of sites. -/
theorem isSupportedOn_one [Fintype ι] [∀ i, DecidableEq (X i)] (S : Finset ι) :
    IsSupportedOn (1 : Matrix (Config X) (Config X) ℂ) S := by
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
  simp only [one_apply, h]

/-- Every operator is supported on the set of all sites. -/
theorem isSupportedOn_univ [Fintype ι] (A : Matrix (Config X) (Config X) ℂ) :
    IsSupportedOn A Finset.univ := by
  refine ⟨fun σ τ ⟨v, hv, _⟩ ↦ absurd (Finset.mem_univ v) hv, fun σ τ σ' τ' h1 h2 _ _ ↦ ?_⟩
  rw [funext fun v ↦ h1 v (Finset.mem_univ v), funext fun v ↦ h2 v (Finset.mem_univ v)]

section Place

variable [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)]

/-- The operator `(⨂_{i ∈ S} L i) ⊗ 1` is the product operator whose factor is `L i` on `S` and
the identity off `S`. -/
theorem place_piKronecker (S : Finset ι) (L : ∀ i : {i // i ∈ S}, Matrix (X i) (X i) ℂ) :
    place S (piKronecker L) = piKronecker fun i ↦ if h : i ∈ S then L ⟨i, h⟩ else 1 := by
  rw [piKronecker_eq_place (D := S) _ fun i hi ↦ dite_eq_right hi]
  congr 2
  funext i
  simp

end Place

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

theorem supportedOperators_inter (S T : Finset ι) :
    supportedOperators X (S ∩ T) = supportedOperators X S ⊓ supportedOperators X T :=
  le_antisymm
    (le_inf (supportedOperators_mono Finset.inter_subset_left)
      (supportedOperators_mono Finset.inter_subset_right))
    fun _ hA ↦ IsSupportedOn.inter hA.1 hA.2

end ManyBody

namespace Matrix

section Weight

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- The least set of sites on which the operator `A` is supported: the intersection of all
its supports. -/
noncomputable def opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) : Finset ι :=
  (Finset.univ.filter fun S : Finset ι ↦ IsSupportedOn A S).inf id

/-- Every operator is supported on its least support. -/
theorem isSupportedOn_opSupport (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    IsSupportedOn A A.opSupport := by
  classical
  unfold opSupport
  refine Finset.inf_induction ?_ (fun S hS T hT ↦ hS.inter hT) fun S hS ↦ ?_
  · exact isSupportedOn_univ A
  · exact (Finset.mem_filter.mp hS).2

/-- `A` is supported on `S` exactly when `S` contains the least support of `A`. -/
theorem opSupport_subset_iff {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {S : Finset ι} :
    A.opSupport ⊆ S ↔ IsSupportedOn A S := by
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
    A.opWeight ≤ t ↔ ∃ S : Finset ι, S.card ≤ t ∧ IsSupportedOn A S :=
  ⟨fun h ↦ ⟨A.opSupport, h, isSupportedOn_opSupport A⟩,
    fun ⟨_, hS, hA⟩ ↦ (Finset.card_le_card (opSupport_subset_iff.mpr hA)).trans hS⟩

theorem _root_.ManyBody.IsSupportedOn.opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S : Finset ι} (hA : IsSupportedOn A S) : A.opWeight ≤ S.card :=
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
    exact hA.exists_eq_smul_one_of_empty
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

theorem ManyBody.IsSupportedOn.mem_siteErrors {A : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {S : Finset ι} {t : ℕ} (hA : IsSupportedOn A S) (hS : S.card ≤ t) : A ∈ siteErrors X t :=
  Submodule.mem_iSup_of_mem (⟨S, hS⟩ : {S : Finset ι // S.card ≤ t}) hA

/-- An operator of weight at most `t` is a `t`-site error. -/
theorem mem_siteErrors_of_opWeight_le {A : Matrix (∀ i, X i) (∀ i, X i) ℂ} {t : ℕ}
    (hA : A.opWeight ≤ t) : A ∈ siteErrors X t :=
  (isSupportedOn_opSupport A).mem_siteErrors hA

/-- The `t`-site errors are the span of the operators of weight at most `t`. -/
theorem siteErrors_eq_span (t : ℕ) :
    siteErrors X t = Submodule.span ℂ {A : Matrix (∀ i, X i) (∀ i, X i) ℂ | A.opWeight ≤ t} := by
  refine le_antisymm (iSup_le fun S A hA ↦ ?_) (Submodule.span_le.mpr fun A hA ↦ ?_)
  · exact Submodule.subset_span (IsSupportedOn.opWeight_le hA |>.trans S.2)
  · exact mem_siteErrors_of_opWeight_le hA

theorem siteErrors_mono {s t : ℕ} (h : s ≤ t) : siteErrors X s ≤ siteErrors X t :=
  iSup_le fun S _ hA ↦ IsSupportedOn.mem_siteErrors hA (S.2.trans h)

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
  rw [supportedOperators_toSubmodule_eq_span, Submodule.span_le]
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨S₁, hS₁, hcard⟩ := Finset.exists_subset_card_eq (min_le_right s S.1.card)
  have hS := S.2
  refine Submodule.subset_span ⟨(piKronecker fun i ↦ if i ∈ S₁ then B i else 1)ᴴ,
    IsSupportedOn.conjTranspose (piKronecker_mem_supportedOperators fun i hi ↦ ite_eq_right hi)
      |>.mem_siteErrors (hcard ▸ min_le_left _ _),
    piKronecker fun i ↦ if i ∈ S.1 \ S₁ then B i else 1,
    IsSupportedOn.mem_siteErrors (piKronecker_mem_supportedOperators fun i hi ↦ ite_eq_right hi)
      (by rw [Finset.card_sdiff_of_subset hS₁]; omega), ?_⟩
  rw [conjTranspose_conjTranspose, piKronecker_mul]
  refine congrArg piKronecker (funext fun i ↦ ?_)
  by_cases h₁ : i ∈ S₁
  · simp [h₁, hS₁ h₁]
  · by_cases h : i ∈ S.1
    · simp [h₁, h]
    · simp [h₁, h, hB i h]

end SiteErrors
