/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.ManyBody.Sites.LeastSupport
import QICLean.ManyBody.Sites.Placement.Basic
import QICLean.ManyBody.Sites.RegionMatrix

/-!
# Support and weight of an operator on a register

An operator on a register (a system of sites `V` with basis types `X v`) is *supported on* a set
`S` of sites when it acts as the identity outside `S`, that is, when it has the form `K ⊗ 1` for
an operator `K` on the sites of `S`. The predicate is QICLean's `ManyBody.IsSupportedOn`, the
operators supported on `S` form QICLean's `*`-subalgebra `ManyBody.supportedOperators X S`, the
least support and the weight are QICLean's `Matrix.opSupport` and `Matrix.opWeight`, and the
sums of operators of weight at most `t` are QICLean's `ManyBody.weightAtMostOperators X t`
(`QICLean/ManyBody/Sites/LeastSupport.lean`); the last are the `t`-site errors of Gottesman.
This file keeps the identity lemma that QICLean states only privately.

This is the notion "`A` has support on the sites of `S`" (Gottesman, Definition 1.9, p. 18).

**Book ambiguity:** Definition 1.9 says that an operator "has weight `t`" when it is the
tensor product of the identity on `n - t` sites with a matrix on the remaining `t` sites, which
makes "weight `t`" a monotone property, and then uses "the weight" for the least such `t`.
Here `ManyBody.IsSupportedOn` is the monotone notion and `Matrix.opWeight` is the least value.

Source: Gottesman, Definition 1.9 (p. 18) and Section 2.4.2 (registers, p. 32).

## Main statements

* `ManyBody.isSupportedOn_one`: the identity is supported on every set of sites.
* `ManyBody.isSupportedOn_place`, `ManyBody.isSupportedOn_iff_exists_place`,
  `ManyBody.isSupportedOn_piKronecker_ite`: placed and product operators.
-/

open Matrix ManyBody

variable {ι : Type*} {X : ι → Type*}

namespace ManyBody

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
  simp only [Matrix.one_apply, h]

/-- **Operators supported on disjoint sets of sites commute**, in the form `A * B = B * A`
(QICLean's `ManyBody.commute_of_mem_supportedOperators_of_disjoint`). -/
theorem IsSupportedOn.commute_of_disjoint [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]
    {A B : Matrix (Config X) (Config X) ℂ} {S T : Finset ι} (hA : IsSupportedOn A S)
    (hB : IsSupportedOn B T) (hST : Disjoint S T) : A * B = B * A :=
  by classical exact (commute_of_mem_supportedOperators_of_disjoint (X := X) hA hB hST).eq

/-- A placed operator `place S K` is supported on `S`. -/
theorem isSupportedOn_place [Fintype ι] [DecidableEq ι] [∀ i, Finite (X i)]
    [∀ i, DecidableEq (X i)] (S : Finset ι)
    (K : Matrix (RegionConfig X S) (RegionConfig X S) ℂ) : IsSupportedOn (place S K) S := by
  have := fun i ↦ Fintype.ofFinite (X i)
  exact place_mem_supportedOperators K

/-- An operator is supported on `S` exactly when it is placed on `S`. -/
theorem isSupportedOn_iff_exists_place [Fintype ι] [DecidableEq ι] [∀ i, Finite (X i)]
    [∀ i, DecidableEq (X i)]
    {A : Matrix (Config X) (Config X) ℂ} {S : Finset ι} :
    IsSupportedOn A S ↔ ∃ K, A = place S K := by
  have := fun i ↦ Fintype.ofFinite (X i)
  exact ⟨fun hA ↦ exists_eq_place_of_mem_supportedOperators hA,
    fun ⟨K, hK⟩ ↦ hK ▸ place_mem_supportedOperators K⟩

/-- A product operator that is the identity outside `S` is supported on `S`. -/
theorem isSupportedOn_piKronecker_ite [Fintype ι] [DecidableEq ι] [∀ i, Finite (X i)]
    [∀ i, DecidableEq (X i)]
    (S : Finset ι) (B : ∀ i, Matrix (X i) (X i) ℂ) :
    IsSupportedOn (piKronecker fun i ↦ if i ∈ S then B i else 1) S := by
  have := fun i ↦ Fintype.ofFinite (X i)
  exact piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right_iff.2 fun h ↦ absurd h hi

end ManyBody
