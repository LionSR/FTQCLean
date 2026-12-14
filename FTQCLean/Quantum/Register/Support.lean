/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Algebra.Kronecker.PiKronecker
import QICLean.ManyBody.Sites.LeastSupport
import QICLean.ManyBody.Sites.Placement.RegionMatrixPlace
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

end ManyBody
