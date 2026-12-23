/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Bondy's theorem

**Theorem** (`Bondy.exists_injOn_erase`). Let `𝒜` be a family of at most `n` distinct subsets of
an `n`-element set `ι`. Then some point `x` can be deleted from every member of `𝒜` and the sets
remain distinct. Equivalently: `m ≤ n` distinct binary words of length `n` stay distinct after
puncturing a suitable coordinate.

**Proof** (linear algebra over `𝔽₂`). Suppose every point `x` fails, so that some
`A ≠ A'` in `𝒜` differ exactly in `x`: `1_A + 1_A' = e_x` in `𝔽₂^ι`. Fix `A₀ ∈ 𝒜`; then
`e_x = (1_A + 1_A₀) + (1_A' + 1_A₀)` lies in the span of the at most `m - 1` vectors
`1_A + 1_A₀`. So `n` independent vectors lie in a space of dimension at most `m - 1 < n`.

## References

* J. A. Bondy, *Induced subsets*, J. Combin. Theory Ser. B 12 (1972).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, Exercise 2.1.6.
-/

open Finset

namespace Bondy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator vector of a set, over `𝔽₂`. -/
def ind (A : Finset ι) : ι → ZMod 2 := fun x => if x ∈ A then 1 else 0

omit [Fintype ι] in
/-- Two distinct sets that agree after deleting `x` differ exactly in `x`. -/
theorem ind_sub_eq_single {A B : Finset ι} {x : ι} (hAB : A ≠ B) (h : A.erase x = B.erase x) :
    ind A - ind B = Pi.single x 1 := by
  have hy : ∀ y, y ≠ x → (y ∈ A ↔ y ∈ B) := fun y hyx => by
    have := congrArg (y ∈ ·) h
    simpa [mem_erase, hyx] using this
  have hx : ¬ (x ∈ A ↔ x ∈ B) := fun hx => hAB (ext fun y => by
    by_cases hyx : y = x
    · subst hyx; exact hx
    · exact hy y hyx)
  funext y
  by_cases hyx : y = x
  · subst hyx
    simp only [ind, Pi.sub_apply, Pi.single_eq_same]
    by_cases hA : y ∈ A <;> by_cases hB : y ∈ B <;> simp_all
  · simp only [ind, Pi.sub_apply, Pi.single_eq_of_ne hyx, (hy y hyx)]
    split_ifs <;> simp

/-- **Bondy's theorem.** At most `n` distinct subsets of an `n`-set stay distinct after deleting
a suitable point from all of them. -/
theorem exists_injOn_erase [Nonempty ι] (𝒜 : Finset (Finset ι)) (h𝒜 : #𝒜 ≤ Fintype.card ι) :
    ∃ x : ι, Set.InjOn (fun A : Finset ι => A.erase x) 𝒜 := by
  rcases 𝒜.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · exact ⟨Classical.arbitrary ι, by simp⟩
  by_contra hcon
  push Not at hcon
  -- the span of the differences `1_A - 1_A₀`
  set W : Submodule (ZMod 2) (ι → ZMod 2) :=
    Submodule.span (ZMod 2) (((𝒜.erase A₀).image fun A => ind A - ind A₀ : Finset _) : Set _)
  have hmem : ∀ A ∈ 𝒜, ind A - ind A₀ ∈ W := by
    intro A hA
    by_cases hAA : A = A₀
    · subst hAA; simp
    · exact Submodule.subset_span (by
        simp only [coe_image, Set.mem_image, mem_coe, mem_erase]
        exact ⟨A, ⟨hAA, hA⟩, rfl⟩)
  have htop : W = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← (Pi.basisFun (ZMod 2) ι).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx := hcon x
    simp only [Set.InjOn, mem_coe, not_forall, exists_prop] at hx
    obtain ⟨A, hA, B, hB, hAB, hne⟩ := hx
    have := ind_sub_eq_single hne hAB
    rw [Pi.basisFun_apply, ← this,
      show ind A - ind B = (ind A - ind A₀) - (ind B - ind A₀) by abel]
    exact W.sub_mem (hmem A hA) (hmem B hB)
  have hle := finrank_span_finset_le_card
    (R := ZMod 2) (M := ι → ZMod 2) ((𝒜.erase A₀).image fun A => ind A - ind A₀)
  rw [Set.finrank] at hle
  change Module.finrank (ZMod 2) W ≤ _ at hle
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle
  have h1 := card_image_le (s := 𝒜.erase A₀) (f := fun A => ind A - ind A₀)
  rw [card_erase_of_mem hA₀] at h1
  have := card_pos.2 ⟨A₀, hA₀⟩
  omega

end Bondy
