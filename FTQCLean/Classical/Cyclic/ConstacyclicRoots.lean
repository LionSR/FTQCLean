/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.Constacyclic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Lifts

/-!
# Constacyclic codes defined by their roots

Let `L` be a finite field with `Q` elements and `M ⊇ L` a field extension.

**Galois descent.** An element `x ∈ M` with `x^Q = x` lies in `L`
(`ConstacyclicCode.mem_range_of_pow_card`): the `Q` elements of `L` already fill all roots of
`X^Q - X`. Consequently, if a finite set `S ⊆ M` is closed under `x ↦ x^Q` and `M` is finite, the
polynomial `∏_{x ∈ S} (X - x)` has coefficients in `L` (`ConstacyclicCode.exists_map_eq_prod`):
Frobenius permutes its roots, so it fixes every coefficient.

**Codes by roots.** If a monic divisor `g ∈ L[X]` of `X^n - λ` factors over `M` as
`∏_{x ∈ S} (X - x)`, then a word lies in the constacyclic code `gen g` iff its polynomial vanishes
on `S` (`ConstacyclicCode.mem_gen_iff_roots`), and the code has dimension `n - |S|`
(`ConstacyclicCode.finrank_gen_of_roots`).

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, §4.4.
* R. Lidl and H. Niederreiter, *Finite Fields*, Theorem 2.14.
-/

open Polynomial Finset Module

namespace ConstacyclicCode

open CyclicCode (toPoly)

section Descent

variable {L M : Type*} [Field L] [Fintype L] [Field M] [Algebra L M]

/-- **Fixed points of Frobenius lie in the base field.** -/
theorem mem_range_of_pow_card {x : M} (hx : x ^ Fintype.card L = x) :
    x ∈ Set.range (algebraMap L M) := by
  classical
  by_contra hne
  have hq : 1 < Fintype.card L := Fintype.one_lt_card
  set P : M[X] := X ^ Fintype.card L - X
  have hP : P.natDegree = Fintype.card L := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hP0 : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hP
    omega
  set T : Finset M := insert x (univ.image (algebraMap L M))
  have hT : #T = Fintype.card L + 1 := by
    rw [card_insert_of_notMem, card_image_of_injective _ (algebraMap L M).injective, card_univ]
    simpa using hne
  have hsub : T.val ⊆ P.roots := by
    intro y hy
    rw [mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hx
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy
      rw [← map_pow, FiniteField.pow_card]
  have := card_le_degree_of_subset_roots hsub
  omega

variable [Finite M]

/-- **Galois descent of root products.** If `S ⊆ M` is closed under `x ↦ x^Q`, then
`∏_{x ∈ S} (X - x)` is the image of a monic polynomial over `L`. -/
theorem exists_map_eq_prod {S : Finset M} (hS : ∀ x ∈ S, x ^ Fintype.card L ∈ S) :
    ∃ g : L[X], g.Monic ∧ g.map (algebraMap L M) = ∏ x ∈ S, (X - C x) := by
  classical
  set φ := FiniteField.frobeniusAlgEquivOfAlgebraic L M
  have hφ : ∀ x, φ x = x ^ Fintype.card L := fun x => rfl
  set G : M[X] := ∏ x ∈ S, (X - C x)
  have himage : S.image φ = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      rw [hφ]
      exact hS x hx
    · rw [card_image_of_injective _ φ.injective]
  have hfix : G.map (φ : M →+* M) = G := by
    simp only [G, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [← himage]
    rw [prod_image fun x _ y _ h => φ.injective h]
    rfl
  have hlifts : G ∈ lifts (algebraMap L M) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    apply mem_range_of_pow_card
    rw [← hφ]
    have := congrArg (fun p => p.coeff i) hfix
    rw [coeff_map] at this
    exact this
  have hmon : G.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_degree_eq_and_monic hlifts hmon
  exact ⟨g, hgm, hg⟩

end Descent

section Roots

variable {L M : Type*} [Field L] [Field M] [Algebra L M] {n : ℕ} [NeZero n]

/-- **Codewords are the words vanishing on the roots of the generator.** -/
theorem mem_gen_iff_roots {lam : L} {g : L[X]} (hg : g.Monic) (hdvd : g ∣ modulus n lam)
    {S : Finset M} (hgS : g.map (algebraMap L M) = ∏ x ∈ S, (X - C x)) {c : ZMod n → L} :
    c ∈ gen n lam g ↔ ∀ x ∈ S, aeval x (toPoly L c) = 0 := by
  conv_lhs => rw [← cfold_toPoly lam c]
  rw [cfold_mem_gen_iff hdvd, ← map_dvd_map (algebraMap L M) (algebraMap L M).injective hg, hgS,
    Finset.prod_eq_multiset_prod]
  set p := (toPoly L c).map (algebraMap L M)
  have hev : ∀ x, aeval x (toPoly L c) = p.eval x := fun x => by
    rw [aeval_def, eval₂_eq_eval_map]
  simp only [hev]
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hp, Multiset.le_iff_subset S.nodup]
  constructor
  · intro h x hx
    exact (mem_roots hp).1 (h hx)
  · intro h x hx
    exact (mem_roots hp).2 (h x hx)

/-- **Dimension of a constacyclic code from its roots**: `n - |S|`. -/
theorem finrank_gen_of_roots {lam : L} {g : L[X]} (hg : g.Monic) (hdvd : g ∣ modulus n lam)
    {S : Finset M} (hgS : g.map (algebraMap L M) = ∏ x ∈ S, (X - C x)) :
    finrank L (gen n lam g) = n - #S := by
  rw [finrank_gen hg hdvd]
  have h1 : (g.map (algebraMap L M)).natDegree = g.natDegree := natDegree_map _
  rw [hgS, natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x] at h1
  simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one] at h1
  rw [← h1]

end Roots

end ConstacyclicCode
