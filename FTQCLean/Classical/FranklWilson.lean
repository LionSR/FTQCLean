/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Init
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# The Frankl–Wilson bound for `L`-intersecting families

**Theorem** (`FranklWilson.card_le`). Let `L` be a set of `s` natural numbers and `F` a family of
subsets of an `n`-set such that `|A ∩ B| ∈ L` for all distinct `A, B ∈ F`. Then
`|F| ≤ #{S : |S| ≤ s} = ∑_{i ≤ s} C(n, i)` (`FranklWilson.card_le_sum_choose`).

**Proof** (the polynomial method). View functions on subsets `X` as functions on the cube. For
`A ∈ F` put

`f_A(X) = ∏_{l ∈ L, l < |A|} (|A ∩ X| - l)`.

* `f_A(A) ≠ 0`, while `f_A(B) = 0` for `B ≠ A` with `|B| ≤ |A|`: then `|A ∩ B| < |A|` lies in `L`.
  Evaluating a vanishing combination at a member of least size with nonzero coefficient shows
  that the `f_A` are linearly independent (`FranklWilson.linearIndependent`).
* `|A ∩ X| = ∑_{i ∈ A} [i ∈ X]` and `[i ∈ X] [S ⊆ X] = [S ∪ {i} ⊆ X]`, so each `f_A` lies in the
  span of the indicators `X ↦ [S ⊆ X]` with `|S| ≤ s` (`FranklWilson.f_mem`).

**Oddtown** (`FranklWilson.oddtown`). A family of odd-size sets with pairwise even intersections
has at most `n` members: the characteristic vectors over `𝔽₂` are orthonormal.

## References

* P. Frankl and R. M. Wilson, *Intersection theorems with geometric consequences*,
  Combinatorica 1 (1981).
* L. Babai and P. Frankl, *Linear Algebra Methods in Combinatorics*, Ch. 5.
-/

open Finset Module

namespace FranklWilson

variable {ι : Type*} [DecidableEq ι]

/-- The indicator `X ↦ [S ⊆ X]` of the sets containing `S`. -/
def mono (S : Finset ι) : Finset ι → ℚ := fun X => if S ⊆ X then 1 else 0

/-- The span of the `[S ⊆ X]` with `|S| ≤ d`. -/
noncomputable def V (ι : Type*) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Submodule ℚ (Finset ι → ℚ) :=
  Submodule.span ℚ ↑((univ.filter fun S : Finset ι => #S ≤ d).image mono)

theorem mono_mem [Fintype ι] {S : Finset ι} {d : ℕ} (hS : #S ≤ d) : mono S ∈ V ι d :=
  Submodule.subset_span (mem_coe.2 (mem_image.2 ⟨S, by simp [hS], rfl⟩))

theorem V_mono [Fintype ι] {d e : ℕ} (hde : d ≤ e) : V ι d ≤ V ι e := by
  refine Submodule.span_le.2 fun g hg => ?_
  obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_coe.1 hg)
  exact mono_mem ((mem_filter.1 hS).2.trans hde)

theorem card_inter_eq_sum (A X : Finset ι) :
    ((#(A ∩ X) : ℕ) : ℚ) = ∑ i ∈ A, if i ∈ X then (1 : ℚ) else 0 := by
  rw [← filter_mem_eq_inter, card_filter]
  push_cast
  rfl

/-- **Multiplying by a linear form raises the degree by one.** -/
theorem mul_mem [Fintype ι] {d : ℕ} {g : Finset ι → ℚ} (hg : g ∈ V ι d) (A : Finset ι) (l : ℚ) :
    (fun X => ((#(A ∩ X) : ℕ) - l) * g X) ∈ V ι (d + 1) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S, hS, rfl⟩ := mem_image.1 (mem_coe.1 hg)
    have hS' : #S ≤ d := (mem_filter.1 hS).2
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * mono S X) =
        (∑ i ∈ A, mono (insert i S)) - l • mono S := by
      funext X
      simp only [card_inter_eq_sum, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [mono, insert_subset_iff]
      by_cases hi : i ∈ X <;> by_cases hSX : S ⊆ X <;> simp [hi, hSX]
    rw [this]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => mono_mem ?_)
      (Submodule.smul_mem _ _ (V_mono (Nat.le_succ d) (mono_mem hS')))
    exact (card_insert_le i S).trans (by omega)
  | zero =>
    have : (fun X => (((#(A ∩ X) : ℕ) : ℚ) - l) * (0 : Finset ι → ℚ) X) = 0 := by
      funext X
      simp
    rw [this]
    exact (V ι (d + 1)).zero_mem
  | add g h _ _ hg hh =>
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * (g + h) X) =
        (fun X => ((#(A ∩ X) : ℕ) - l) * g X) + fun X => ((#(A ∩ X) : ℕ) - l) * h X := by
      funext X
      simp only [Pi.add_apply]
      ring
    rw [this]
    exact Submodule.add_mem _ hg hh
  | smul a g _ hg =>
    have : (fun X => ((#(A ∩ X) : ℕ) - l) * (a • g) X) =
        a • fun X => ((#(A ∩ X) : ℕ) - l) * g X := by
      funext X
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ hg

/-- The polynomial `f_A(X) = ∏_{l ∈ L, l < |A|} (|A ∩ X| - l)`. -/
def f (L : Finset ℕ) (A : Finset ι) : Finset ι → ℚ :=
  fun X => ∏ l ∈ L.filter (· < #A), (((#(A ∩ X) : ℕ) : ℚ) - l)

theorem prod_mem [Fintype ι] (A : Finset ι) (M : Finset ℕ) :
    (fun X => ∏ l ∈ M, (((#(A ∩ X) : ℕ) : ℚ) - l)) ∈ V ι #M := by
  induction M using Finset.induction_on with
  | empty =>
    have : (fun X : Finset ι => ∏ l ∈ (∅ : Finset ℕ), (((#(A ∩ X) : ℕ) : ℚ) - l)) = mono ∅ := by
      funext X
      simp [mono]
    rw [this]
    exact mono_mem (by simp)
  | insert l M hl ih =>
    have : (fun X => ∏ l' ∈ insert l M, (((#(A ∩ X) : ℕ) : ℚ) - l')) =
        fun X => (((#(A ∩ X) : ℕ) : ℚ) - (l : ℚ)) * ∏ l' ∈ M, (((#(A ∩ X) : ℕ) : ℚ) - l') := by
      funext X
      rw [prod_insert hl]
    rw [this, card_insert_of_notMem hl]
    exact mul_mem ih A l

theorem f_mem [Fintype ι] (L : Finset ℕ) (A : Finset ι) : f L A ∈ V ι #L :=
  V_mono (card_filter_le _ _) (prod_mem A _)

theorem f_self_ne_zero (L : Finset ℕ) (A : Finset ι) : f L A A ≠ 0 := by
  simp only [f, inter_self]
  refine prod_ne_zero_iff.2 fun l hl => sub_ne_zero.2 ?_
  have := (mem_filter.1 hl).2
  exact_mod_cast this.ne'

theorem f_eq_zero {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) {A B : Finset ι} (hA : A ∈ F) (hB : B ∈ F)
    (hAB : A ≠ B) (hcard : #B ≤ #A) : f L A B = 0 := by
  refine prod_eq_zero (i := #(A ∩ B)) (mem_filter.2 ⟨hF A hA B hB hAB, ?_⟩) (sub_self _)
  by_contra h
  have hle : #A ≤ #(A ∩ B) := by omega
  have hsub : A ⊆ B := by
    have := eq_of_subset_of_card_le inter_subset_left hle
    rw [← this]
    exact inter_subset_right
  exact hAB (eq_of_subset_of_card_le hsub hcard)

/-- **The polynomials `f_A` are linearly independent.** -/
theorem linearIndependent {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    LinearIndependent ℚ fun A : F => f L A.1 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨A, hA, hmin⟩ := exists_min_image (univ.filter fun A : F => g A ≠ 0) (fun A => #A.1)
    (let ⟨A, hA⟩ := hne; ⟨A, by simp [hA]⟩)
  have hA0 : g A ≠ 0 := (mem_filter.1 hA).2
  have hev := congrFun hg A.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at hev
  · exact mul_ne_zero hA0 (f_self_ne_zero L A.1) hev
  · by_cases hgB : g B = 0
    · rw [hgB, zero_mul]
    · have hle := hmin B (by simp [hgB])
      rw [f_eq_zero hF B.2 A.2 (fun h => hBA (Subtype.ext h)) hle, mul_zero]

/-- **The Frankl–Wilson bound:** an `L`-intersecting family has at most `#{S : |S| ≤ |L|}`
members. -/
theorem card_le [Fintype ι] {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ #(univ.filter fun S : Finset ι => #S ≤ #L) := by
  have hli : LinearIndependent ℚ fun A : F => (⟨f L A.1, f_mem L A.1⟩ : V ι #L) :=
    LinearIndependent.of_comp (V ι #L).subtype (linearIndependent hF)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  have h2 : finrank ℚ (V ι #L) ≤ #((univ.filter fun S : Finset ι => #S ≤ #L).image mono) :=
    finrank_span_finset_le_card _
  exact h1.trans (h2.trans card_image_le)

omit [DecidableEq ι] in
theorem card_filter_card_le [Fintype ι] (s : ℕ) :
    #(univ.filter fun S : Finset ι => #S ≤ s) = ∑ i ∈ range (s + 1), (Fintype.card ι).choose i := by
  classical
  have : (univ.filter fun S : Finset ι => #S ≤ s) =
      (range (s + 1)).biUnion fun i => (univ : Finset ι).powersetCard i := by
    ext S
    simp [mem_powersetCard]
  rw [this, card_biUnion]
  · exact sum_congr rfl fun i _ => by rw [card_powersetCard, card_univ]
  · intro i _ j _ hij
    exact disjoint_left.2 fun S hi hj =>
      hij ((mem_powersetCard.1 hi).2.symm.trans (mem_powersetCard.1 hj).2)

/-- **The Frankl–Wilson bound** `|F| ≤ ∑_{i ≤ s} C(n, i)`. -/
theorem card_le_sum_choose [Fintype ι] {L : Finset ℕ} {F : Finset (Finset ι)}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ ∑ i ∈ range (#L + 1), (Fintype.card ι).choose i :=
  (card_le hF).trans (card_filter_card_le _).le

/-- **Nonuniform Fisher-type bound:** if all pairwise intersections have the same size, the family
has at most `n + 1` members. -/
theorem card_le_of_inter_eq [Fintype ι] {F : Finset (Finset ι)} {lam : ℕ}
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) = lam) : #F ≤ Fintype.card ι + 1 := by
  have := card_le_sum_choose (L := {lam}) (F := F) fun A hA B hB hAB => by
    simp [hF A hA B hB hAB]
  simpa [sum_range_succ, add_comm] using this

/-! ### Oddtown -/

/-- **Oddtown:** a family of odd-size sets with pairwise even intersections has at most `n`
members. -/
theorem oddtown [Fintype ι] {F : Finset (Finset ι)} (hodd : ∀ A ∈ F, #A % 2 = 1)
    (heven : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) % 2 = 0) : #F ≤ Fintype.card ι := by
  let v : F → ι → ZMod 2 := fun A i => if i ∈ A.1 then 1 else 0
  have hdot : ∀ A B : F, ∑ i, v A i * v B i = ((#(A.1 ∩ B.1) : ℕ) : ZMod 2) := by
    intro A B
    simp only [v, ite_zero_mul_ite_zero, mul_one]
    rw [sum_boole]
    congr 2
    ext i
    simp
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg A
    have h := congrArg (fun w : ι → ZMod 2 => ∑ i, w i * v A i) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
      sum_const_zero] at h
    simp only [sum_mul] at h
    rw [sum_comm] at h
    simp only [mul_assoc, ← mul_sum, hdot] at h
    rw [sum_eq_single A (fun B _ hBA => ?_) (by simp)] at h
    · have : ((#(A.1 ∩ A.1) : ℕ) : ZMod 2) = 1 := by
        rw [inter_self, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by simp,
          ZMod.natCast_eq_natCast_iff']
        simpa using hodd A.1 A.2
      rwa [this, mul_one] at h
    · rw [(ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero
        (heven B.1 B.2 A.1 A.2 fun h => hBA (Subtype.ext h))), mul_zero]
  have := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this

end FranklWilson
