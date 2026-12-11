/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The Frankl–Wilson theorem (nonuniform Ray-Chaudhuri–Wilson)

A family `F` of subsets of an `n`-set is **`L`-intersecting** if `|A ∩ B| ∈ L` for all distinct
`A, B ∈ F`.

**Theorem** (`FranklWilson.card_le`; Frankl–Wilson 1981). An `L`-intersecting family with
`|L| = s` has at most `∑_{k ≤ s} C(n, k)` members.

**Proof** (polynomial method). To `A ∈ F` attach the function on subsets
`f_A(x) = ∏_{ℓ ∈ L, ℓ < |A|} (|x ∩ A| - ℓ)`.
* Each `f_A` lies in the span of the `∑_{k ≤ s} C(n, k)` "multilinear monomials"
  `x ↦ [S ⊆ x]`, `|S| ≤ s` (`FranklWilson.fA_mem`): multiplying by `|x ∩ A| - c` raises the
  degree by one (`FranklWilson.mul_lin_mem`).
* The `f_A` are linearly independent (`FranklWilson.linearIndependent_fA`): `f_A(A) ≠ 0`, while
  `f_A(B) = 0` for `B ≠ A` with `|B| ≤ |A|` (then `|A ∩ B| ∈ L` and `|A ∩ B| < |A|`), so a
  dependency evaluated at a smallest set with nonzero coefficient is a contradiction.

## References

* P. Frankl, R. M. Wilson, *Intersection theorems with geometric consequences*, Combinatorica 1
  (1981).
* L. Babai, P. Frankl, *Linear Algebra Methods in Combinatorics*, §5.
-/

namespace FranklWilson

open Finset

variable {α : Type*} [DecidableEq α]

/-- The multilinear monomial `x ↦ [S ⊆ x]`. -/
def mono (S : Finset α) : Finset α → ℝ := fun x => if S ⊆ x then 1 else 0

/-- The span of the monomials of degree at most `s`. -/
noncomputable def Vs (s : ℕ) : Submodule ℝ (Finset α → ℝ) :=
  Submodule.span ℝ (Set.range fun S : {S : Finset α // S.card ≤ s} => mono S.1)

lemma mono_mem {s : ℕ} {S : Finset α} (hS : S.card ≤ s) : mono S ∈ Vs (α := α) s :=
  Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩

lemma Vs_mono {s t : ℕ} (h : s ≤ t) : Vs (α := α) s ≤ Vs t := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact mono_mem (hS.trans h)

/-- `|x ∩ A| · [S ⊆ x] = ∑_{a ∈ A} [S ∪ {a} ⊆ x]`. -/
lemma card_inter_mul_mono (A S x : Finset α) :
    ((x ∩ A).card : ℝ) * mono S x = ∑ a ∈ A, mono (insert a S) x := by
  have h1 : ∀ a, mono (insert a S) x = (if a ∈ x then 1 else 0) * mono S x := by
    intro a
    simp only [mono, insert_subset_iff]
    by_cases ha : a ∈ x <;> by_cases hS : S ⊆ x <;> simp [ha, hS]
  simp only [h1, ← sum_mul]
  congr 1
  rw [sum_boole, filter_mem_eq_inter, inter_comm]

/-- **Multiplying by a linear form raises the degree by one.** -/
theorem mul_lin_mem (A : Finset α) (c : ℝ) {s : ℕ} {f : Finset α → ℝ} (hf : f ∈ Vs s) :
    (fun x => (((x ∩ A).card : ℝ) - c) * f x) ∈ Vs (s + 1) := by
  unfold Vs at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨S, hS⟩, rfl⟩ := hf
    have heq : (fun x => (((x ∩ A).card : ℝ) - c) * mono S x) =
        ∑ a ∈ A, mono (insert a S) - c • mono S := by
      funext x
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        card_inter_mul_mono]
    rw [heq]
    refine (Vs (s + 1)).sub_mem ((Vs (s + 1)).sum_mem fun a _ => mono_mem ?_)
      ((Vs (s + 1)).smul_mem _ (Vs_mono (Nat.le_succ s) (mono_mem hS)))
    exact (card_insert_le a S).trans (by omega)
  | zero =>
    have : (fun x => (((x ∩ A).card : ℝ) - c) * (0 : Finset α → ℝ) x) = 0 := by funext x; simp
    rw [this]; exact (Vs (s + 1)).zero_mem
  | add f g _ _ hf hg =>
    have : (fun x => (((x ∩ A).card : ℝ) - c) * (f + g) x) =
        (fun x => (((x ∩ A).card : ℝ) - c) * f x) + fun x => (((x ∩ A).card : ℝ) - c) * g x := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hf hg
  | smul r f _ hf =>
    have : (fun x => (((x ∩ A).card : ℝ) - c) * (r • f) x) =
        r • fun x => (((x ∩ A).card : ℝ) - c) * f x := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact Submodule.smul_mem _ _ hf

/-- Products of `t` linear forms have degree at most `t`. -/
theorem prod_mem (A : Finset α) (L : Finset ℕ) :
    (fun x => ∏ l ∈ L, (((x ∩ A).card : ℝ) - l)) ∈ Vs (α := α) L.card := by
  induction L using Finset.induction_on with
  | empty =>
    have : (fun x : Finset α => ∏ l ∈ (∅ : Finset ℕ), (((x ∩ A).card : ℝ) - l)) = mono ∅ := by
      funext x; simp [mono]
    rw [this]; exact mono_mem (by simp)
  | insert l L hl ih =>
    simp only [prod_insert hl, card_insert_of_notMem hl]
    exact mul_lin_mem A l ih

/-- The polynomial attached to `A`. -/
noncomputable def fA (L : Finset ℕ) (A : Finset α) : Finset α → ℝ :=
  fun x => ∏ l ∈ L.filter (· < A.card), (((x ∩ A).card : ℝ) - l)

lemma fA_mem (L : Finset ℕ) (A : Finset α) : fA L A ∈ Vs (α := α) L.card :=
  Vs_mono (card_filter_le _ _) (prod_mem A _)

lemma fA_self (L : Finset ℕ) (A : Finset α) : fA L A A ≠ 0 := by
  unfold fA
  rw [inter_self, prod_ne_zero_iff]
  intro l hl
  have := (mem_filter.mp hl).2
  have : (l : ℝ) < A.card := by exact_mod_cast this
  linarith

lemma fA_other {L : Finset ℕ} {A B : Finset α} (hAB : A ≠ B) (hcard : B.card ≤ A.card)
    (hL : (A ∩ B).card ∈ L) : fA L A B = 0 := by
  unfold fA
  refine prod_eq_zero (i := (A ∩ B).card) (mem_filter.mpr ⟨hL, ?_⟩) (by rw [inter_comm]; simp)
  refine lt_of_le_of_ne (card_le_card inter_subset_left) fun h => hAB ?_
  have h1 : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left h.ge
  have hAB' : A ⊆ B := h1 ▸ inter_subset_right
  exact eq_of_subset_of_card_le hAB' hcard

/-- **The polynomials are linearly independent** (triangularity by size). -/
theorem linearIndependent_fA (F : Finset (Finset α)) (L : Finset ℕ)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ∈ L) :
    LinearIndependent ℝ fun A : F => fA L A.1 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i₀, hi₀⟩ := hne
  -- a set of minimal size with nonzero coefficient
  obtain ⟨i, hi, himin⟩ := exists_min_image (univ.filter fun j : F => g j ≠ 0) (fun j => j.1.card)
    ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀⟩⟩
  have hgi := (mem_filter.mp hi).2
  have hev := congrFun hg i.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [← sum_erase_add _ _ (mem_univ i), sum_eq_zero fun j hj => ?_, zero_add] at hev
  · exact fA_self L i.1 (by
      rcases mul_eq_zero.mp hev with h | h
      · exact absurd h hgi
      · exact h)
  · by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hji : j ≠ i := ne_of_mem_erase hj
      have hle : i.1.card ≤ j.1.card := himin j (mem_filter.mpr ⟨mem_univ _, hgj⟩)
      have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      rw [fA_other hne hle (hF _ j.2 _ i.2 hne), mul_zero]

/-- **Frankl–Wilson.** An `L`-intersecting family has at most `#{S : |S| ≤ |L|}` members. -/
theorem card_le [Fintype α] (F : Finset (Finset α)) (L : Finset ℕ)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ∈ L) :
    F.card ≤ (univ.filter fun S : Finset α => S.card ≤ L.card).card := by
  have hind := linearIndependent_fA F L hF
  -- restrict the codomain to the span of low-degree monomials
  let v : F → Vs (α := α) L.card := fun A => ⟨fA L A.1, fA_mem L A.1⟩
  have hv : LinearIndependent ℝ v := LinearIndependent.of_comp (Vs L.card).subtype hind
  have h1 := hv.fintype_card_le_finrank
  have h2 : Module.finrank ℝ (Vs (α := α) L.card) ≤
      Fintype.card {S : Finset α // S.card ≤ L.card} := finrank_range_le_card _
  rw [Fintype.card_coe] at h1
  rw [Fintype.card_subtype] at h2
  omega

omit [DecidableEq α] in
/-- The number of subsets of size at most `s`. -/
lemma card_low [Fintype α] (s : ℕ) :
    (univ.filter fun S : Finset α => S.card ≤ s).card =
      ∑ k ∈ range (s + 1), (Fintype.card α).choose k := by
  classical
  have : (univ.filter fun S : Finset α => S.card ≤ s) =
      (range (s + 1)).biUnion fun k => powersetCard k univ := by
    ext S
    simp [mem_powersetCard]
  rw [this, card_biUnion]
  · simp [card_powersetCard]
  · intro k _ k' _ hkk'
    rw [Function.onFun, disjoint_left]
    intro S hS hS'
    exact hkk' ((mem_powersetCard.mp hS).2.symm.trans (mem_powersetCard.mp hS').2)

/-- **Frankl–Wilson**, binomial form: `|F| ≤ ∑_{k ≤ s} C(n, k)` for `s = |L|`, `n = |α|`. -/
theorem card_le_sum_choose [Fintype α] (F : Finset (Finset α)) (L : Finset ℕ)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ∈ L) :
    F.card ≤ ∑ k ∈ range (L.card + 1), (Fintype.card α).choose k :=
  (card_le F L hF).trans_eq (card_low _)

end FranklWilson
