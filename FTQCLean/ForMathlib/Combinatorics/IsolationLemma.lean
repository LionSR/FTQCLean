/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The isolation lemma

**Theorem** (`isolation`, Mulmuley–Vazirani–Vazirani 1987). Let `F` be any family of subsets
of `{0, …, n-1}` and give each element an independent uniform weight in `{0, …, N-1}`. Then
with probability at least `1 - n/N` the minimum-weight member of `F` is unique: at most
`n N^{n-1}` of the `N^n` weightings are `Bad`.

**Proof.** If two minimisers `S ≠ T` exist, some `i` lies in one but not the other and is
`Amb`iguous (`bad_imp_amb`). Fixing the other weights, at most one value of `w_i` makes `i`
ambiguous (`amb_unique`): raising `w_i` adds to the weight of every set containing `i` and
leaves the others unchanged. Hence `#{w : Amb i w} ≤ N^{n-1}` (`card_amb_le`), and a union
bound finishes.

The lemma underlies randomised NC algorithms for perfect matching and the Valiant–Vazirani
reduction from SAT to unique-SAT.

## References

* K. Mulmuley, U. V. Vazirani, V. V. Vazirani, *Matching is as easy as matrix inversion*,
  Combinatorica 7 (1987).
* S. Jukna, *Extremal Combinatorics*, 2nd ed., §19.1.
-/

open Finset

namespace IsolationLemma

variable {n N : ℕ} (F : Finset (Finset (Fin n)))

/-- The weight `w(S) = ∑_{i ∈ S} w_i`. -/
def weight (w : Fin n → Fin N) (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, (w i : ℕ)

/-- `w` is **bad** if two distinct members of `F` both have minimum weight. -/
def Bad (w : Fin n → Fin N) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, S ≠ T ∧ weight w S = weight w T ∧ ∀ U ∈ F, weight w S ≤ weight w U

/-- Element `i` is **ambiguous** for `w`: a minimum-weight set contains it and another does not. -/
def Amb (i : Fin n) (w : Fin n → Fin N) : Prop :=
  ∃ S ∈ F, ∃ T ∈ F, i ∈ S ∧ i ∉ T ∧ weight w S = weight w T ∧ ∀ U ∈ F, weight w S ≤ weight w U

theorem weight_mem {w : Fin n → Fin N} {i : Fin n} {S : Finset (Fin n)} (h : i ∈ S) :
    weight w S = w i + weight w (S.erase i) := by
  rw [weight, weight, ← add_sum_erase _ _ h]

theorem weight_erase_eq {w w' : Fin n → Fin N} {i : Fin n} (hw : ∀ j, j ≠ i → w j = w' j)
    (S : Finset (Fin n)) : weight w (S.erase i) = weight w' (S.erase i) :=
  sum_congr rfl fun j hj => by rw [hw j (ne_of_mem_erase hj)]

theorem weight_notMem_eq {w w' : Fin n → Fin N} {i : Fin n} (hw : ∀ j, j ≠ i → w j = w' j)
    {T : Finset (Fin n)} (hT : i ∉ T) : weight w T = weight w' T :=
  sum_congr rfl fun j hj => by rw [hw j fun h => hT (h ▸ hj)]

/-- **At most one value of `w_i` makes `i` ambiguous**, the other weights being fixed. -/
theorem amb_unique {i : Fin n} {w w' : Fin n → Fin N} (hw : ∀ j, j ≠ i → w j = w' j)
    (h : Amb F i w) (h' : Amb F i w') : w i = w' i := by
  have key : ∀ {w w' : Fin n → Fin N}, (∀ j, j ≠ i → w j = w' j) → Amb F i w → Amb F i w' →
      (w i : ℕ) ≤ w' i := by
    intro w w' hw h h'
    obtain ⟨S, hS, T, hT, hiS, hiT, hST, hmin⟩ := h
    obtain ⟨S', hS', T', hT', hiS', hiT', hST', hmin'⟩ := h'
    by_contra hlt
    rw [not_le] at hlt
    have e1 := hmin T' hT'
    have e2 := hmin' S hS
    rw [weight_notMem_eq hw hiT', ← hST'] at e1
    rw [weight_mem hiS, weight_mem hiS', ← weight_erase_eq hw S] at e2
    rw [weight_mem hiS, weight_mem hiS'] at e1
    omega
  have h1 := key hw h h'
  have h2 := key (fun j hj => (hw j hj).symm) h' h
  exact Fin.ext (le_antisymm h1 h2)

open Classical in
/-- So the ambiguity events have at most `N^{n-1}` weightings each: restricting to the other
coordinates is injective on them. -/
theorem card_amb_le (i : Fin n) :
    #(univ.filter fun w : Fin n → Fin N => Amb F i w) ≤
      N ^ (Fintype.card {j : Fin n // j ≠ i}) := by
  rw [← Fintype.card_fin N, ← Fintype.card_fun]
  rw [Fintype.card_fin]
  refine card_le_card_of_injOn (fun w (j : {j : Fin n // j ≠ i}) => w j) (fun _ _ => mem_univ _) ?_
  intro w hw w' hw' heq
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw hw'
  have hoff : ∀ j, j ≠ i → w j = w' j := fun j hj => congrFun heq ⟨j, hj⟩
  funext j
  by_cases hj : j = i
  · subst hj; exact amb_unique F hoff hw hw'
  · exact hoff j hj

theorem bad_imp_amb {w : Fin n → Fin N} (h : Bad F w) : ∃ i, Amb F i w := by
  obtain ⟨S, hS, T, hT, hne, hST, hmin⟩ := h
  by_cases hsub : S ⊆ T
  · obtain ⟨i, hiT, hiS⟩ : ∃ i ∈ T, i ∉ S := by
      by_contra hc; push Not at hc; exact hne (subset_antisymm hsub hc)
    exact ⟨i, T, hT, S, hS, hiT, hiS, hST.symm, fun U hU => hST ▸ hmin U hU⟩
  · obtain ⟨i, hiS, hiT⟩ := not_subset.1 hsub
    exact ⟨i, S, hS, T, hT, hiS, hiT, hST, hmin⟩

open Classical in
/-- **The isolation lemma** (Mulmuley–Vazirani–Vazirani 1987): for any family `F` of subsets
of an `n`-set and independent uniform weights in `{0, …, N - 1}`, at most `n N^{n-1}` of the
`N^n` weightings fail to have a unique minimum-weight member of `F`; i.e.
`P(minimum not unique) ≤ n / N`. -/
theorem isolation :
    #(univ.filter fun w : Fin n → Fin N => Bad F w) ≤ n * N ^ (n - 1) := by
  have hcard : ∀ i : Fin n, Fintype.card {j : Fin n // j ≠ i} = n - 1 := fun i => by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc #(univ.filter fun w : Fin n → Fin N => Bad F w)
      ≤ #(univ.biUnion fun i => univ.filter fun w : Fin n → Fin N => Amb F i w) := by
        refine card_le_card fun w hw => ?_
        obtain ⟨i, hi⟩ := bad_imp_amb F (mem_filter.1 hw).2
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
    _ ≤ ∑ i : Fin n, #(univ.filter fun w : Fin n → Fin N => Amb F i w) := card_biUnion_le
    _ ≤ ∑ _i : Fin n, N ^ (n - 1) := sum_le_sum fun i _ => (hcard i) ▸ card_amb_le F i
    _ = n * N ^ (n - 1) := by simp

end IsolationLemma
