/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Nat

/-!
# The greedy algorithm is optimal on matroids (Rado–Edmonds)

An *independence system* on the ground set `Fin N` is a family `Indep` of finsets containing
`∅` and closed under subsets. It is a *matroid* if it has the augmentation property: whenever
`A, B` are independent with `|A| < |B|`, some `x ∈ B \ A` has `A ∪ {x}` independent.

Label the elements in order of decreasing weight, so `w : Fin N → ℝ` is antitone and
nonnegative. The greedy algorithm scans `0, 1, …, N - 1` and adds each element that keeps the
current set independent (`MatroidGreedy.G`).

**Theorem** (`MatroidGreedy.greedy_optimal`; Rado 1957, Edmonds 1971). For a matroid, the greedy
set has maximum weight among all independent sets.

**Proof.** After scanning the prefix `P_k = {0, …, k-1}`, the greedy set `G_k` is a maximal
independent subset of `P_k` (`MatroidGreedy.G_max`), so by augmentation every independent subset
of `P_k` has at most `|G_k|` elements (`MatroidGreedy.card_le_G`). By Abel summation,
`w(S) = ∑ₖ (w_k - w_{k+1}) |S ∩ P_{k+1}|` with nonnegative coefficients
(`MatroidGreedy.weight_eq`), and the bound holds termwise.

Kruskal's algorithm for maximum-weight spanning forests is the case of the graphic matroid.

## References

* R. Rado, *Note on independence functions*, Proc. London Math. Soc. 7 (1957).
* J. Edmonds, *Matroids and the greedy algorithm*, Math. Programming 1 (1971).
* A. Schrijver, *Combinatorial Optimization*, Springer (2003), Thm. 40.1.
-/

open Finset

namespace MatroidGreedy

variable {N : ℕ} (Indep : Finset (Fin N) → Prop) [DecidablePred Indep]

/-- The prefix `{0, …, k-1}`. -/
def P (k : ℕ) : Finset (Fin N) := univ.filter fun i => (i : ℕ) < k

/-- The greedy set after scanning the first `k` elements. -/
def G : ℕ → Finset (Fin N)
  | 0 => ∅
  | k + 1 =>
    if h : k < N then
      (if Indep (insert ⟨k, h⟩ (G k)) then insert ⟨k, h⟩ (G k) else G k)
    else G k

variable {Indep}

theorem G_succ_of_lt {k : ℕ} (h : k < N) :
    G Indep (k + 1) = if Indep (insert ⟨k, h⟩ (G Indep k)) then insert ⟨k, h⟩ (G Indep k)
      else G Indep k := by
  simp [G, h]

theorem G_succ_of_ge {k : ℕ} (h : N ≤ k) : G Indep (k + 1) = G Indep k := by
  simp [G, not_lt.mpr h]

theorem G_subset_succ (k : ℕ) : G Indep k ⊆ G Indep (k + 1) := by
  by_cases h : k < N
  · rw [G_succ_of_lt h]; split_ifs
    · exact subset_insert _ _
    · exact subset_rfl
  · rw [G_succ_of_ge (not_lt.mp h)]

theorem G_mono {k k' : ℕ} (hk : k ≤ k') : G Indep k ⊆ G Indep k' := by
  induction hk with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (G_subset_succ _)

theorem G_subset_P : ∀ k : ℕ, G Indep k ⊆ P k
  | 0 => by simp [G]
  | k + 1 => by
    intro i hi
    simp only [P, mem_filter, mem_univ, true_and]
    by_cases h : k < N
    · rw [G_succ_of_lt h] at hi
      split_ifs at hi
      · rcases mem_insert.mp hi with rfl | hi
        · simp
        · have := G_subset_P k hi; simp [P] at this; omega
      · have := G_subset_P k hi; simp [P] at this; omega
    · rw [G_succ_of_ge (not_lt.mp h)] at hi
      have := G_subset_P k hi; simp [P] at this; omega

theorem G_indep (h0 : Indep ∅) : ∀ k : ℕ, Indep (G Indep k)
  | 0 => h0
  | k + 1 => by
    by_cases h : k < N
    · rw [G_succ_of_lt h]; split_ifs with hI
      · exact hI
      · exact G_indep h0 k
    · rw [G_succ_of_ge (not_lt.mp h)]; exact G_indep h0 k

/-- Later steps only add elements outside the prefix. -/
theorem G_inter_P {k k' : ℕ} (hk : k ≤ k') : G Indep k' ∩ P k = G Indep k := by
  induction hk with
  | refl => exact inter_eq_left.mpr (G_subset_P k)
  | @step k' hkk' ih =>
    rw [← ih]
    by_cases h : k' < N
    · rw [G_succ_of_lt h]; split_ifs
      · rw [insert_inter_of_notMem]
        simp [P]; omega
      · rfl
    · rw [G_succ_of_ge (not_lt.mp h)]

/-- **The greedy prefix is maximal**: no element of `P_k \ G_k` can be added. -/
theorem G_max (hher : ∀ A B, A ⊆ B → Indep B → Indep A) :
    ∀ (k : ℕ) (i : Fin N), i ∈ P k → i ∉ G Indep k → ¬ Indep (insert i (G Indep k))
  | 0, i, hi, _ => by simp [P] at hi
  | k + 1, i, hi, hiG => by
    simp only [P, mem_filter, mem_univ, true_and] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · intro hI
      have hiG' : i ∉ G Indep k := fun h => hiG (G_subset_succ k h)
      exact G_max hher k i (by simp [P, hlt]) hiG'
        (hher _ _ (insert_subset_insert i (G_subset_succ k)) hI)
    · have hk : k < N := heq ▸ i.isLt
      have hi' : i = ⟨k, hk⟩ := Fin.ext heq
      subst hi'
      rw [G_succ_of_lt hk] at hiG ⊢
      split_ifs at hiG ⊢ with hI
      · exact absurd (mem_insert_self _ _) hiG
      · exact hI

/-- **Rank bound**: every independent subset of `P_k` has at most `|G_k|` elements. -/
theorem card_le_G (hher : ∀ A B, A ⊆ B → Indep B → Indep A)
    (haug : ∀ A B, Indep A → Indep B → #A < #B → ∃ x ∈ B, x ∉ A ∧ Indep (insert x A))
    (h0 : Indep ∅) (k : ℕ) {B : Finset (Fin N)} (hB : Indep B) (hBP : B ⊆ P k) :
    #B ≤ #(G Indep k) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hxB, hxG, hI⟩ := haug _ _ (G_indep h0 k) hB hlt
  exact G_max hher k x (hBP hxB) hxG hI

/-! ### Abel summation -/

/-- Telescoping: `∑_{k<n, i ≤ k} (f k - f (k+1)) = f i - f n`. -/
theorem sum_tele (f : ℕ → ℝ) {i n : ℕ} (hin : i ≤ n) :
    ∑ k ∈ range n, (if i ≤ k then f k - f (k + 1) else 0) = f i - f n := by
  induction n, hin using Nat.le_induction with
  | base =>
    have h : ∀ k ∈ range i, (if i ≤ k then f k - f (k + 1) else 0) = 0 := fun k hk => by
      simp only [mem_range] at hk
      simp [show ¬ i ≤ k by omega]
    rw [sum_eq_zero h, sub_self]
  | succ n hin ih =>
    rw [sum_range_succ, ih]; simp only [hin, ↓reduceIte]; ring

/-- The weights extended by `0` past `N`. -/
noncomputable def W (w : Fin N → ℝ) (j : ℕ) : ℝ := if h : j < N then w ⟨j, h⟩ else 0

/-- **Abel summation**: `w(S) = ∑ₖ (W k - W (k+1)) |S ∩ P_{k+1}|`. -/
theorem weight_eq (w : Fin N → ℝ) (S : Finset (Fin N)) :
    ∑ i ∈ S, w i = ∑ k ∈ range N, (W w k - W w (k + 1)) * #(S ∩ P (k + 1)) := by
  have h1 : ∀ i : Fin N, w i =
      ∑ k ∈ range N, (if (i : ℕ) ≤ k then W w k - W w (k + 1) else 0) := by
    intro i
    rw [sum_tele (W w) i.isLt.le]
    simp [W]
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have hS : S.filter (fun i : Fin N => (i : ℕ) ≤ k) = S ∩ P (k + 1) := by
    ext i; simp [P, Nat.lt_succ_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hS]

/-- **The greedy algorithm is optimal on matroids.** -/
theorem greedy_optimal (hher : ∀ A B, A ⊆ B → Indep B → Indep A)
    (haug : ∀ A B, Indep A → Indep B → #A < #B → ∃ x ∈ B, x ∉ A ∧ Indep (insert x A))
    (h0 : Indep ∅) (w : Fin N → ℝ) (hw : Antitone w) (hw0 : ∀ i, 0 ≤ w i)
    {B : Finset (Fin N)} (hB : Indep B) :
    ∑ i ∈ B, w i ≤ ∑ i ∈ G Indep N, w i := by
  rw [weight_eq w B, weight_eq w (G Indep N)]
  refine sum_le_sum fun k hk => ?_
  have hkN : k < N := mem_range.mp hk
  have hc : 0 ≤ W w k - W w (k + 1) := by
    simp only [W, hkN, ↓reduceDIte]
    by_cases h : k + 1 < N
    · simp only [h, ↓reduceDIte, sub_nonneg]
      exact hw (show (⟨k, hkN⟩ : Fin N) ≤ ⟨k + 1, h⟩ from Nat.le_succ k)
    · simp only [h, ↓reduceDIte, sub_zero]; exact hw0 _
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [G_inter_P (show k + 1 ≤ N by omega)]
  exact_mod_cast card_le_G hher haug h0 (k + 1) (hher _ _ inter_subset_left hB)
    inter_subset_right

end MatroidGreedy
