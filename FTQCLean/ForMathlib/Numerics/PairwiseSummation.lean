/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Rounding errors of summation trees and pairwise summation

Any way of summing `n` numbers with binary floating-point additions is a binary tree whose
leaves are the summands and whose internal nodes are additions.  In the standard model each
addition commits a relative error `δ` with `|δ| ≤ u`.  So a tree is either a leaf `x` or a node
`(δ, l, r)` computing `(l + r)(1 + δ)`.

**Theorem** (`error_le`).  For every summation tree of depth `d`,

`|computed - exact| ≤ ((1 + u)^d - 1) · ∑ |xᵢ|`.

Recursive summation is a tree of depth `n - 1`.  **Pairwise summation** recursively sums the two
halves, giving depth `⌈log₂ n⌉` (`pairwise_error_le`: for `n ≤ 2^k` the error is at most
`((1+u)^k - 1) ∑ |xᵢ|`).  This is why pairwise summation (used by NumPy) is far more accurate
than naive summation.
-/

namespace PairwiseSummation

/-- A summation tree with a rounding error at every internal node. -/
inductive STree
  | leaf (x : ℝ)
  | node (δ : ℝ) (l r : STree)

namespace STree

/-- The exact sum of the leaves. -/
def exact : STree → ℝ
  | leaf x => x
  | node _ l r => exact l + exact r

/-- The computed (rounded) sum. -/
def computed : STree → ℝ
  | leaf x => x
  | node δ l r => (computed l + computed r) * (1 + δ)

/-- The sum of the absolute values of the leaves. -/
def absSum : STree → ℝ
  | leaf x => |x|
  | node _ l r => absSum l + absSum r

/-- The depth of the tree. -/
def depth : STree → ℕ
  | leaf _ => 0
  | node _ l r => max (depth l) (depth r) + 1

/-- All rounding errors are bounded by `u`. -/
def Valid (u : ℝ) : STree → Prop
  | leaf _ => True
  | node δ l r => |δ| ≤ u ∧ Valid u l ∧ Valid u r

lemma absSum_nonneg : ∀ t : STree, 0 ≤ t.absSum
  | leaf x => abs_nonneg x
  | node _ l r => add_nonneg (absSum_nonneg l) (absSum_nonneg r)

lemma abs_exact_le : ∀ t : STree, |t.exact| ≤ t.absSum
  | leaf _ => le_rfl
  | node _ l r => (abs_add_le _ _).trans (add_le_add (abs_exact_le l) (abs_exact_le r))

/-- **Error bound for summation trees.** -/
theorem error_le {u : ℝ} (hu : 0 ≤ u) :
    ∀ t : STree, t.Valid u →
      |t.computed - t.exact| ≤ ((1 + u) ^ t.depth - 1) * t.absSum
  | leaf _, _ => by simp [computed, exact, depth]
  | node δ l r, ⟨hδ, hl, hr⟩ => by
    have el := error_le hu l hl
    have er := error_le hu r hr
    set d := max l.depth r.depth
    have h1u : 1 ≤ 1 + u := by linarith
    have hl' : (1 + u) ^ l.depth ≤ (1 + u) ^ d := pow_le_pow_right₀ h1u (le_max_left _ _)
    have hr' : (1 + u) ^ r.depth ≤ (1 + u) ^ d := pow_le_pow_right₀ h1u (le_max_right _ _)
    have hAl := absSum_nonneg l
    have hAr := absSum_nonneg r
    have el' : |l.computed - l.exact| ≤ ((1 + u) ^ d - 1) * l.absSum :=
      el.trans (mul_le_mul_of_nonneg_right (by linarith) hAl)
    have er' : |r.computed - r.exact| ≤ ((1 + u) ^ d - 1) * r.absSum :=
      er.trans (mul_le_mul_of_nonneg_right (by linarith) hAr)
    have h1δ : |1 + δ| ≤ 1 + u := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 hδ]
    have hex : |l.exact + r.exact| ≤ l.absSum + r.absSum :=
      (abs_add_le _ _).trans (add_le_add (abs_exact_le l) (abs_exact_le r))
    simp only [computed, exact, depth, absSum]
    have hdecomp : (l.computed + r.computed) * (1 + δ) - (l.exact + r.exact) =
        ((l.computed - l.exact) + (r.computed - r.exact)) * (1 + δ) +
          δ * (l.exact + r.exact) := by ring
    rw [hdecomp]
    calc |((l.computed - l.exact) + (r.computed - r.exact)) * (1 + δ) + δ * (l.exact + r.exact)|
        ≤ (|l.computed - l.exact| + |r.computed - r.exact|) * (1 + u) +
            u * (l.absSum + r.absSum) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul ((abs_add_le _ _)) h1δ (abs_nonneg _)
              (add_nonneg (abs_nonneg _) (abs_nonneg _))
          · rw [abs_mul]; exact mul_le_mul hδ hex (abs_nonneg _) hu
      _ ≤ (((1 + u) ^ d - 1) * l.absSum + ((1 + u) ^ d - 1) * r.absSum) * (1 + u) +
            u * (l.absSum + r.absSum) := by
          gcongr
      _ = ((1 + u) ^ (d + 1) - 1) * (l.absSum + r.absSum) := by ring

/-- The pairwise summation tree on a list, with rounding errors supplied by position. -/
noncomputable def build : ℕ → (List Bool → ℝ) → List ℝ → STree
  | 0, _, l => leaf (l.headD 0)
  | k + 1, δ, l =>
    if l.length ≤ 2 ^ k then build k δ l
    else node (δ []) (build k (fun p => δ (false :: p)) (l.take (2 ^ k)))
      (build k (fun p => δ (true :: p)) (l.drop (2 ^ k)))

lemma sum_eq_headD {l : List ℝ} (h : l.length ≤ 1) : l.sum = l.headD 0 := by
  match l, h with
  | [], _ => rfl
  | [x], _ => simp

/-- The pairwise tree has the right sums, depth at most `k`, and bounded rounding errors. -/
theorem build_spec {u : ℝ} :
    ∀ (k : ℕ) (δ : List Bool → ℝ) (l : List ℝ), l.length ≤ 2 ^ k → (∀ p, |δ p| ≤ u) →
      (build k δ l).exact = l.sum ∧ (build k δ l).absSum = (l.map (|·|)).sum ∧
        (build k δ l).depth ≤ k ∧ (build k δ l).Valid u
  | 0, δ, l, hl, _ => by
    simp only [pow_zero] at hl
    refine ⟨(sum_eq_headD hl).symm, ?_, le_rfl, trivial⟩
    match l, hl with
    | [], _ => simp [build, absSum]
    | [x], _ => simp [build, absSum]
  | k + 1, δ, l, hl, hδ => by
    by_cases h : l.length ≤ 2 ^ k
    · obtain ⟨h1, h2, h3, h4⟩ := build_spec k δ l h hδ
      simp only [build, h, ↓reduceIte]
      exact ⟨h1, h2, h3.trans (Nat.le_succ k), h4⟩
    · have hlen : (l.drop (2 ^ k)).length ≤ 2 ^ k := by
        rw [List.length_drop, pow_succ] at *; omega
      have htake : (l.take (2 ^ k)).length ≤ 2 ^ k := by
        rw [List.length_take]; exact min_le_left _ _
      obtain ⟨a1, a2, a3, a4⟩ := build_spec k (fun p => δ (false :: p)) _ htake fun p => hδ _
      obtain ⟨b1, b2, b3, b4⟩ := build_spec k (fun p => δ (true :: p)) _ hlen fun p => hδ _
      simp only [build, h, ↓reduceIte, exact, absSum, depth, Valid]
      refine ⟨?_, ?_, ?_, hδ _, a4, b4⟩
      · rw [a1, b1, ← List.sum_append, List.take_append_drop]
      · rw [a2, b2, ← List.sum_append, ← List.map_append, List.take_append_drop]
      · omega

/-- **Pairwise summation.**  For `n ≤ 2^k` numbers the error is at most
`((1+u)^k - 1) ∑ |xᵢ|`. -/
theorem pairwise_error_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) (δ : List Bool → ℝ) (hδ : ∀ p, |δ p| ≤ u)
    (l : List ℝ) (hl : l.length ≤ 2 ^ k) :
    |(build k δ l).computed - l.sum| ≤ ((1 + u) ^ k - 1) * (l.map (|·|)).sum := by
  obtain ⟨h1, h2, h3, h4⟩ := build_spec k δ l hl hδ
  have := error_le hu _ h4
  rw [h1, h2] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have : (1 + u) ^ (build k δ l).depth ≤ (1 + u) ^ k := pow_le_pow_right₀ (by linarith) h3
    linarith
  · rw [← h2]; exact absSum_nonneg _

end STree

end PairwiseSummation
