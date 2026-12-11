/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Karamata's majorization inequality

Let `x₀ ≥ x₁ ≥ ⋯ ≥ x_{n-1}` and `y₀ ≥ ⋯ ≥ y_{n-1}` be sorted, and suppose `x` **majorizes** `y`:
every prefix sum of `x` is at least that of `y`, with equal totals. Then for every convex `f`,

  `∑ f(yᵢ) ≤ ∑ f(xᵢ)`.

* `Karamata.slope_le`: for a convex function, the slope over `{a, b}` is monotone in both
  endpoints.
* `Karamata.abel`: Abel summation `∑ cᵢ dᵢ = ∑ (cᵢ - cᵢ₊₁) Dᵢ₊₁ + c_n D_n`.
* `Karamata.karamata` (Karamata 1932, Hardy–Littlewood–Pólya 1929).
* `Karamata.negMulLog_le`: **Schur concavity of Shannon entropy**: if `x` majorizes `y`
  (both nonnegative) then `∑ -xᵢ log xᵢ ≤ ∑ -yᵢ log yᵢ`.
* `Karamata.sum_le_of_doublyStochastic` (Schur): if `y = D x` for a doubly stochastic `D`, then
  `∑ f(yᵢ) ≤ ∑ f(xᵢ)` for every convex `f`; no sorting is needed.

The proof writes `f(xᵢ) - f(yᵢ) = cᵢ (xᵢ - yᵢ)` with `cᵢ` the slope over `{xᵢ, yᵢ}`. At a tie
`xᵢ = yᵢ`, `cᵢ` inherits `cᵢ₋₁` (or a large constant), so `cᵢ` is antitone, and Abel
summation against the nonnegative prefix differences gives the result.

## References

* J. Karamata, *Sur une inégalité relative aux fonctions convexes*, Publ. Math. Univ.
  Belgrade 1 (1932).
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Some simple inequalities satisfied by convex
  functions*, Messenger Math. 58 (1929).
-/

open Finset Matrix

namespace Karamata

variable {s : Set ℝ} {f : ℝ → ℝ}

/-- For a convex function, the slope over `{a, b}` is monotone in both endpoints. -/
theorem slope_le (hf : ConvexOn ℝ s f) {a b a' b' : ℝ} (ha : a ∈ s) (hb : b ∈ s) (ha' : a' ∈ s)
    (hb' : b' ∈ s) (hab : a ≠ b) (hab' : a' ≠ b') (h1 : a ≤ a') (h2 : b ≤ b') :
    slope f a b ≤ slope f a' b' := by
  by_cases hab'' : a = b'
  · subst hab''
    have hba : b < a := lt_of_le_of_ne h2 (Ne.symm hab)
    have haa : a < a' := lt_of_le_of_ne h1 (Ne.symm hab')
    calc slope f a b = slope f b a := slope_comm _ _ _
      _ ≤ slope f b a' := hf.slope_mono hb ⟨ha, hba.ne'⟩ ⟨ha', (hba.trans haa).ne'⟩ h1
      _ = slope f a' b := slope_comm _ _ _
      _ ≤ slope f a' a := hf.slope_mono ha' ⟨hb, (hba.trans haa).ne⟩ ⟨ha, haa.ne⟩ h2
  · calc slope f a b ≤ slope f a b' := hf.slope_mono ha ⟨hb, Ne.symm hab⟩ ⟨hb', Ne.symm hab''⟩ h2
      _ = slope f b' a := slope_comm _ _ _
      _ ≤ slope f b' a' := hf.slope_mono hb' ⟨ha, hab''⟩ ⟨ha', hab'⟩ h1
      _ = slope f a' b' := slope_comm _ _ _

/-- **Abel summation.** -/
theorem abel (c d : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, c i * d i = ∑ i ∈ range n, (c i - c (i + 1)) * ∑ j ∈ range (i + 1), d j +
      c n * ∑ j ∈ range n, d j := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ, sum_range_succ d n]; ring

/-- Slopes, with ties inheriting the previous value (or `M` before any non-tie). -/
noncomputable def cs (x y : ℕ → ℝ) (f : ℝ → ℝ) (M : ℝ) : ℕ → ℝ
  | 0 => if x 0 ≠ y 0 then slope f (y 0) (x 0) else M
  | i + 1 => if x (i + 1) ≠ y (i + 1) then slope f (y (i + 1)) (x (i + 1)) else cs x y f M i

theorem cs_spec (x y : ℕ → ℝ) (M : ℝ) (i : ℕ) :
    cs x y f M i = M ∨ ∃ j ≤ i, x j ≠ y j ∧ cs x y f M i = slope f (y j) (x j) := by
  induction i with
  | zero =>
    unfold cs
    split_ifs with h
    · exact Or.inr ⟨0, le_rfl, h, rfl⟩
    · exact Or.inl rfl
  | succ i ih =>
    unfold cs
    split_ifs with h
    · exact Or.inr ⟨i + 1, le_rfl, h, rfl⟩
    · rcases ih with h' | ⟨j, hj, hxy, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j, hj.trans i.le_succ, hxy, h'⟩

theorem cs_mul (x y : ℕ → ℝ) (M : ℝ) (i : ℕ) :
    cs x y f M i * (x i - y i) = f (x i) - f (y i) := by
  by_cases h : x i = y i
  · rw [h]; ring
  · have hc : cs x y f M i = slope f (y i) (x i) := by
      cases i <;> simp [cs, h]
    rw [hc, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.2 h)]

/-- **Karamata's inequality.** -/
theorem karamata (hf : ConvexOn ℝ s f) {n : ℕ} {x y : ℕ → ℝ} (hxs : ∀ i < n, x i ∈ s)
    (hys : ∀ i < n, y i ∈ s) (hx : ∀ i j, i ≤ j → j < n → x j ≤ x i)
    (hy : ∀ i j, i ≤ j → j < n → y j ≤ y i)
    (hmaj : ∀ k ≤ n, ∑ i ∈ range k, y i ≤ ∑ i ∈ range k, x i)
    (hsum : ∑ i ∈ range n, y i = ∑ i ∈ range n, x i) :
    ∑ i ∈ range n, f (y i) ≤ ∑ i ∈ range n, f (x i) := by
  set M : ℝ := ∑ i ∈ range n, |slope f (y i) (x i)|
  have hM : ∀ i < n, slope f (y i) (x i) ≤ M := fun i hi =>
    (le_abs_self _).trans (single_le_sum (f := fun i => |slope f (y i) (x i)|)
      (fun _ _ => abs_nonneg _) (mem_range.2 hi))
  set c := cs x y f M
  have hanti : ∀ i, i + 1 < n → c (i + 1) ≤ c i := by
    intro i hi
    change cs x y f M (i + 1) ≤ cs x y f M i
    by_cases h : x (i + 1) = y (i + 1)
    · simp [cs, h]
    · have e : cs x y f M (i + 1) = slope f (y (i + 1)) (x (i + 1)) := by simp [cs, h]
      rw [e]
      rcases cs_spec (f := f) x y M i with h' | ⟨j, hj, hxy, h'⟩
      · rw [h']; exact hM _ hi
      · rw [h']
        exact slope_le hf (hys _ hi) (hxs _ hi) (hys _ (by omega)) (hxs _ (by omega))
          (Ne.symm h) (Ne.symm hxy) (hy _ _ (by omega) hi) (hx _ _ (by omega) hi)
  have key : ∑ i ∈ range n, (f (x i) - f (y i)) = ∑ i ∈ range n, c i * (x i - y i) :=
    sum_congr rfl fun i _ => (cs_mul x y M i).symm
  have hD : ∑ j ∈ range n, (x j - y j) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  rw [abel, hD, mul_zero, add_zero] at key
  have : 0 ≤ ∑ i ∈ range n, (f (x i) - f (y i)) := by
    rw [key]
    refine sum_nonneg fun i hi => ?_
    have hi' := mem_range.1 hi
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · refine mul_nonneg (sub_nonneg.2 (hanti i h)) ?_
      rw [sum_sub_distrib, sub_nonneg]; exact hmaj _ h.le
    · obtain rfl : i + 1 = n := by omega
      rw [hD, mul_zero]
  rw [sum_sub_distrib] at this
  linarith

/-- **Schur concavity of Shannon entropy.** If the sorted nonnegative vector `x` majorizes `y`,
then `y` has at least as much entropy: `∑ -xᵢ log xᵢ ≤ ∑ -yᵢ log yᵢ`. -/
theorem negMulLog_le {n : ℕ} {x y : ℕ → ℝ} (hx0 : ∀ i < n, 0 ≤ x i) (hy0 : ∀ i < n, 0 ≤ y i)
    (hx : ∀ i j, i ≤ j → j < n → x j ≤ x i) (hy : ∀ i j, i ≤ j → j < n → y j ≤ y i)
    (hmaj : ∀ k ≤ n, ∑ i ∈ range k, y i ≤ ∑ i ∈ range k, x i)
    (hsum : ∑ i ∈ range n, y i = ∑ i ∈ range n, x i) :
    ∑ i ∈ range n, Real.negMulLog (x i) ≤ ∑ i ∈ range n, Real.negMulLog (y i) := by
  have := karamata Real.concaveOn_negMulLog.neg hx0 hy0 hx hy hmaj hsum
  simp only [Pi.neg_apply, sum_neg_distrib, neg_le_neg_iff] at this
  exact this

/-- **Schur's inequality.** Averaging by a doubly stochastic matrix decreases convex sums. -/
theorem sum_le_of_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n] (hf : ConvexOn ℝ s f)
    {D : Matrix n n ℝ} (hD : D ∈ doublyStochastic ℝ n) {x : n → ℝ} (hx : ∀ j, x j ∈ s) :
    ∑ i, f ((D *ᵥ x) i) ≤ ∑ j, f (x j) := by
  rw [mem_doublyStochastic_iff_sum] at hD
  obtain ⟨h0, hrow, hcol⟩ := hD
  calc ∑ i, f ((D *ᵥ x) i) ≤ ∑ i, ∑ j, D i j * f (x j) := sum_le_sum fun i _ => by
        have := hf.map_sum_le (t := univ) (w := D i) (p := x) (fun j _ => h0 i j) (hrow i)
          (fun j _ => hx j)
        simpa [Matrix.mulVec, dotProduct] using this
    _ = ∑ j, f (x j) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← sum_mul, hcol j, one_mul]

end Karamata
