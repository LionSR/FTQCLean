/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.FrameCircuit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Counting pairs of fault locations with bit masks

A pair of fault locations `a, b` is malignant when some vector `v` of the span of the effects of
`a` and some vector `w` of the span of the effects of `b` have `D (v + w)` for a fixed decision
`D`. When all the vectors involved lie in a short list `K`, the test becomes a single `AND` of
two bit masks: the mask of the indices in `K` of the span of `b`, and the union of the rows
`{j | D (v + K[j])}` over the span of `a` (`MaskCount.and_rowsOr_bitsOf_ne_zero_iff`). The
number of pairs of a list passing a Boolean test is the number of pairs `a < b` of its indices
(`MaskCount.pairCount_eq_card`). This is the computation behind the count of malignant pairs of
Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, §8.2), there done by a program.

## Main definitions

* `MaskCount.span`: the span of a list of vectors over `𝔽₂`.
* `MaskCount.rowOf`, `MaskCount.bitsOf`, `MaskCount.rowsOr`: the masks.
* `MaskCount.pairCount`: the number of pairs of entries of a list passing a test.

## Main statements

* `MaskCount.and_rowsOr_bitsOf_ne_zero_iff`: the mask criterion.
* `MaskCount.and_or_shiftLeft_ne_zero_iff`: two criteria in one mask.
* `MaskCount.pairCount_eq_card`: the pair count as the cardinality of a set of pairs.
-/

namespace MaskCount

open FrameCircuit

/-! ### Spans -/

/-- **The span** of the vectors `vs` over `𝔽₂`, as the list of `combine vs f` for
`f < 2 ^ vs.length`. -/
def span (vs : List ℕ) : List ℕ :=
  (List.range (2 ^ vs.length)).map (combine vs)

theorem mem_span {vs : List ℕ} {v : ℕ} : v ∈ span vs ↔ ∃ f, combine vs f = v := by
  constructor
  · intro h
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp h
    exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩
    exact List.mem_map.mpr ⟨f % 2 ^ vs.length,
      List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), combine_mod vs f⟩

theorem combine_mem_span (vs : List ℕ) (f : ℕ) : combine vs f ∈ span vs :=
  mem_span.mpr ⟨f, rfl⟩

/-! ### Masks -/

/-- **The row of `x`** in the list `ys`: bit `j` is `D (x + ys[j])`. -/
def rowOf (D : ℕ → Bool) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: ys => (if D (x ^^^ y) then 1 else 0) + 2 * rowOf D x ys

theorem testBit_rowOf (D : ℕ → Bool) (x : ℕ) (ys : List ℕ) (j : ℕ) :
    (rowOf D x ys).testBit j = (decide (j < ys.length) && D (x ^^^ ys.getD j 0)) := by
  induction ys generalizing j with
  | nil => simp [rowOf]
  | cons y ys ih =>
    rcases j with _ | j
    · by_cases hD : D (x ^^^ y) <;> simp [rowOf, hD, Nat.testBit_zero]
    · have hb : (rowOf D x (y :: ys)) / 2 = rowOf D x ys := by
        simp only [rowOf]
        split_ifs <;> omega
      rw [Nat.testBit_succ, hb, ih]
      simp

theorem rowOf_lt (D : ℕ → Bool) (x : ℕ) (ys : List ℕ) : rowOf D x ys < 2 ^ ys.length := by
  induction ys with
  | nil => simp [rowOf]
  | cons y ys ih =>
    simp only [rowOf, List.length_cons, pow_succ]
    split_ifs <;> omega

/-- **The mask of the indices** in `K` of the vectors `vs`. -/
def bitsOf (K vs : List ℕ) : ℕ :=
  vs.foldr (fun v acc => 2 ^ K.idxOf v ||| acc) 0

theorem testBit_bitsOf (K vs : List ℕ) (j : ℕ) :
    (bitsOf K vs).testBit j = true ↔ ∃ v ∈ vs, K.idxOf v = j := by
  induction vs with
  | nil => simp [bitsOf]
  | cons v vs ih =>
    simp only [bitsOf, List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, List.mem_cons, exists_eq_or_imp] at ih ⊢
    rw [ih]

theorem bitsOf_lt {K vs : List ℕ} (h : ∀ v ∈ vs, v ∈ K) : bitsOf K vs < 2 ^ K.length := by
  induction vs with
  | nil => exact Nat.two_pow_pos _
  | cons v vs ih =>
    simp only [bitsOf, List.foldr_cons]
    refine Nat.or_lt_two_pow ?_ (ih fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact Nat.pow_lt_pow_right (by decide)
      (List.idxOf_lt_length_iff.mpr (h v List.mem_cons_self))

/-- **The union of the rows** `R[K.idxOf v]` over the vectors `vs`. -/
def rowsOr (R K vs : List ℕ) : ℕ :=
  vs.foldr (fun v acc => R.getD (K.idxOf v) 0 ||| acc) 0

theorem testBit_rowsOr (R K vs : List ℕ) (j : ℕ) :
    (rowsOr R K vs).testBit j = true ↔ ∃ v ∈ vs, (R.getD (K.idxOf v) 0).testBit j = true := by
  induction vs with
  | nil => simp [rowsOr]
  | cons v vs ih =>
    simp only [rowsOr, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp] at ih ⊢
    rw [ih]

theorem rowsOr_lt {R K vs : List ℕ} {w : ℕ} (h : ∀ r ∈ R, r < 2 ^ w) :
    rowsOr R K vs < 2 ^ w := by
  induction vs with
  | nil => exact Nat.two_pow_pos _
  | cons v vs ih =>
    simp only [rowsOr, List.foldr_cons]
    refine Nat.or_lt_two_pow ?_ ih
    by_cases hv : K.idxOf v < R.length
    · rw [List.getD_eq_getElem _ _ hv]
      exact h _ (List.getElem_mem hv)
    · rw [List.getD_eq_default _ _ (not_lt.mp hv)]
      exact Nat.two_pow_pos _

theorem ne_zero_iff_exists_testBit {n : ℕ} : n ≠ 0 ↔ ∃ j, n.testBit j = true := by
  constructor
  · exact Nat.exists_testBit_of_ne_zero
  · rintro ⟨j, hj⟩ rfl
    simp at hj

/-- **The mask criterion.** If `R` lists the rows of the members of `K` and the vectors `vs`,
`ws` lie in `K`, the masks meet exactly when `D (v + w)` for some `v ∈ vs`, `w ∈ ws`. -/
theorem and_rowsOr_bitsOf_ne_zero_iff (D : ℕ → Bool) {K R vs ws : List ℕ}
    (hR : R = K.map fun x => rowOf D x K) (hvs : ∀ v ∈ vs, v ∈ K) (hws : ∀ w ∈ ws, w ∈ K) :
    rowsOr R K vs &&& bitsOf K ws ≠ 0 ↔ ∃ v ∈ vs, ∃ w ∈ ws, D (v ^^^ w) = true := by
  have hrow : ∀ v ∈ vs, R.getD (K.idxOf v) 0 = rowOf D v K := by
    intro v hv
    have hlt := List.idxOf_lt_length_iff.mpr (hvs v hv)
    subst hR
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]
  rw [ne_zero_iff_exists_testBit]
  simp only [Nat.testBit_and, Bool.and_eq_true, testBit_rowsOr, testBit_bitsOf]
  constructor
  · rintro ⟨j, ⟨v, hv, hj⟩, ⟨w, hw, rfl⟩⟩
    rw [hrow v hv, testBit_rowOf] at hj
    have hlt := List.idxOf_lt_length_iff.mpr (hws w hw)
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf] at hj
    exact ⟨v, hv, w, hw, (by simpa using hj : _ ∧ _).2⟩
  · rintro ⟨v, hv, w, hw, hD⟩
    have hlt := List.idxOf_lt_length_iff.mpr (hws w hw)
    refine ⟨K.idxOf w, ⟨v, hv, ?_⟩, ⟨w, hw, rfl⟩⟩
    rw [hrow v hv, testBit_rowOf, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
    simp [hlt, hD]

/-- Two mask criteria in one: the low `w` bits and the bits above. -/
theorem and_or_shiftLeft_ne_zero_iff {a b c d w : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    (a ||| b <<< w) &&& (c ||| d <<< w) ≠ 0 ↔ a &&& c ≠ 0 ∨ b &&& d ≠ 0 := by
  have h : (a ||| b <<< w) &&& (c ||| d <<< w) = (a &&& c) ||| (b &&& d) <<< w := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : w ≤ i
    · have hai : a.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.two_pos hi))
      have hci : c.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right Nat.two_pos hi))
      simp [hai, hci, hi]
    · simp [hi]
  rw [h, Ne, Nat.or_eq_zero_iff, Nat.shiftLeft_eq_zero_iff, not_and_or]

/-! ### Counting pairs -/

/-- **The number of pairs** `x` before `y` of entries of a list with `g x y`. -/
def pairCount {α : Type*} (g : α → α → Bool) : List α → ℕ
  | [] => 0
  | x :: xs => xs.countP (g x) + pairCount g xs

theorem countP_eq_sum_range {α : Type*} (p : α → Bool) (d : α) (xs : List α) :
    xs.countP p = ∑ b ∈ Finset.range xs.length, if p (xs.getD b d) then 1 else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp

/-- **The pair count** of a list is the number of pairs `a < b` of its indices with
`g xs[a] xs[b]`. -/
theorem pairCount_eq_card {α : Type*} (g : α → α → Bool) (d : α) (xs : List α) :
    pairCount g xs = ((Finset.range xs.length ×ˢ Finset.range xs.length).filter
      fun q => q.1 < q.2 ∧ g (xs.getD q.1 d) (xs.getD q.2 d) = true).card := by
  rw [Finset.card_filter, Finset.sum_product]
  induction xs with
  | nil => simp [pairCount]
  | cons x xs ih =>
    rw [pairCount, ih, List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ',
      countP_eq_sum_range _ d]
    simp only [Finset.sum_range_succ', lt_self_iff_false, false_and, ite_false, add_zero,
      Nat.not_lt_zero, Nat.zero_lt_succ, true_and, List.getD_cons_succ, List.getD_cons_zero,
      Nat.add_lt_add_iff_right]
    omega

/-- Two sets of pairs of indices below `n` defined by predicates that agree on them have the same
cardinality. -/
theorem card_filter_range_product_congr {n : ℕ} {P Q : ℕ × ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ a b, a < n → b < n → (P (a, b) ↔ Q (a, b))) :
    ((Finset.range n ×ˢ Finset.range n).filter P).card =
      ((Finset.range n ×ˢ Finset.range n).filter Q).card := by
  refine congrArg Finset.card (Finset.filter_congr fun q hq => ?_)
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
  exact h q.1 q.2 hq.1 hq.2

end MaskCount
