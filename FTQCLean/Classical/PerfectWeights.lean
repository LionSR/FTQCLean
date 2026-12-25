/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Vasilev
import FTQCLean.Classical.Lloyd

/-!
# The weight distribution of a perfect single-error-correcting code

Let `C` be a binary perfect single-error-correcting code of length `n` containing `0`, linear or
not, and let `A_w` be its number of words of weight `w`.

**Theorem** (`LinearCode.PerfectWeights.choose_succ`). For every `j`,

`C(n, j + 1) = (n - j) A_j + A_{j+1} + (j + 2) A_{j+2}`.

**Proof.** Each word `y` of weight `j + 1` lies within distance `1` of exactly one codeword `c`.
Count the pairs `(c, y)` by `c`: the neighbours of `c` are `c` itself and the `n` words
`c + e_i`, of weight `wt c + 1` or `wt c - 1` as `c_i` is `0` or `1`
(`LinearCode.PerfectWeights.card_filter_ball`). So a codeword of weight `j` has `n - j`
neighbours of weight `j + 1`, one of weight `j + 1` has one, and one of weight `j + 2` has `j + 2`.

**Corollaries.** Since `A_0 = 1` and `A_1 = A_2 = 0`, the recursion determines all the `A_w`:
**all perfect single-error-correcting codes of the same length containing `0` have the same
weight distribution** (`LinearCode.PerfectWeights.card_weight_eq`), that of the Hamming code. For
instance the Vasil'ev codes, which are not linear, have the weight distribution of the Hamming
code, and `6 A_3 = n (n - 1)` (`LinearCode.PerfectWeights.six_mul_card_weight_three`).

## References

* H. S. Shapiro and D. L. Slotnick, *On the mathematical theory of error-correcting codes*,
  IBM J. Res. Develop. 3 (1959).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 6, §10,
  Problem 10.
-/

open Finset

namespace LinearCode.PerfectWeights

open Vasilev (IsPerfect)

variable {ι : Type*} [Fintype ι]

/-! ### Neighbours -/

section Neighbours

variable [DecidableEq ι]

/-- Flipping the coordinate `i`. -/
def flip (c : ι → ZMod 2) (i : ι) : ι → ZMod 2 := c + Pi.single i 1

omit [Fintype ι] in
theorem flip_apply_self (c : ι → ZMod 2) (i : ι) : flip c i i = c i + 1 := by
  simp [flip]

omit [Fintype ι] in
theorem flip_apply_ne (c : ι → ZMod 2) {i j : ι} (h : j ≠ i) : flip c i j = c j := by
  simp [flip, h]

omit [Fintype ι] in
theorem flip_ne (c : ι → ZMod 2) (i : ι) : flip c i ≠ c := by
  intro h
  have := congrFun h i
  rw [flip_apply_self] at this
  exact one_ne_zero (add_eq_left.1 this)

omit [Fintype ι] in
theorem flip_injective (c : ι → ZMod 2) : Function.Injective (flip c) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne c hij] at this
  exact one_ne_zero (add_eq_left.1 this)

theorem hammingDist_flip (c : ι → ZMod 2) (i : ι) : hammingDist c (flip c i) = 1 := by
  rw [hammingDist, card_eq_one]
  refine ⟨i, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj
    simp [flip_apply_self]
  · simp [flip_apply_ne c hj, hj]

/-- The words at distance `1` from `c` are the flips of `c`. -/
theorem exists_flip {c y : ι → ZMod 2} (h : hammingDist c y = 1) : ∃ i, y = flip c i := by
  rw [hammingDist, card_eq_one] at h
  obtain ⟨i, hi⟩ := h
  refine ⟨i, funext fun j => ?_⟩
  have hj := congrArg (j ∈ ·) hi
  simp only [mem_filter, mem_univ, true_and, mem_singleton, eq_iff_iff] at hj
  by_cases hji : j = i
  · subst hji
    rw [flip_apply_self]
    have := hj.2 rfl
    generalize c j = a at this ⊢
    generalize y j = b at this ⊢
    revert a b
    decide
  · rw [flip_apply_ne c hji]
    by_contra hne
    exact hji (hj.1 (Ne.symm hne))

/-- The ball of radius `1` about `c`. -/
theorem ball_eq (c : ι → ZMod 2) :
    univ.filter (fun y => hammingDist c y ≤ 1) = insert c (univ.image (flip c)) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
    · exact Or.inl (hammingDist_eq_zero.1 h).symm
    · obtain ⟨i, rfl⟩ := exists_flip h
      exact Or.inr ⟨i, rfl⟩
  · rintro (rfl | ⟨i, rfl⟩)
    · simp
    · rw [hammingDist_flip]

/-- Flipping a `0` raises the weight, flipping a `1` lowers it. -/
theorem hammingNorm_flip (c : ι → ZMod 2) (i : ι) :
    hammingNorm (flip c i) = if c i = 0 then hammingNorm c + 1 else hammingNorm c - 1 := by
  unfold hammingNorm
  split_ifs with hci
  · have : (univ.filter fun j => flip c i j ≠ 0) = insert i (univ.filter fun j => c j ≠ 0) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [flip_apply_self, hci]
      · simp [flip_apply_ne c hj, hj]
    rw [this, card_insert_of_notMem (by simp [hci])]
  · have : (univ.filter fun j => flip c i j ≠ 0) = (univ.filter fun j => c j ≠ 0).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj
        have h2 : c j + 1 = 0 := by rw [LinearCode.eq_one_of_ne_zero hci]; rfl
        simp [flip_apply_self, h2]
      · simp [flip_apply_ne c hj, hj]
    rw [this, card_erase_of_mem (by simp [hci])]

/-- **Neighbours of a given weight.** -/
theorem card_filter_ball (c : ι → ZMod 2) (j : ℕ) :
    #((univ.filter fun y => hammingDist c y ≤ 1).filter fun y => hammingNorm y = j + 1) =
      (if hammingNorm c = j then Fintype.card ι - j else 0) +
        (if hammingNorm c = j + 1 then 1 else 0) +
          (if hammingNorm c = j + 2 then j + 2 else 0) := by
  rw [ball_eq, filter_insert, filter_image]
  have hnot : c ∉ (univ.filter fun i => hammingNorm (flip c i) = j + 1).image (flip c) := by
    simp only [mem_image, not_exists, not_and]
    exact fun i _ => flip_ne c i
  have himg : #((univ.filter fun i => hammingNorm (flip c i) = j + 1).image (flip c)) =
      (if hammingNorm c = j then Fintype.card ι - j else 0) +
        (if hammingNorm c = j + 2 then j + 2 else 0) := by
    rw [card_image_of_injective _ (flip_injective c)]
    simp only [hammingNorm_flip]
    have hsplit : (univ.filter fun i => (if c i = 0 then hammingNorm c + 1 else hammingNorm c - 1)
        = j + 1) = (univ.filter fun i => c i = 0 ∧ hammingNorm c = j) ∪
          (univ.filter fun i => c i ≠ 0 ∧ hammingNorm c = j + 2) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union]
      by_cases hci : c i = 0
      · simp [hci]
      · simp only [hci, ite_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
        have : 0 < hammingNorm c := hammingNorm_pos_iff.2 fun h => hci (by rw [h]; rfl)
        omega
    rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun i _ h1 h2 => h2.1 h1.1)]
    have hz : #(univ.filter fun i => c i = 0) = Fintype.card ι - hammingNorm c := by
      have := card_filter_add_card_filter_not (s := univ) fun i => c i = 0
      rw [card_univ] at this
      have h2 : hammingNorm c = #(univ.filter fun i => ¬ c i = 0) := rfl
      omega
    congr 1
    · by_cases hw : hammingNorm c = j
      · rw [hw] at hz
        simp only [hw, and_true, ite_true]
        exact hz
      · simp [hw]
    · by_cases hw : hammingNorm c = j + 2
      · simp only [hw, and_true, ite_true]
        rw [← hw]
        rfl
      · simp [hw]
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;>
    simp_all

end Neighbours

/-! ### The recursion -/

/-- The number of codewords of weight `w`. -/
def A (C : Finset (ι → ZMod 2)) (w : ℕ) : ℕ := #(C.filter fun c => hammingNorm c = w)

variable {C : Finset (ι → ZMod 2)}

/-- **The recursion for the weight distribution of a perfect code.** -/
theorem choose_succ (hC : IsPerfect C) (j : ℕ) :
    (Fintype.card ι).choose (j + 1) =
      (Fintype.card ι - j) * A C j + A C (j + 1) + (j + 2) * A C (j + 2) := by
  classical
  obtain ⟨hd, hcov⟩ := hC
  have hcount := card_hammingNorm_eq (α := ZMod 2) (ι := ι) (j + 1)
  rw [ZMod.card, show 2 - 1 = 1 from rfl, one_pow, one_mul] at hcount
  -- the balls partition the space
  have hpart : (univ.filter fun y : ι → ZMod 2 => hammingNorm y = j + 1) =
      C.biUnion fun c => (univ.filter fun y => hammingDist c y ≤ 1).filter
        fun y => hammingNorm y = j + 1 := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hy
      obtain ⟨c, hc, h⟩ := hcov y
      exact ⟨c, hc, by rwa [hammingDist_comm], hy⟩
    · rintro ⟨c, -, -, hy⟩
      exact hy
  have hdisj : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      Disjoint ((univ.filter fun y => hammingDist c y ≤ 1).filter
        fun y => hammingNorm y = j + 1)
        ((univ.filter fun y => hammingDist c' y ≤ 1).filter fun y => hammingNorm y = j + 1) := by
    intro c hc c' hc' hcc
    refine disjoint_filter_filter (ClassicalCode.disjoint_hammingBall (t := 1) ?_)
    exact hd c hc c' hc' hcc
  rw [← hcount, hpart, card_biUnion hdisj]
  simp only [card_filter_ball, sum_add_distrib]
  rw [← sum_filter, ← sum_filter, ← sum_filter]
  have e1 : ∑ c ∈ C.filter (fun c => hammingNorm c = j), (Fintype.card ι - j) =
      (Fintype.card ι - j) * A C j := by
    rw [sum_const, smul_eq_mul, mul_comm, A]
  have e2 : ∑ c ∈ C.filter (fun c => hammingNorm c = j + 1), 1 = A C (j + 1) := by
    rw [sum_const, smul_eq_mul, mul_one, A]
  have e3 : ∑ c ∈ C.filter (fun c => hammingNorm c = j + 2), (j + 2) = (j + 2) * A C (j + 2) := by
    rw [sum_const, smul_eq_mul, mul_comm, A]
  rw [e1, e2, e3]

/-- A code containing `0` has one word of weight `0`. -/
theorem A_zero (h0 : (0 : ι → ZMod 2) ∈ C) : A C 0 = 1 := by
  rw [A, card_eq_one]
  refine ⟨0, ?_⟩
  ext c
  simp only [mem_filter, hammingNorm_eq_zero, mem_singleton]
  constructor
  · exact fun h => h.2
  · rintro rfl
    exact ⟨h0, rfl⟩

/-- A perfect code containing `0` has no word of weight `1` or `2`. -/
theorem A_one_two (hC : IsPerfect C) (h0 : (0 : ι → ZMod 2) ∈ C) : A C 1 = 0 ∧ A C 2 = 0 := by
  have hsmall : ∀ w, 1 ≤ w → w ≤ 2 → A C w = 0 := by
    intro w hw1 hw2
    rw [A, card_eq_zero, filter_eq_empty_iff]
    intro c hc hcw
    have hne : c ≠ 0 := fun h => by rw [h, hammingNorm_zero] at hcw; omega
    have := hC.1 c hc 0 h0 hne
    rw [hammingDist_zero_right] at this
    omega
  exact ⟨hsmall 1 le_rfl (by norm_num), hsmall 2 (by norm_num) le_rfl⟩

/-- **The weight distribution of a perfect code does not depend on the code.** Two perfect
single-error-correcting codes of the same length, both containing `0`, have the same number of
words of each weight. -/
theorem card_weight_eq {ι' : Type*} [Fintype ι'] {C' : Finset (ι' → ZMod 2)}
    (hC : IsPerfect C) (hC' : IsPerfect C') (h0 : (0 : ι → ZMod 2) ∈ C)
    (h0' : (0 : ι' → ZMod 2) ∈ C') (hn : Fintype.card ι = Fintype.card ι') (w : ℕ) :
    A C w = A C' w := by
  have key : ∀ w, A C w = A C' w ∧ A C (w + 1) = A C' (w + 1) := by
    intro w
    induction w with
    | zero =>
      rw [A_zero h0, A_zero h0', (A_one_two hC h0).1, (A_one_two hC' h0').1]
      exact ⟨rfl, rfl⟩
    | succ w ih =>
      refine ⟨ih.2, ?_⟩
      have e := choose_succ hC w
      have e' := choose_succ hC' w
      rw [← hn, ← ih.1, ← ih.2] at e'
      have : (w + 2) * A C (w + 2) = (w + 2) * A C' (w + 2) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
  exact (key w).1

/-- **The number of weight-`3` words:** `6 A_3 = n (n - 1)`. -/
theorem six_mul_card_weight_three (hC : IsPerfect C) (h0 : (0 : ι → ZMod 2) ∈ C) :
    6 * A C 3 = Fintype.card ι * (Fintype.card ι - 1) := by
  obtain ⟨h1, h2⟩ := A_one_two hC h0
  have e := choose_succ hC 1
  rw [h1, h2, mul_zero, zero_add, zero_add] at e
  have h := LinearCode.QaryLloyd.two_mul_choose_two (Fintype.card ι)
  rw [show (1 + 1 : ℕ) = 2 from rfl, show (1 + 2 : ℕ) = 3 from rfl] at e
  rw [e] at h
  push_cast at h
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn | hn
  · rw [hn] at h ⊢
    push_cast at h
    omega
  · have : ((6 * A C 3 : ℕ) : ℤ) = ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hn]
      linear_combination h
    exact_mod_cast this

end LinearCode.PerfectWeights
