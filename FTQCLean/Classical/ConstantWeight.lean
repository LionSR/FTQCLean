/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Cyclic.GolayDesign
import FTQCLean.Classical.Cyclic.ExtendedTernaryGolay
import FTQCLean.Classical.ReedMuller.ExtendedHammingDesign
import FTQCLean.Classical.PerfectCodeDesign
import Mathlib.Algebra.Order.Chebyshev

/-!
# Constant-weight codes: the Johnson bound and Steiner systems

A binary constant-weight code of length `n`, weight `w` and minimum distance `2δ` is a family of
`w`-subsets of an `n`-set any two of which share fewer than `t = w - δ + 1` points
(`ConstantWeight.IsPacking`): `d(A, B) = 2(w - |A ∩ B|)`. Its largest size is `A(n, 2δ, w)`.

* **Johnson bound** (`ConstantWeight.card_le_johnson`). For `t ≤ w`,
  `A(n, 2δ, w) ≤ ⌊n/w ⌊(n-1)/(w-1) ⌊ ⋯ ⌊(n-t+1)/(w-t+1)⌋ ⋯ ⌋⌋⌋` (`ConstantWeight.johnson`).
  The words through a point form a code of length `n - 1` and weight `w - 1` with the same
  distance, and every word has `w` points.
* **Johnson's second bound** (`ConstantWeight.card_mul_le`):
  `|F| (w² - n(t - 1)) ≤ n (w - t + 1)`, by Cauchy–Schwarz on the number of words through each
  point. For example `A(9, 6, 4) = 3` (`ConstantWeight.A_9_6_4`), where the first bound gives `4`.
* **Derived codes** (`ConstantWeight.isPacking_derived`). The words containing a fixed `s`-set
  `S`, with `S` removed, form a code of length `n - s`, weight `w - s` with `t - s`.
* **Steiner systems** (`ConstantWeight.isPacking_of_steiner`). The blocks of an `S(t, w, n)`
  pairwise share fewer than `t` points, so they form an optimal code when the Johnson bound
  equals `C(n, t) / C(w, t)`.

With the Steiner systems `S(5, 8, 24)`, `S(5, 6, 12)` and `S(3, 4, 8)` (Golay codes and the
extended Hamming code) and their derived systems this gives the exact values
`A(24, 8, 8) = 759`, `A(23, 8, 7) = 253`, `A(22, 8, 6) = 77`, `A(21, 8, 5) = 21`,
`A(12, 4, 6) = 132`, `A(11, 4, 5) = 66`, `A(10, 4, 4) = 30`, `A(9, 4, 3) = 12`,
`A(8, 4, 4) = 14` and `A(7, 4, 3) = 7` (`ConstantWeight.A_24_8_8` etc., stated with
`ConstantWeight.MaxSize`).

## References

* S. M. Johnson, *A new upper bound for error-correcting codes*, IRE Trans. IT-8 (1962).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 17, §2.
-/

open Finset

namespace ConstantWeight

/-- A family of `w`-sets any two of which share fewer than `t` points. -/
def IsPacking {X : Type*} [DecidableEq X] (F : Finset (Finset X)) (w t : ℕ) : Prop :=
  (∀ A ∈ F, #A = w) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) < t

/-- The Johnson bound `⌊n/w ⌊(n-1)/(w-1) ⌊ ⋯ ⌋⌋⌋` with `t` nested floors. -/
def johnson : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | n, w, t + 1 => n * johnson (n - 1) (w - 1) t / w

theorem johnson_succ (n w t : ℕ) : johnson n w (t + 1) = n * johnson (n - 1) (w - 1) t / w :=
  rfl

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Derived codes.** The words containing `S`, with `S` removed. -/
def derived (F : Finset (Finset X)) (S : Finset X) : Finset (Finset {y // y ∉ S}) :=
  (F.filter (S ⊆ ·)).image fun b => b.subtype (· ∉ S)

omit [Fintype X] in
theorem card_subtype_notMem (b S : Finset X) : #(b.subtype (· ∉ S)) = #(b \ S) := by
  rw [card_subtype]
  congr 1
  ext y
  simp

omit [Fintype X] in
theorem subtype_inter (b b' S : Finset X) :
    b.subtype (· ∉ S) ∩ b'.subtype (· ∉ S) = (b ∩ b').subtype (· ∉ S) := by
  ext y
  simp

omit [Fintype X] in
theorem subtype_injOn (F : Finset (Finset X)) (S : Finset X) :
    Set.InjOn (fun b => b.subtype (· ∉ S)) (F.filter (S ⊆ ·) : Set (Finset X)) := by
  intro b hb b' hb' h
  simp only [coe_filter, Set.mem_ofPred_eq] at hb hb'
  ext y
  by_cases hy : y ∈ S
  · exact ⟨fun _ => hb'.2 hy, fun _ => hb.2 hy⟩
  · have := congrArg (⟨y, hy⟩ ∈ ·) h
    simpa using this

omit [Fintype X] in
theorem card_derived (F : Finset (Finset X)) (S : Finset X) :
    #(derived F S) = #(F.filter (S ⊆ ·)) :=
  card_image_of_injOn (subtype_injOn F S)

omit [Fintype X] in
/-- The derived code is a packing with parameters `w - |S|`, `t - |S|`. -/
theorem isPacking_derived {F : Finset (Finset X)} {w t : ℕ} (hF : IsPacking F w t)
    (S : Finset X) : IsPacking (derived F S) (w - #S) (t - #S) := by
  constructor
  · intro A hA
    simp only [derived, mem_image, mem_filter] at hA
    obtain ⟨b, ⟨hb, hSb⟩, rfl⟩ := hA
    rw [card_subtype_notMem, card_sdiff_of_subset hSb, hF.1 b hb]
  · intro A hA B hB hAB
    simp only [derived, mem_image, mem_filter] at hA hB
    obtain ⟨b, ⟨hb, hSb⟩, rfl⟩ := hA
    obtain ⟨b', ⟨hb', hSb'⟩, rfl⟩ := hB
    have hne : b ≠ b' := fun h => hAB (h ▸ rfl)
    have h1 := hF.2 b hb b' hb' hne
    have hS : S ⊆ b ∩ b' := subset_inter hSb hSb'
    rw [subtype_inter, card_subtype_notMem, card_sdiff_of_subset hS]
    have := card_le_card hS
    omega

theorem card_notMem (S : Finset X) : Fintype.card {y // y ∉ S} = Fintype.card X - #S := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- Double counting: every word has `w` points. -/
theorem sum_card_filter_mem {F : Finset (Finset X)} {w : ℕ} (hw : ∀ A ∈ F, #A = w) :
    ∑ x, #(F.filter (x ∈ ·)) = w * #F := by
  simp only [card_filter]
  rw [sum_comm]
  rw [card_eq_sum_ones F, mul_sum, mul_one]
  refine sum_congr rfl fun A hA => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter, hw A hA]

/-- **The Johnson bound for constant-weight codes.** -/
theorem card_le_johnson {F : Finset (Finset X)} {w t : ℕ} (hF : IsPacking F w t) (htw : t ≤ w) :
    #F ≤ johnson (Fintype.card X) w t := by
  induction t generalizing X w F with
  | zero =>
    refine card_le_one.2 fun A hA B hB => ?_
    by_contra h
    exact absurd (hF.2 A hA B hB h) (Nat.not_lt_zero _)
  | succ t ih =>
    have hw : 0 < w := by omega
    rw [johnson_succ, Nat.le_div_iff_mul_le hw]
    have hx : ∀ x : X, #(F.filter (x ∈ ·)) ≤ johnson (Fintype.card X - 1) (w - 1) t := by
      intro x
      have hD := isPacking_derived hF {x}
      rw [card_singleton, Nat.add_sub_cancel] at hD
      have := ih hD (by omega)
      rw [card_derived, card_notMem, card_singleton] at this
      simpa using this
    have := sum_le_sum fun x (_ : x ∈ univ) => hx x
    rw [sum_card_filter_mem hF.1, sum_const, card_univ, smul_eq_mul] at this
    linarith

omit [Fintype X] in
/-- **Steiner systems are optimal packings**: two blocks of an `S(t, w, n)` share fewer than
`t` points. -/
theorem isPacking_of_steiner {B : Finset (Finset X)} {t w : ℕ} (hw : ∀ b ∈ B, #b = w)
    (hB : ∀ T : Finset X, #T = t → ∃! b ∈ B, T ⊆ b) : IsPacking B w t := by
  refine ⟨hw, fun A hA A' hA' hne => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
  obtain ⟨b, -, hu⟩ := hB T hTc
  exact hne ((hu A ⟨hA, hT.trans inter_subset_left⟩).trans
    (hu A' ⟨hA', hT.trans inter_subset_right⟩).symm)

/-! ### Exact values -/

/-- `A(n, 2(w - t + 1), w) = M`: the largest family of `w`-subsets of an `n`-set pairwise
sharing fewer than `t` points has `M` members. -/
def MaxSize (n w t M : ℕ) : Prop :=
  (∀ (Y : Type) [Fintype Y] [DecidableEq Y] (F : Finset (Finset Y)),
      Fintype.card Y = n → IsPacking F w t → #F ≤ M) ∧
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (F : Finset (Finset Y)),
      Fintype.card Y = n ∧ IsPacking F w t ∧ #F = M

theorem maxSize_of_steiner {n w t s M : ℕ} (hs : s ≤ t) (htw : t ≤ w) (hsn : s ≤ n)
    (h : ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Finset (Finset Y)),
      Fintype.card Y = n ∧ #B = M ∧ (∀ b ∈ B, #b = w) ∧
        ∀ T : Finset Y, #T = t → ∃! b ∈ B, T ⊆ b)
    (hJ : johnson (n - s) (w - s) (t - s) * (w - s).choose (t - s) = (n - s).choose (t - s)) :
    MaxSize (n - s) (w - s) (t - s) (johnson (n - s) (w - s) (t - s)) := by
  refine ⟨fun Y _ _ F hY hF => hY ▸ card_le_johnson hF (by omega), ?_⟩
  obtain ⟨Y, _, _, B, hY, -, hw, hB⟩ := h
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset Y)) (n := s)
    (by rw [card_univ, hY]; exact hsn)
  refine ⟨{y // y ∉ S}, inferInstance, inferInstance, derived B S, by rw [card_notMem, hY, hS],
    hS ▸ isPacking_derived (isPacking_of_steiner hw hB) S, ?_⟩
  have hc := PerfectCode.card_filter_mul_choose B hw hB S (by omega)
  rw [hS, hY] at hc
  rw [card_derived]
  have hpos : 0 < (w - s).choose (t - s) := Nat.choose_pos (by omega)
  exact Nat.eq_of_mul_eq_mul_right hpos (hc.trans hJ.symm)

/-- `A(24, 8, 8) = 759`. -/
theorem A_24_8_8 : MaxSize 24 8 5 759 :=
  maxSize_of_steiner (s := 0) (by norm_num) (by norm_num) (by norm_num)
    GolayDesign.exists_steiner_system_5_8_24 (by decide)

/-- `A(23, 8, 7) = 253`. -/
theorem A_23_8_7 : MaxSize 23 7 4 253 :=
  maxSize_of_steiner (n := 24) (w := 8) (t := 5) (s := 1) (by norm_num) (by norm_num)
    (by norm_num) GolayDesign.exists_steiner_system_5_8_24 (by decide)

/-- `A(22, 8, 6) = 77`. -/
theorem A_22_8_6 : MaxSize 22 6 3 77 :=
  maxSize_of_steiner (n := 24) (w := 8) (t := 5) (s := 2) (by norm_num) (by norm_num)
    (by norm_num) GolayDesign.exists_steiner_system_5_8_24 (by decide)

/-- `A(21, 8, 5) = 21`. -/
theorem A_21_8_5 : MaxSize 21 5 2 21 :=
  maxSize_of_steiner (n := 24) (w := 8) (t := 5) (s := 3) (by norm_num) (by norm_num)
    (by norm_num) GolayDesign.exists_steiner_system_5_8_24 (by decide)

/-- `A(12, 4, 6) = 132`. -/
theorem A_12_4_6 : MaxSize 12 6 5 132 :=
  maxSize_of_steiner (s := 0) (by norm_num) (by norm_num) (by norm_num)
    ExtendedTernaryGolay.exists_steiner_system_5_6_12 (by decide)

/-- `A(11, 4, 5) = 66`. -/
theorem A_11_4_5 : MaxSize 11 5 4 66 :=
  maxSize_of_steiner (n := 12) (w := 6) (t := 5) (s := 1) (by norm_num) (by norm_num)
    (by norm_num) ExtendedTernaryGolay.exists_steiner_system_5_6_12 (by decide)

/-- `A(10, 4, 4) = 30`. -/
theorem A_10_4_4 : MaxSize 10 4 3 30 :=
  maxSize_of_steiner (n := 12) (w := 6) (t := 5) (s := 2) (by norm_num) (by norm_num)
    (by norm_num) ExtendedTernaryGolay.exists_steiner_system_5_6_12 (by decide)

/-- `A(9, 4, 3) = 12`. -/
theorem A_9_4_3 : MaxSize 9 3 2 12 :=
  maxSize_of_steiner (n := 12) (w := 6) (t := 5) (s := 3) (by norm_num) (by norm_num)
    (by norm_num) ExtendedTernaryGolay.exists_steiner_system_5_6_12 (by decide)

/-- `A(8, 4, 4) = 14`. -/
theorem A_8_4_4 : MaxSize 8 4 3 14 :=
  maxSize_of_steiner (s := 0) (by norm_num) (by norm_num) (by norm_num)
    ExtendedHammingDesign.exists_steiner_system_3_4_8 (by decide)

/-- `A(7, 4, 3) = 7`. -/
theorem A_7_4_3 : MaxSize 7 3 2 7 :=
  maxSize_of_steiner (n := 8) (w := 4) (t := 3) (s := 1) (by norm_num) (by norm_num)
    (by norm_num) ExtendedHammingDesign.exists_steiner_system_3_4_8 (by decide)

/-! ### Johnson's second bound -/

theorem sum_sq_card_filter_mem (F : Finset (Finset X)) :
    ∑ x, #(F.filter (x ∈ ·)) ^ 2 = ∑ A ∈ F, ∑ B ∈ F, #(A ∩ B) := by
  simp only [card_filter, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  have : ∀ x, ((if x ∈ A then 1 else 0) * if x ∈ B then 1 else 0) =
      if x ∈ A ∩ B then 1 else 0 := by
    intro x
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]
  rw [sum_congr rfl fun x _ => this x, ← card_filter, filter_mem_eq_inter, univ_inter]

/-- **Johnson's second bound.** A family of `w`-sets of an `n`-set pairwise sharing fewer than
`t ≥ 1` points has `|F| (w² - n(t - 1)) ≤ n (w - t + 1)`. -/
theorem card_mul_le {F : Finset (Finset X)} {w t : ℕ} (hF : IsPacking F w t) (ht : 1 ≤ t)
    (htw : t ≤ w + 1) :
    (#F : ℤ) * (w ^ 2 - Fintype.card X * (t - 1)) ≤ Fintype.card X * (w - t + 1) := by
  set n := Fintype.card X
  set M := #F
  rcases Nat.eq_zero_or_pos M with hM | hM
  · rw [hM, Nat.cast_zero, zero_mul]
    have : (0 : ℤ) ≤ w - t + 1 := by omega
    positivity
  -- Cauchy–Schwarz on the degrees of the points
  have hcs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x : X => (#(F.filter (x ∈ ·)) : ℤ))
  have h1 : ∑ x : X, (#(F.filter (x ∈ ·)) : ℤ) = w * M := by
    exact_mod_cast sum_card_filter_mem hF.1
  have h2 : ∑ x : X, (#(F.filter (x ∈ ·)) : ℤ) ^ 2 ≤ w * M + M * (M - 1) * (t - 1) := by
    have h := sum_sq_card_filter_mem F
    have hle : ∑ A ∈ F, ∑ B ∈ F, #(A ∩ B) ≤ ∑ A ∈ F, (w + (M - 1) * (t - 1)) := by
      refine sum_le_sum fun A hA => ?_
      rw [← add_sum_erase F _ hA, inter_self, hF.1 A hA]
      refine Nat.add_le_add_left ?_ w
      have : ∑ B ∈ F.erase A, #(A ∩ B) ≤ ∑ B ∈ F.erase A, (t - 1) := by
        refine sum_le_sum fun B hB => ?_
        rw [mem_erase] at hB
        have := hF.2 A hA B hB.2 (Ne.symm hB.1)
        omega
      rw [sum_const, card_erase_of_mem hA, smul_eq_mul] at this
      exact this
    rw [sum_const, smul_eq_mul] at hle
    have : ∑ x : X, #(F.filter (x ∈ ·)) ^ 2 ≤ M * (w + (M - 1) * (t - 1)) := h ▸ hle
    have hc : ((∑ x : X, #(F.filter (x ∈ ·)) ^ 2 : ℕ) : ℤ) ≤
        ((M * (w + (M - 1) * (t - 1)) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast [Nat.cast_sub (show 1 ≤ M from hM), Nat.cast_sub ht] at hc
    linarith
  rw [card_univ, h1] at hcs
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have key : (M : ℤ) * (M * (w ^ 2 - n * (t - 1)) - n * (w - t + 1)) ≤ 0 := by
    nlinarith
  by_contra hcon
  push Not at hcon
  have := mul_pos hM' (sub_pos.2 hcon)
  linarith

/-- `A(9, 6, 4) = 3`: three `4`-subsets of a `9`-set pairwise meeting in at most one point, and
no four (Johnson's second bound; the first gives `4`). -/
theorem A_9_6_4 : MaxSize 9 4 2 3 := by
  refine ⟨fun Y _ _ F hY hF => ?_, ?_⟩
  · have := card_mul_le hF (by norm_num) (by norm_num)
    rw [hY] at this
    push_cast at this
    omega
  · refine ⟨Fin 9, inferInstance, inferInstance, {{0, 1, 2, 3}, {0, 4, 5, 6}, {1, 4, 7, 8}},
      by simp, ⟨?_, ?_⟩, rfl⟩
    · intro A hA
      simp only [mem_insert, mem_singleton] at hA
      rcases hA with rfl | rfl | rfl <;> rfl
    · intro A hA B hB hAB
      simp only [mem_insert, mem_singleton] at hA hB
      rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
        first | exact absurd rfl hAB | decide

end ConstantWeight
