/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.Algebra.Field.ZMod

/-!
# The first two Pless power moments of binary codes

For a binary linear code `C` of length `n` whose dual has no nonzero words of weight at most `2`
(`LinearCode.NoSmallDual`):

* `LinearCode.two_mul_sum_hammingNorm`: `2 ∑_{c ∈ C} wt(c) = n |C|`;
* `LinearCode.four_mul_sum_hammingNorm_sq`: `4 ∑_{c ∈ C} wt(c)² = n (n + 1) |C|`.

The proof counts directly. `wt(c) = ∑_i [c_i ≠ 0]`, and for every coordinate `i` exactly half the
codewords have `c_i = 1`: translation by a codeword with `c_i = 1` swaps the two halves. For
`i ≠ j` exactly a quarter have `c_i = c_j = 1`: codewords with `(c_i, c_j) = (1, 0)` and
`(0, 1)` exist, and translating by them permutes the four classes. The hypotheses say that the
unit vectors `e_i` and the sums `e_i + e_j` are not dual codewords, which gives these codewords.

These are the first two of the Pless identities, the moments of the MacWilliams transform. They
determine, for instance, the weight distribution of the extended Golay code.

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*,
  Information and Control 6 (1963).
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 5, §6.
-/

open Finset

namespace LinearCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dual of `C` contains no nonzero word of weight `≤ 2`. -/
def NoSmallDual (C : LinearCode (ZMod 2) ι) : Prop :=
  (∀ i, Pi.single i 1 ∉ C.dual) ∧ ∀ i j, i ≠ j → Pi.single i 1 + Pi.single j 1 ∉ C.dual

theorem noSmallDual_of_le_hammingNorm {C : LinearCode (ZMod 2) ι}
    (h : ∀ x ∈ C.dual, x ≠ 0 → 3 ≤ hammingNorm x) : NoSmallDual C := by
  classical
  refine ⟨fun i hi => ?_, fun i j hij hij' => ?_⟩
  · have h1 := h _ hi (by simp)
    have : hammingNorm (Pi.single i 1 : ι → ZMod 2) ≤ 1 := by
      rw [hammingNorm_single]
      exact one_ne_zero
    omega
  · have hne : (Pi.single i 1 + Pi.single j 1 : ι → ZMod 2) ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [hij] at this
    have h1 := h _ hij' hne
    have : hammingNorm (Pi.single i 1 + Pi.single j 1 : ι → ZMod 2) ≤ 2 := by
      refine (card_le_card (t := {i, j}) fun k hk => ?_).trans card_le_two
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply] at hk
      simp only [mem_insert, mem_singleton]
      by_contra hk'
      push Not at hk'
      simp [hk'.1, hk'.2] at hk
    omega

/-- The codewords of `C`. -/
noncomputable def words (C : LinearCode (ZMod 2) ι) : Finset (ι → ZMod 2) :=
  haveI := Classical.decPred (· ∈ C)
  univ.filter (· ∈ C)

theorem mem_words {C : LinearCode (ZMod 2) ι} {c : ι → ZMod 2} : c ∈ words C ↔ c ∈ C := by
  simp [words]

theorem eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  revert x
  decide

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

omit [Fintype ι] [DecidableEq ι] in
theorem add_add_cancel (c v : ι → ZMod 2) : c + v + v = c := by
  ext k
  simp only [Pi.add_apply]
  generalize c k = a
  generalize v k = b
  revert a b
  decide

/-- Translation by a codeword permutes the codewords. -/
theorem card_filter_translate {C : LinearCode (ZMod 2) ι} {v : ι → ZMod 2} (hv : v ∈ C)
    (P : (ι → ZMod 2) → Prop) [DecidablePred P] :
    #((words C).filter P) = #((words C).filter fun c => P (c + v)) := by
  refine card_nbij' (fun c => c + v) (fun c => c + v) (fun c hc => ?_) (fun c hc => ?_)
    (fun c _ => ?_) (fun c _ => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    refine ⟨C.add_mem hc.1 hv, ?_⟩
    rw [add_add_cancel]
    exact hc.2
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_words] at hc ⊢
    exact ⟨C.add_mem hc.1 hv, hc.2⟩
  · exact add_add_cancel c v
  · exact add_add_cancel c v

/-- Half the codewords have `c_i = 1`. -/
theorem two_mul_card_filter {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) (i : ι) :
    2 * #((words C).filter fun c => c i ≠ 0) = #(words C) := by
  obtain ⟨v, hv, hvi⟩ : ∃ v ∈ C, v i ≠ 0 := by
    by_contra h
    push Not at h
    refine hC.1 i (mem_dual.2 fun x hx => ?_)
    simp [dotProduct_single, h x hx]
  have hvi1 := eq_one_of_ne_zero hvi
  have h1 := card_filter_translate hv (fun c => c i ≠ 0)
  have h2 : ((words C).filter fun c => (c + v) i ≠ 0) = (words C).filter fun c => ¬ c i ≠ 0 := by
    refine filter_congr fun c _ => ?_
    simp only [Pi.add_apply, hvi1]
    generalize c i = a
    revert a
    decide
  rw [h2] at h1
  have := card_filter_add_card_filter_not (s := words C) fun c => c i ≠ 0
  omega

/-- A codeword with `c_i = 1` and `c_j = 0`. -/
theorem exists_mem_one_zero {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) {i j : ι}
    (hij : i ≠ j) : ∃ v ∈ C, v i = 1 ∧ v j = 0 := by
  obtain ⟨a, ha, hai⟩ : ∃ a ∈ C, a i ≠ 0 := by
    by_contra h
    push Not at h
    refine hC.1 i (mem_dual.2 fun x hx => ?_)
    simp [dotProduct_single, h x hx]
  obtain ⟨b, hb, hbij⟩ : ∃ b ∈ C, b i ≠ b j := by
    by_contra h
    push Not at h
    refine hC.2 i j hij (mem_dual.2 fun x hx => ?_)
    rw [dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one, h x hx]
    exact CharTwo.add_self_eq_zero _
  have hai1 := eq_one_of_ne_zero hai
  rcases zmod2_cases (a j) with haj | haj
  · exact ⟨a, ha, hai1, haj⟩
  · rcases zmod2_cases (b i) with hbi | hbi
    · have hbj : b j = 1 := by
        rw [hbi] at hbij
        exact eq_one_of_ne_zero (Ne.symm hbij)
      refine ⟨a + b, C.add_mem ha hb, ?_, ?_⟩
      · simp [hai1, hbi]
      · simp only [Pi.add_apply, haj, hbj]
        decide
    · have hbj : b j = 0 := by
        rw [hbi] at hbij
        revert hbij
        generalize b j = x
        revert x
        decide
      exact ⟨b, hb, hbi, hbj⟩

/-- A quarter of the codewords have `c_i = c_j = 1`, for `i ≠ j`. -/
theorem four_mul_card_filter {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) {i j : ι}
    (hij : i ≠ j) : 4 * #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) = #(words C) := by
  obtain ⟨v, hv, hvj, hvi⟩ := exists_mem_one_zero hC (Ne.symm hij)
  have h1 := card_filter_translate hv (fun c => c i ≠ 0 ∧ c j ≠ 0)
  have h2 : ((words C).filter fun c => (c + v) i ≠ 0 ∧ (c + v) j ≠ 0) =
      (words C).filter fun c => c i ≠ 0 ∧ ¬ c j ≠ 0 := by
    refine filter_congr fun c _ => ?_
    simp only [Pi.add_apply, hvi, hvj, add_zero]
    generalize c j = a
    generalize c i = b
    revert a b
    decide
  rw [h2] at h1
  have h3 := card_filter_add_card_filter_not (s := (words C).filter fun c => c i ≠ 0)
    fun c => c j ≠ 0
  rw [filter_filter, filter_filter] at h3
  have := two_mul_card_filter hC i
  omega

omit [DecidableEq ι] in
theorem hammingNorm_eq_sum (c : ι → ZMod 2) :
    hammingNorm c = ∑ i, if c i ≠ 0 then 1 else 0 := by
  rw [hammingNorm, card_filter]

/-- **First Pless power moment**: `2 ∑_{c ∈ C} wt(c) = n |C|`. -/
theorem two_mul_sum_hammingNorm {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) :
    2 * ∑ c ∈ words C, hammingNorm c = Fintype.card ι * #(words C) := by
  simp only [hammingNorm_eq_sum]
  rw [sum_comm, mul_sum]
  simp only [← card_filter]
  simp only [two_mul_card_filter hC, sum_const, card_univ, smul_eq_mul]

/-- **Second Pless power moment**: `4 ∑_{c ∈ C} wt(c)² = n (n + 1) |C|`. -/
theorem four_mul_sum_hammingNorm_sq {C : LinearCode (ZMod 2) ι} (hC : NoSmallDual C) :
    4 * ∑ c ∈ words C, hammingNorm c ^ 2 =
      Fintype.card ι * (Fintype.card ι + 1) * #(words C) := by
  have hsq : ∀ c : ι → ZMod 2, hammingNorm c ^ 2 =
      ∑ i, ∑ j, if c i ≠ 0 ∧ c j ≠ 0 then 1 else 0 := by
    intro c
    rw [hammingNorm_eq_sum, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ite_zero_mul_ite_zero, mul_one]
  simp only [hsq]
  rw [sum_comm]
  have hinner : ∀ i, ∑ c ∈ words C, ∑ j, (if c i ≠ 0 ∧ c j ≠ 0 then 1 else 0) =
      #((words C).filter fun c => c i ≠ 0) +
        ∑ j ∈ univ.erase i, #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) := by
    intro i
    rw [sum_comm, ← add_sum_erase _ _ (mem_univ i)]
    simp only [← card_filter, and_self]
  simp only [hinner, sum_add_distrib, mul_add, mul_sum]
  have h1 : ∀ i, 4 * #((words C).filter fun c => c i ≠ 0) = 2 * #(words C) := by
    intro i
    have := two_mul_card_filter hC i
    omega
  have h2 : ∀ i, ∀ j ∈ univ.erase i,
      4 * #((words C).filter fun c => c i ≠ 0 ∧ c j ≠ 0) = #(words C) :=
    fun i j hj => four_mul_card_filter hC (Ne.symm (ne_of_mem_erase hj))
  rw [sum_congr rfl fun i _ => h1 i]
  rw [sum_congr rfl fun i _ => sum_congr rfl (h2 i)]
  simp only [sum_const, card_univ, card_erase_of_mem (mem_univ _), smul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
  · rw [h]
    simp
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card ι = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hn, Nat.add_sub_cancel]
    ring

end LinearCode
