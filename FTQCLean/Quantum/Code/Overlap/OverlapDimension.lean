/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Overlap.ProductOverlap

/-!
# Dimension rigidity at maximum product overlap

The overlap loss `ε = 1 − P` of a distance-two code on `n ≥ 4`
sites of dimension `q` satisfies `(n−1+2ε)ε ≥ 2` whenever the code
dimension exceeds `1+(n−1)(q−1)²` and `P ≥ 1/2`. In particular
a qubit code attaining `P=1−2/n` has dimension at most `n`.

Exclude the chosen basis word and the words differing in exactly two
specified positions where one position is fixed and the other is free.
A disagreement at the fixed site can now be charged only `2ε` in
the weighted overlap bound. Every non-excluded word with a disagreement
at just this site pays a complementary charge of `2P`.
-/

open Finset Module

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
  {Q : QCode (ι → X)} {x y : ι → X}

private def pairList (x : ι → X) (i : ι) :
    Option (Σ j : {j // j ≠ i}, {a // a ≠ x i} × {b // b ≠ x j}) → (ι → X)
  | none => x
  | some ⟨j, a, b⟩ => fun t => if t = i then a else if t = j.val then b else x t

omit [Fintype X] in
private theorem cost_outside_pairList (i : ι) (hy : y ∉ Set.range (pairList x i))
    {P : ℝ} (hp : 0 ≤ P) (h1 : P ≤ 1) :
    2 ≤ ∑ j, regionalCost x y {j} (if j = i then 2 * (1 - P) else 1)
      (if j = i then 2 * P else 1) := by
  let a (j : ι) := if j = i then 2 * (1 - P) else 1
  let b (j : ι) := if j = i then 2 * P else 1
  let f (j : ι) := regionalCost x y {j} (a j) (b j)
  have ha (j : ι) : 0 ≤ a j := by unfold a; split <;> linarith
  have hb (j : ι) : 0 ≤ b j := by unfold b; split <;> linarith
  have hn (j : ι) (_ : j ∈ univ) : 0 ≤ f j := by
    unfold f regionalCost
    split <;> split <;> linarith [ha j, hb j]
  have hs (j : ι) (hj : x j ≠ y j) (hu : ∀ t, t ≠ j → x t = y t) :
      2 ≤ ∑ t, f t := by
    refine le_trans ?_ (single_le_sum hn (mem_univ j))
    have he : f j = a j + b j := by
      have h₁ : ¬ ∀ t ∈ ({j} : Finset ι), x t = y t := fun h => hj (h j (mem_singleton_self _))
      have h₂ : ∀ t ∈ ({j} : Finset ι)ᶜ, x t = y t :=
        fun t ht => hu t (fun h => mem_compl.mp ht (mem_singleton.mpr h))
      unfold f
      rw [regionalCost, ite_eq_right h₁, ite_eq_left h₂, sub_zero]
    rw [he]
    unfold a b
    split <;> linarith
  change 2 ≤ ∑ j, f j
  by_cases h : ∃ j, j ≠ i ∧ x j ≠ y j
  · obtain ⟨j, hji, hj⟩ := h
    by_cases hk : ∃ k, k ≠ i ∧ k ≠ j ∧ x k ≠ y k
    · obtain ⟨k, hki, hkj, hk⟩ := hk
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := f)
        (subset_univ ({k,j} : Finset ι)) fun t ht _ => hn t ht)
      rw [sum_pair hkj]
      have hle (t : ι) (hti : t ≠ i) (ht : x t ≠ y t) : 1 ≤ f t := by
        have h₀ : ¬ ∀ j ∈ ({t} : Finset ι), x j = y j := fun h => ht (h t (mem_singleton_self _))
        unfold f
        rw [regionalCost, ite_eq_right h₀, sub_zero]
        rw [show a t = 1 by simp [a, hti]]
        split <;> linarith [hb t]
      linarith [hle j hji hj, hle k hki hk]
    push Not at hk
    by_cases hi : x i = y i
    · exact hs j hj (fun t ht => if hti : t = i then hti ▸ hi else hk t hti ht)
    · refine (hy ⟨some ⟨⟨j, hji⟩, ⟨y i, Ne.symm hi⟩, ⟨y j, Ne.symm hj⟩⟩, ?_⟩).elim
      funext t
      by_cases ht : t = i
      · simp [pairList, ht]
      by_cases ht' : t = j
      · simp [pairList, ht', hji]
      · simp [pairList, ht, ht', hk t ht ht']
  · push Not at h
    exact hs i (fun he => hy ⟨none, funext fun t => if ht : t = i then ht ▸ he
      else h t ht⟩) h

/-- The product-overlap loss increases once the dimension exceeds the
number of weight-two alternatives through a fixed site, plus one. -/
theorem DistGE.basisOverlap_loss_mul (hd : Q.DistGE 2) (hn : 4 ≤ Fintype.card ι)
    (hk : (Fintype.card ι - 1) * (Fintype.card X - 1) ^ 2 + 1 < finrank ℂ Q)
    (hp : 1 ≤ 2 * Q.basisOverlap x) :
    let ε := 1 - Q.basisOverlap x
    2 ≤ ε * (Fintype.card ι - 1 + 2 * ε) := by
  let P := Q.basisOverlap x
  have hp' : 0 < P := by unfold P; linarith
  have h1 : P ≤ 1 := by
    have hn' : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    have hb := hd.basisOverlap_le (by omega) hn x
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card ι by linarith)).1
    unfold P
    linarith
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card ι by omega)
  have hcard : Fintype.card (Option (Σ j : {j // j ≠ i},
      {a // a ≠ x i} × {b // b ≠ x j})) < finrank ℂ Q := by
    simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_prod, ne_eq,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, sum_const, card_univ, smul_eq_mul]
    simpa only [sq] using hk
  have he := basisOverlap_weighted (pairList x i) hcard (show x ∈ Set.range _ from ⟨none, rfl⟩)
    (fun j => {j}) (fun j => hd {j} (by simp)) hp'
    (fun j => if j = i then 2 * (1 - P) else 1) (fun j => if j = i then 2 * P else 1)
    (fun j => by split <;> positivity) (fun j => by unfold P; split <;> linarith)
    (fun _ h => cost_outside_pairList i h hp'.le h1)
  rw [← sum_erase_add univ _ (mem_univ i)] at he
  have hs : (∑ j ∈ univ.erase i, if j = i then 2 * (1 - P) else 1) = Fintype.card ι - 1 := by
    rw [sum_congr rfl (fun j hj => ite_eq_right (mem_erase.mp hj).1), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  simpa only [hs, ↓reduceIte] using he

/-- Above four sites, at the sharp overlap boundary the dimension
cannot exceed `1+(n−1)(q−1)²`. -/
theorem DistGE.finrank_le_of_basisOverlap_eq (hd : Q.DistGE 2) (hn : 5 ≤ Fintype.card ι)
    (he : (Fintype.card ι : ℝ) * Q.basisOverlap x + 2 = Fintype.card ι) :
    finrank ℂ Q ≤ (Fintype.card ι - 1) * (Fintype.card X - 1) ^ 2 + 1 := by
  by_contra! hk
  have hn' : (5 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hpos : (0 : ℝ) < Fintype.card ι := by linarith
  have hp : 1 < 2 * Q.basisOverlap x := by
    apply (mul_lt_mul_iff_right₀ hpos).1
    linarith
  have h1 : Q.basisOverlap x < 1 := by
    apply (mul_lt_mul_iff_right₀ hpos).1
    linarith
  have h := hd.basisOverlap_loss_mul (by omega) hk hp.le
  linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hp)]

/-- The maximum dimension of a qubit code attaining the overlap bound
is at most its length, including the endpoint `n=4` by Singleton. -/
theorem DistGE.finrank_le_length_of_basisOverlap_eq (hd : Q.DistGE 2)
    (hn : 4 ≤ Fintype.card ι) (hq : Fintype.card X = 2)
    (he : (Fintype.card ι : ℝ) * Q.basisOverlap x + 2 = Fintype.card ι) :
    finrank ℂ Q ≤ Fintype.card ι := by
  by_cases h : 5 ≤ Fintype.card ι
  · have hb := hd.finrank_le_of_basisOverlap_eq h he
    rw [hq] at hb
    norm_num at hb
    omega
  by_contra! hk
  have hb := singleton_bound (δ := 1) (show 2 ≤ finrank ℂ Q by omega) hd
  rw [hq, show Fintype.card ι = 4 by omega] at hb
  norm_num at hb
  omega

end QCode
