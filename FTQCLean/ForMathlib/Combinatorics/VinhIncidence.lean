/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Vinh's point–line incidence bound and sum-product over finite fields

For a finite field `𝔽_q`, points `P ⊆ 𝔽_q²` and non-vertical lines `L` (coded as `(m, b)` for
`y = m x + b`), Vinh's theorem states
`|I(P, L) - |P||L|/q| ≤ √(q |P| |L|)` (`Vinh.incidences_bound`).

The proof is a second-moment computation: every point lies on exactly `q` lines and two
distinct points lie on at most one common line, so the variance of `l ↦ |l ∩ P|` over all `q²`
lines is at most `q |P|`; Cauchy–Schwarz finishes.

As an application we get the Elekes-style sum-product estimate (`Vinh.sum_product`) and
Garaev's dichotomy (`Vinh.sum_product_dichotomy`): for `A ⊆ 𝔽_q^×`,
`|A+A||A·A| ≥ min(q|A|/2, |A|⁴/(4q))`.
-/

open Finset
open scoped Pointwise

namespace Vinh

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Number of points of `P` on the line `y = l.1 * x + l.2`. -/
def pts (P : Finset (F × F)) (l : F × F) : ℕ := #(P.filter fun p => p.2 = l.1 * p.1 + l.2)

/-- Number of incidences between points `P` and lines `L` (lines `y = m x + b` coded as
`(m, b)`). -/
def incidences (P L : Finset (F × F)) : ℕ := ∑ l ∈ L, pts P l

lemma card_lines_through (p : F × F) :
    #(univ.filter fun l : F × F => p.2 = l.1 * p.1 + l.2) = Fintype.card F := by
  rw [← card_univ]
  refine card_bij (fun l _ => l.1) (fun _ _ => mem_univ _) ?_ ?_
  · intro l hl l' hl' h
    simp only [mem_filter, mem_univ, true_and] at hl hl'
    ext
    · exact h
    · rw [h] at hl; linear_combination hl' - hl
  · intro m _
    exact ⟨(m, p.2 - m * p.1), by simp, rfl⟩

lemma card_lines_through_two {p p' : F × F} (h : p ≠ p') :
    #(univ.filter fun l : F × F => p.2 = l.1 * p.1 + l.2 ∧ p'.2 = l.1 * p'.1 + l.2) ≤ 1 := by
  rw [card_le_one]
  intro l hl l' hl'
  simp only [mem_filter, mem_univ, true_and] at hl hl'
  have hm : (l.1 - l'.1) * (p.1 - p'.1) = 0 := by linear_combination hl'.1 - hl.1 + hl.2 - hl'.2
  rcases mul_eq_zero.mp hm with hm | hm
  · have h1 : l.1 = l'.1 := sub_eq_zero.mp hm
    ext
    · exact h1
    · rw [h1] at hl; linear_combination hl'.1 - hl.1
  · have h1 : p.1 = p'.1 := sub_eq_zero.mp hm
    exact absurd (Prod.ext h1 (by rw [hl.1, hl.2, h1])) h

omit [Fintype F] in
lemma pts_eq_sum (P : Finset (F × F)) (l : F × F) :
    (pts P l : ℝ) = ∑ p ∈ P, if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0 := by
  rw [pts, card_filter]; push_cast; rfl

lemma sum_pts (P : Finset (F × F)) :
    ∑ l : F × F, (pts P l : ℝ) = Fintype.card F * #P := by
  simp only [pts_eq_sum]
  rw [sum_comm]
  rw [sum_congr rfl fun p _ => (show ∑ l : F × F, (if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0)
      = Fintype.card F by rw [← sum_filter, sum_const, card_lines_through]; simp)]
  rw [sum_const]; simp [mul_comm]

lemma sum_pts_sq_le (P : Finset (F × F)) :
    ∑ l : F × F, (pts P l : ℝ) ^ 2 ≤ Fintype.card F * #P + #P * (#P - 1) := by
  simp only [pts_eq_sum, sq, sum_mul_sum]
  rw [sum_comm]
  have hc : ∀ p ∈ P, ∀ p' ∈ P, ∑ l : F × F, (if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0) *
      (if p'.2 = l.1 * p'.1 + l.2 then (1 : ℝ) else 0) ≤ if p = p' then (Fintype.card F : ℝ)
      else 1 := by
    intro p _ p' _
    simp only [ite_zero_mul_ite_zero, mul_one]
    rw [← sum_filter, sum_const, nsmul_one]
    split_ifs with h
    · subst h; simp [card_lines_through]
    · exact_mod_cast card_lines_through_two h
  calc ∑ p ∈ P, ∑ l : F × F, ∑ p' ∈ P, _ = ∑ p ∈ P, ∑ p' ∈ P, ∑ l : F × F,
        (if p.2 = l.1 * p.1 + l.2 then (1 : ℝ) else 0) *
          (if p'.2 = l.1 * p'.1 + l.2 then (1 : ℝ) else 0) :=
        sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ p' ∈ P, (if p = p' then (Fintype.card F : ℝ) else 1) :=
        sum_le_sum fun p hp => sum_le_sum fun p' hp' => hc p hp p' hp'
    _ = ∑ p ∈ P, ((Fintype.card F : ℝ) + (#P - 1)) := by
        refine sum_congr rfl fun p hp => ?_
        rw [← add_sum_erase _ _ hp, ite_eq_left rfl,
          sum_congr rfl fun p' hp' => ite_eq_right (Ne.symm (ne_of_mem_erase hp')),
          sum_const, card_erase_of_mem hp, nsmul_one, Nat.cast_sub (card_pos.mpr ⟨p, hp⟩)]
        simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **Vinh's point–line incidence bound** over a finite field `𝔽_q`:
`|I(P, L) - |P||L|/q| ≤ √(q |P| |L|)`. -/
theorem incidences_bound (P L : Finset (F × F)) :
    |(incidences P L : ℝ) - #P * #L / Fintype.card F| ≤
      Real.sqrt (Fintype.card F * #P * #L) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos
  set d : F × F → ℝ := fun l => pts P l - #P / q
  have hsum : (incidences P L : ℝ) - #P * #L / q = ∑ l ∈ L, d l := by
    simp only [incidences, d, sum_sub_distrib, sum_const, nsmul_eq_mul]; push_cast; ring
  have hall : ∑ l : F × F, d l ^ 2 ≤ q * #P := by
    have h1 := sum_pts P
    have h2 := sum_pts_sq_le P
    have e : ∑ l : F × F, d l ^ 2 = ∑ l : F × F, (pts P l : ℝ) ^ 2 -
        2 * (#P / q) * ∑ l : F × F, (pts P l : ℝ) + q ^ 2 * (#P / q) ^ 2 := by
      simp only [d, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_prod, ← sum_mul, ← mul_sum, nsmul_eq_mul]
      push_cast; ring
    rw [e, h1]
    have : q ^ 2 * (#P / q) ^ 2 = (#P : ℝ) ^ 2 := by field_simp
    rw [this]
    have : 2 * (#P / q) * (q * #P) = 2 * (#P : ℝ) ^ 2 := by field_simp
    rw [this]
    have hP : (0 : ℝ) ≤ #P := by positivity
    nlinarith
  have hL : ∑ l ∈ L, d l ^ 2 ≤ q * #P :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ L) fun _ _ _ => sq_nonneg _).trans hall
  rw [hsum]
  apply Real.abs_le_sqrt
  calc (∑ l ∈ L, d l) ^ 2 ≤ #L * ∑ l ∈ L, d l ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ #L * (q * #P) := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by ring

lemma incidences_le (P L : Finset (F × F)) :
    (incidences P L : ℝ) ≤ #P * #L / Fintype.card F + Real.sqrt (Fintype.card F * #P * #L) := by
  have := (abs_sub_le_iff.mp (incidences_bound P L)).1
  linarith

/-- **Sum-product in finite fields** (Elekes' argument with Vinh's bound): for `A ⊆ 𝔽_q \ {0}`,
`|A|³ ≤ |A|² |A+A||A·A| / q + |A| √(q |A+A||A·A|)`. -/
theorem sum_product (A : Finset F) (h0 : (0 : F) ∉ A) :
    (#A : ℝ) ^ 3 ≤ #A ^ 2 * (#(A + A) * #(A * A)) / Fintype.card F +
      #A * Real.sqrt (Fintype.card F * (#(A + A) * #(A * A))) := by
  set P := (A + A) ×ˢ (A * A)
  set L := (A ×ˢ A).image fun ac : F × F => (ac.1, -(ac.1 * ac.2))
  have hL : #L = #A ^ 2 := by
    rw [card_image_of_injOn, card_product, sq]
    rintro ⟨a, c⟩ hac ⟨a', c'⟩ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    have ha : a ≠ 0 := fun h' => h0 (h' ▸ (mem_product.mp hac).1)
    obtain ⟨rfl, h2⟩ := h
    simp [mul_left_cancel₀ ha h2]
  have hpts : ∀ l ∈ L, #A ≤ pts P l := by
    intro l hl
    obtain ⟨⟨a, c⟩, hac, rfl⟩ := mem_image.mp hl
    obtain ⟨ha, hc⟩ := mem_product.mp hac
    refine card_le_card_of_injOn (fun d => (c + d, a * d)) (fun d hd => ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, P, mem_product]
      exact ⟨⟨add_mem_add hc hd, mul_mem_mul ha hd⟩, by ring⟩
    · intro d _ d' _ h
      simpa using congrArg Prod.fst h
  have hI : (#A : ℝ) * #L ≤ incidences P L := by
    have : #A * #L ≤ incidences P L := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hpts
    exact_mod_cast this
  have hV := incidences_le P L
  have hP : (#P : ℝ) = #(A + A) * #(A * A) := by rw [card_product]; push_cast; ring
  rw [hL] at hI hV
  push_cast at hI hV
  rw [hP] at hV
  have hs : Real.sqrt (Fintype.card F * (#(A + A) * #(A * A)) * (#A : ℝ) ^ 2) =
      Real.sqrt (Fintype.card F * (#(A + A) * #(A * A))) * #A := by
    rw [Real.sqrt_mul (by positivity), sq, Real.sqrt_mul_self (by positivity)]
  rw [hs] at hV
  rw [show (#A : ℝ) ^ 3 = #A * #A ^ 2 by ring]
  exact hI.trans (hV.trans (le_of_eq (by ring)))

/-- **Garaev's sum-product bound**: for nonempty `A ⊆ 𝔽_q \ {0}`, writing `N = |A+A||A·A|`,
either `N ≥ q|A|/2` or `N ≥ |A|⁴/(4q)`. -/
theorem sum_product_dichotomy (A : Finset F) (h0 : (0 : F) ∉ A) (hA : A.Nonempty) :
    Fintype.card F * #A / 2 ≤ (#(A + A) * #(A * A) : ℝ) ∨
      (#A : ℝ) ^ 4 ≤ 4 * Fintype.card F * (#(A + A) * #(A * A)) := by
  have h := sum_product A h0
  set N : ℝ := #(A + A) * #(A * A)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos
  have ha : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hN : 0 ≤ N := by positivity
  have h' : (#A : ℝ) ^ 2 ≤ #A * N / q + Real.sqrt (q * N) := by
    have e : (#A : ℝ) ^ 3 = #A * #A ^ 2 := by ring
    have e2 : (#A : ℝ) ^ 2 * N / q + #A * Real.sqrt (q * N) =
        #A * (#A * N / q + Real.sqrt (q * N)) := by ring
    rw [e, e2] at h
    exact le_of_mul_le_mul_left h ha
  by_cases hc : (#A : ℝ) ^ 2 / 2 ≤ #A * N / q
  · left
    rw [le_div_iff₀ hq] at hc
    nlinarith
  · right
    have hs : (#A : ℝ) ^ 2 / 2 ≤ Real.sqrt (q * N) := by linarith
    have := Real.sq_sqrt (show 0 ≤ q * N by positivity)
    have h2 : ((#A : ℝ) ^ 2 / 2) ^ 2 ≤ Real.sqrt (q * N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs 2
    nlinarith

end Vinh
