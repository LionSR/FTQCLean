/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.PhaseWords

/-!
# Balancing binary queries on a finite list

The ordinary second moment gives the square root discrepancy estimate.
Adding a multiple of the character of the sum of the list gives the
improved estimates needed at the two list sizes eight and twenty-six.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Reliability.Parity

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The sublist on which a query takes value zero. -/
def left (S : Finset (ι → F2)) (z : ι → F2) := S.filter fun x ↦ z ⬝ᵥ x = 0

/-- The sublist on which a query takes value one. -/
def right (S : Finset (ι → F2)) (z : ι → F2) := S.filter fun x ↦ z ⬝ᵥ x ≠ 0

theorem sizes (S : Finset (ι → F2)) (z : ι → F2) :
    (left S z).card + (right S z).card = S.card :=
  card_filter_add_card_filter_not _

/-- The signed difference between the two sizes. -/
def bias (S : Finset (ι → F2)) (z : ι → F2) : ℤ :=
  (left S z).card - (right S z).card

theorem bias_eq (S : Finset (ι → F2)) (z : ι → F2) :
    bias S z = (S.card : ℤ) - 2 * (right S z).card := by
  have := sizes S z
  unfold bias
  omega

private theorem to_sign (z x : ι → F2) :
    PhaseCut.sign z x = if z ⬝ᵥ x = 0 then 1 else -1 := by
  rw [PhaseCut.sign_eq]
  rcases F2.eq_zero_or_eq_one (z ⬝ᵥ x) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

private theorem cast_bias (S : Finset (ι → F2)) (z : ι → F2) :
    (bias S z : ℂ) = ∑ x ∈ S, PhaseCut.sign z x := by
  have cnt (p : (ι → F2) → Prop) [DecidablePred p] :
      ((S.filter p).card : ℂ) = ∑ x ∈ S, if p x then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simp only [bias, left, right, Int.cast_sub, Int.cast_natCast, cnt, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ by rw [to_sign]; split <;> simp_all

theorem second_moment [DecidableEq ι] (S : Finset (ι → F2)) :
    ∑ z, (bias S z) ^ 2 = (Fintype.card (ι → F2) : ℤ) * S.card := by
  classical
  have ortho (x y : ι → F2) : ∑ z, PhaseCut.sign z x * PhaseCut.sign z y =
      if x = y then (Fintype.card (ι → F2) : ℂ) else 0 := by
    have hc (z : ι → F2) : conj (PhaseCut.sign z x) = PhaseCut.sign z x := by
      simp [PhaseCut.sign_eq]
    simpa only [hc] using PhaseCut.orthogonal_sign x y
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, cast_bias, sq, sum_mul_sum, Int.cast_mul,
    Int.cast_natCast]
  rw [sum_comm]
  calc
    _ = ∑ x ∈ S, (Fintype.card (ι → F2) : ℂ) := by
      refine sum_congr rfl fun x hx ↦ ?_
      rw [sum_comm]
      simp [ortho, hx]
    _ = _ := by simp [mul_comm]

private theorem prod_sign (S : Finset (ι → F2)) (z : ι → F2) :
    (-1 : ℂ) ^ (right S z).card = PhaseCut.sign z (∑ x ∈ S, x) := by
  rw [show PhaseCut.sign z (∑ x ∈ S, x) = ∏ x ∈ S, PhaseCut.sign z x by
    classical
    induction S using Finset.induction_on with
    | empty => simp [PhaseCut.sign_eq]
    | @insert x S hx ih =>
      rw [sum_insert hx, prod_insert hx, ← ih]
      simp only [PhaseCut.sign, dotProduct_add, map_add, AddChar.map_add_eq_mul]]
  simp_rw [to_sign, show ∀ x : ι → F2, (if z ⬝ᵥ x = 0 then (1 : ℂ) else -1) =
      if z ⬝ᵥ x ≠ 0 then -1 else 1 from fun x ↦ by simp]
  rw [← prod_filter, prod_const]
  rfl

theorem parity_sum [DecidableEq ι] (S : Finset (ι → F2)) :
    0 ≤ ∑ z, (-1 : ℤ) ^ (right S z).card := by
  classical
  have h : ∑ z, (-1 : ℤ) ^ (right S z).card =
      if 0 = ∑ x ∈ S, x then (Fintype.card (ι → F2) : ℤ) else 0 := by
    apply Int.cast_injective (α := ℂ)
    have h₀ (z : ι → F2) : PhaseCut.sign z 0 = 1 := by simp [PhaseCut.sign_eq]
    push_cast
    simp_rw [prod_sign]
    simpa only [h₀, map_one, one_mul] using
      PhaseCut.orthogonal_sign (0 : ι → F2) (∑ x ∈ S, x)
  rw [h]
  split <;> simp

/-- A single strict inequality includes the ordinary second moment
and a correction accounting for the difference modulo four. -/
theorem split (S : Finset (ι → F2)) {c : ℤ} (hc : 0 ≤ c)
    (ht : (S.card : ℤ) + c < (S.card : ℤ) ^ 2) :
    ∃ z, (bias S z) ^ 2 < S.card + c * (-1 : ℤ) ^ (right S z).card := by
  classical
  by_contra! h
  have h₀ : (bias S 0) = S.card ∧ (right S 0).card = 0 := by
    simp [bias_eq, right]
  have hsum := sum_lt_sum (s := univ) (fun z _ ↦ h z)
    ⟨0, mem_univ _, by simpa [h₀.1, h₀.2] using ht⟩
  rw [second_moment, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact (not_lt_of_ge (le_add_of_nonneg_right (mul_nonneg hc (parity_sum S)))) hsum

theorem square_split (S : Finset (ι → F2)) (ht : 1 < S.card) :
    ∃ z, (bias S z) ^ 2 < S.card := by
  have h : (1 : ℤ) < S.card := by exact_mod_cast ht
  simpa using split S (c := 0) le_rfl (by nlinarith)

end

end Reliability.Parity
