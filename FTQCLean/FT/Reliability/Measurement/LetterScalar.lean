/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.LetterCount
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Detecting a wrong multiplier

We count equations on nonzero field elements, so the
estimate is stated directly in terms of the number of kernel elements.
The last coefficient has the fixed value one. It can be omitted by taking
its additive map to be zero.
-/

open Matrix Finset

namespace Reliability.Letters

noncomputable section

variable {K ι : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Points where an additive map agrees with scalar multiplication. -/
def agree (A : K →+ K) (a : K) : Finset K := {x : K | A x = a * x}

theorem distinct_bound (A : K →+ K) {a b : K} (hab : a ≠ b) :
    (agree A a).card * (agree A b).card ≤ Fintype.card K := by
  rw [← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p ↦ p.1 + p.2) (fun _ _ ↦ mem_univ _) ?_
  rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  change x + y = u + v at h
  have he : x - u = v - y := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm u v))
  have ha : A (x - u) = a * (x - u) := by
    rw [map_sub, (mem_filter.mp hx).2, (mem_filter.mp hu).2, mul_sub]
  have hb : A (x - u) = b * (x - u) := by
    rw [he, map_sub, (mem_filter.mp hv).2, (mem_filter.mp hy).2, mul_sub]
  have he' : x = u := by
    by_contra hn
    exact hab (mul_right_cancel₀ (sub_ne_zero.mpr hn) (ha.symm.trans hb))
  subst u
  exact Prod.ext rfl (add_left_cancel h)

/-- The unique multiplier agreeing on more than the square root of the field
size, with zero used in the absence of such a multiplier. -/
def decode (A : K →+ K) : K :=
  if h : ∃ a : K, Fintype.card K < (agree A a).card ^ 2 then Classical.choose h else 0

theorem decode_eq (A : K →+ K) {a : K}
    (h : Fintype.card K < (agree A a).card ^ 2) : decode A = a := by
  have hex : ∃ b : K, Fintype.card K < (agree A b).card ^ 2 := ⟨a, h⟩
  rw [decode, dite_eq_left hex]
  have hs := Classical.choose_spec hex
  by_contra hne
  have hcard := distinct_bound A hne
  rcases le_total (agree A a).card (agree A (Classical.choose hex)).card with h₁ | h₂
  · rw [sq] at h
    exact (not_lt_of_ge ((Nat.mul_le_mul_right _ h₁).trans hcard)) h
  · rw [sq] at hs
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ h₂).trans hcard)) hs

theorem card_agree_le (A : K →+ K) {a : K} (ha : a ≠ decode A)
    {g : ℕ} (hg : Fintype.card K < (g + 1) ^ 2) :
    (agree A a).card ≤ g := by
  by_contra! h
  exact ha (decode_eq A (hg.trans_le (Nat.pow_le_pow_left h 2))).symm

variable (A : ι → K →+ K) (C : K →+ K)

/-- The vector of ratios including the constant column. -/
def ratios (x : K) : (ι → K) × K := (fun j ↦ A j x / x, C x / x)

/-- Specified before drawing the random coefficients. -/
def predicted : (ι → K) × K := (fun j ↦ decode (A j), decode C)

theorem ratios_bound [Fintype ι] {g : ℕ} (hg : Fintype.card K < (g + 1) ^ 2)
    (t : (ι → K) × K) (ht : t ≠ predicted A C) :
    #{x ∈ (univ.erase (0 : K)) | ratios A C x = t} ≤ g := by
  by_cases he : t.1 = (predicted A C).1
  · have hn : t.2 ≠ decode C := fun h ↦ ht (Prod.ext he h)
    refine le_trans (card_le_card ?_) (card_agree_le C hn hg)
    intro x hx
    obtain ⟨hx0, h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, (div_eq_iff (mem_erase.mp hx0).1).mp
      (congrArg Prod.snd h)⟩
  obtain ⟨i,hi⟩ : ∃ i, t.1 i ≠ decode (A i) := by
    by_contra! h
    exact he (funext h)
  refine le_trans (card_le_card ?_) (card_agree_le (A i) hi hg)
  intro x hx
  obtain ⟨hx0, h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, (div_eq_iff (mem_erase.mp hx0).1).mp
    (congrFun (congrArg Prod.fst h) i)⟩

variable [Fintype ι]

omit [Fintype K] [DecidableEq K] in
theorem ratio_equation (v : ι → K) {x : K} (hx : x ≠ 0) (b : K) :
    evaluate v (ratios A C x) = b ↔
      (∑ j, v j * A j x) + C x = b * x := by
  change (∑ j, v j * (A j x / x)) + C x / x = b ↔ _
  rw [← mul_left_inj' hx, add_mul, sum_mul]
  simp [mul_assoc, hx]

/-- The nonzero part of the kernel of the difference from a scalar. -/
def witnesses (v : ι → K) (b : K) : Finset K :=
  {x ∈ univ.erase (0 : K) | (∑ j, v j * A j x) + C x = b * x}

variable [DecidableEq ι]

/-- A finite form of the scalar lemma, simultaneous over the proposed scalar.
For a field of size `Q`, use `g` equal to the integer part of its square root.
A binary map of defect rank at most `r` gives at least `Q / 2^r - 1` witnesses. -/
theorem wrong_multiplier {g : ℕ} (hg : Fintype.card K < (g + 1) ^ 2)
    (h : ℕ) (bad : Finset (ι → K))
    (hbad : ∀ v ∈ bad, ∃ b : K, b ≠ (∑ j, v j * decode (A j)) + decode C ∧
      h ≤ (witnesses A C v b).card) :
    bad.card * (h * (h - g)) * Fintype.card K ≤
      (Fintype.card K - 1) * ((Fintype.card K - 1) * Fintype.card (ι → K)) := by
  have hc : #(univ.erase (0 : K)) = Fintype.card K - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ]
  rw [← hc]
  refine exceptional_count (ratios_bound A C hg) h bad ?_
  intro v hv
  obtain ⟨b, hb, hw⟩ := hbad v hv
  refine ⟨b, hb, hw.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hx0, he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx0, (ratio_equation A C v (mem_erase.mp hx0).1 b).mpr he⟩

end

end Reliability.Letters
