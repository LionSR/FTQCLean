/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Corners.Charge

/-!
# The cost of covering triangle corners

A four-incidence site can cover at most four corners, even
though it may anticommute on five pairs. In general the number
is at most a third of the squared load. This results in a flat
price from peak four through peak sixteen, then a decreasing
rational function with an integer rounding term.
-/

open Finset

namespace Symp.Checks.Corners

variable {D A B a b c d : ℕ}

/-- Pay `B/A` per incidence above three to cover both the
replacement of a triangle and its supply of repeated corners. -/
structure Price (D A B : ℕ) : Prop where
  pos : 0 < A
  four : 7 * A ≤ B
  large : ∀ d, 5 ≤ d → d ≤ D → (3 + d ^ 2 / 3) * A ≤ (d - 3) * B

theorem Price.flat (h : D ≤ 16) : Price D 1 7 := by
  refine ⟨by decide, by decide, fun d hd hd' => ?_⟩
  have hh : d ^ 2 + 72 ≤ 21 * d := by nlinarith
  omega

theorem Price.falling (h : 17 ≤ D) : Price D (D - 3) (3 + D ^ 2 / 3) := by
  have hw : 21 * D ≤ D ^ 2 + 72 := by nlinarith
  refine ⟨by omega, by omega, fun d hd hd' => ?_⟩
  rcases hd'.eq_or_lt with rfl | ht
  · exact (Nat.mul_comm _ _).le
  have h₁ : (d - 3) * (D - 4) ≥ 18 :=
    le_trans (show 18 ≤ 2 * 13 by decide) (by gcongr <;> omega)
  have h₂ : (d - 3) * (D - 3) ≥ 18 + (d - 3) := by
    rw [show D - 3 = D - 4 + 1 by omega, mul_add, mul_one]
    omega
  have h₃ : 18 + (d - 3) ≤ (d - 3) * (D - 3) := h₂
  have h₄ : (d ^ 2 + 9) * (D - 3) ≤ (d - 3) * (D ^ 2 + 8) := by
    have hi := Nat.mul_le_mul_left (D - d) h₃
    have hj : d - 3 ≤ (D - d) * (d - 3) := Nat.le_mul_of_pos_left _ (by omega)
    have hEq : (d - 3) * (D ^ 2 + 8) + (D - d) * 18 + (d - 3) =
        (d ^ 2 + 9) * (D - 3) + (D - d) * ((d - 3) * (D - 3)) := by
      zify [show 3 ≤ d by omega, show 3 ≤ D by omega, hd']
      ring
    linarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by decide)
  rw [← mul_assoc, mul_left_comm 3 (d - 3)]
  have hm : D ^ 2 % 3 ≤ 1 := by
    rw [Nat.pow_mod]
    have hh := Nat.mod_lt D (by decide : 0 < 3)
    interval_cases D % 3 <;> decide
  exact (Nat.mul_le_mul_right _ (show 3 * (3 + d ^ 2 / 3) ≤ d ^ 2 + 9 by omega)).trans
    (h₄.trans (Nat.mul_le_mul_left _ (by omega)))

theorem three_types (h : a + b + c = d) :
    a * c + b * c + a * b ≤ d ^ 2 / 3 := by
  rw [Nat.le_div_iff_mul_le (by decide), ← h]
  nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((a : ℤ) - c), sq_nonneg ((b : ℤ) - c)]

private theorem four_types (h : a + b + c = 4) :
    (if a + c ≤ 2 then 0 else a * c) + (if b + c ≤ 2 then 0 else b * c) +
      (if a + b ≤ 2 then 0 else a * b) ≤ 4 := by
  have ha : a ≤ 4 := by omega
  have hb : b ≤ 4 := by omega
  have hc : c ≤ 4 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> first | omega | decide

variable {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {U : Finset ι} {i : ι}

/-- Maximum number of triangle labels that can be supplied by
a given site, separated by the three local Pauli types. -/
theorem supply_bound (g : κ → Symp ι F2) (U : Finset ι) (i : ι) :
    #(supply g U i) ≤
      (if i ∈ U ∧ #(xr g i) + #(yr g i) ≤ 2 then 0 else #(xr g i) * #(yr g i)) +
      (if i ∈ U ∧ #(zr g i) + #(yr g i) ≤ 2 then 0 else #(zr g i) * #(yr g i)) +
      (if i ∈ U ∧ #(xr g i) + #(zr g i) ≤ 2 then 0 else #(xr g i) * #(zr g i)) :=
  (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (sources_card _ _ _ _) (sources_card _ _ _ _)))
    (sources_card _ _ _ _))

variable [Fintype ι]

theorem supply_le (g : κ → Symp ι F2) (U : Finset ι) (i : ι) :
    #(supply g U i) ≤ siteLoad g i ^ 2 / 3 := by
  refine (supply_bound g U i).trans (le_trans ?_ (three_types (count g i).symm))
  split_ifs <;> omega

theorem supply_three (hu : Clean g U) (hi : i ∈ U) (hl : siteLoad g i = 3) :
    #(supply g U i) = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := triangle hu hi hl
  simpa [h₁, h₂, h₃, hi] using supply_bound g U i

theorem supply_four (hi : i ∈ U) (hl : siteLoad g i = 4) : #(supply g U i) ≤ 4 := by
  have h := supply_bound g U i
  simp only [hi, true_and] at h
  exact h.trans (four_types ((count g i).symm.trans hl))

end Symp.Checks.Corners
