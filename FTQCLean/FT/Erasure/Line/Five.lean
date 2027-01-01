/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Stationary
import FTQCLean.Stabilizer.ErrorStructure.Erasure.BinaryPlane

/-!
# An overlapping two-check witness on five sites

At resolution two a section of five sites sees six independent starts.
The checks are Z on sites {0,2,3} and {1,2,4}. The product check
cancels site 2. Its contribution is essential.
-/

open Finset PatternLoss Real

namespace HazardLoss.Line

namespace FiveSite

/-- Two rows with column sequence a,b,a+b,a,b. -/
def checks : F2 × F2 →ₗ[F2] (Fin 5 → F2) where
  toFun x := ![x.1, x.2, x.1 + x.2, x.1, x.2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_add]

theorem checks_injective : Function.Injective checks := fun _ _ h =>
  Prod.ext (congrFun h 0) (congrFun h 1)

/-- The five-site Z-type stabilizer. -/
noncomputable def code : StabCode (Fin 5) :=
  (CSSCode.zType (LinearCode.dual checks.range)).toStabCode

private def count (E : Finset (Fin 5)) : ℕ :=
  let a := ({0, 2, 3} : Finset (Fin 5))
  let b := ({1, 2, 4} : Finset (Fin 5))
  let c := ({0, 1, 3, 4} : Finset (Fin 5))
  (if a ⊆ E then 1 else 0) + (if b ⊆ E then 1 else 0) + (if c ⊆ E then 1 else 0) -
    (if a ⊆ E ∧ b ⊆ E then 1 else 0)

private theorem count_eq (E : Finset (Fin 5)) : code.stabilizerCount E = count E := by
  have ha : checks (1, 0) ∈ LinearCode.supported E ↔ ({0, 2, 3} : Finset _) ⊆ E := by
    simp [LinearCode.mem_supported, Fin.forall_fin_succ, checks, insert_subset_iff]
  have hb : checks (0, 1) ∈ LinearCode.supported E ↔ ({1, 2, 4} : Finset _) ⊆ E := by
    simp [LinearCode.mem_supported, Fin.forall_fin_succ, checks, insert_subset_iff]
  have hc : checks (1, 1) ∈ LinearCode.supported E ↔ ({0, 1, 3, 4} : Finset _) ⊆ E := by
    simp [LinearCode.mem_supported, Fin.forall_fin_succ, checks, insert_subset_iff, F2.add_self]
  have h := CSSCode.stabilizerCount_plane checks_injective E
  simp only [ha, hb, hc] at h
  exact Nat.eq_sub_of_add_eq h

private def excess (A : Finset (Fin 6)) : ℤ :=
  let E := lost (clipped 5 2) A
  (count E : ℤ) - count Eᶜ

private def weightSum (k : ℕ) : ℤ := ∑ A : Finset (Fin 6) with A.card = k, excess A

private theorem coefficients :
    weightSum 0 = -2 ∧ weightSum 1 = -2 ∧ weightSum 2 = 5 ∧ weightSum 3 = 20 ∧
    weightSum 4 = 25 ∧ weightSum 5 = 12 ∧ weightSum 6 = 2 := by
  decide

private theorem evaluation (p : ℝ) :
    ∑ A, faultWeight (fun _ => p) A * (excess A : ℝ) =
      2 - 5 * (1 - p) ^ 2 + 5 * (1 - p) ^ 4 - 4 * (1 - p) ^ 5 := by
  have hm (A : Finset (Fin 6)) (_ : A ∈ univ) : A.card ∈ range 7 :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using A.card_le_univ))
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) hm]
  have he (k : ℕ) : ∑ A : Finset (Fin 6) with A.card = k,
      faultWeight (fun _ => p) A * (excess A : ℝ) =
        p ^ k * (1 - p) ^ (6 - k) * (weightSum k : ℝ) := by
    rw [weightSum, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [faultWeight_eq_pow, (mem_filter.mp hA).2, Fintype.card_fin]
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆⟩ := coefficients
  simp only [he, sum_range_succ, sum_range_zero, h₀, h₁, h₂, h₃, h₄, h₅, h₆]
  norm_num
  ring

/-- An exact expected gain for every probability. Starts are counted
on both sides of the section, including the two clipped windows. -/
theorem rank_gain (p : ℝ) :
    ∑ A, faultWeight (fun _ => p) A * ((code.stabilizerCount (lost (clipped 5 2) A) : ℝ) -
        code.stabilizerCount (lost (clipped 5 2) A)ᶜ) =
      2 - 5 * (1 - p) ^ 2 + 5 * (1 - p) ^ 4 - 4 * (1 - p) ^ 5 := by
  simpa only [count_eq, excess, Int.cast_sub, Int.cast_natCast] using evaluation p

end FiveSite

/-- Lower bound on the width-two stabilizer capacity from the two-check code. -/
theorem five_site_rate {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    2 * (1 - p) ^ 2 - 1 + (2 - 5 * (1 - p) ^ 2 + 5 * (1 - p) ^ 4 - 4 * (1 - p) ^ 5) / 5 ≤
      stabilizerRate 2 p := by
  have h := stationary_gain_le (by decide) (by decide : 0 < 2) hp hp' FiveSite.code
  simpa only [FiveSite.rank_gain, Nat.cast_ofNat] using h

/-- Explicit continuum lower bound at every nonnegative intensity. -/
theorem continuum_five_site {θ : ℝ} (hθ : 0 ≤ θ) :
    let q := exp (-(θ / 2))
    2 * exp (-θ) - 1 + (2 - 5 * q ^ 2 + 5 * q ^ 4 - 4 * q ^ 5) / 5 ≤ continuumRate θ := by
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ 2
  have h := (five_site_rate hp hp').trans (poisson_le_continuum hθ (by decide))
  nth_rw 1 [poisson_survival (by decide : 0 < 2)] at h
  simpa only [poisson, Nat.cast_ofNat, sub_sub_cancel] using h

end HazardLoss.Line
