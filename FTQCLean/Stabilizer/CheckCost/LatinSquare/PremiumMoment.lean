/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CappedSquares
import FTQCLean.Stabilizer.CheckCost.Corners.VisibleCorners
import FTQCLean.Stabilizer.CheckCost.LatinSquare.PayloadPremium

/-!
# The cost of a concentrated correction

Let `q` count the checks independent away from the low-degree
sites. In that sublist write `f i` for the excess over three
incidences at site `i`. Then the premium must pay for `3q/2`
as well as the whole sum of `f`. At the same time both the
pair capacity and the sum of squares of `f` have to cover the
payload, up to explicit terms linear in the premium.
-/

open Finset Symp Symp.Checks Symp.Checks.Corners

namespace StabCode.Work

variable {n k : ℕ}

/-- **Moment profile of the optimum.** This is valid even at
small lengths and in the presence of weight-two stabilizers. -/
theorem moments (k : ℕ) :
    ∃ (q : ℕ) (f : Fin (k + 2 * premium k) → ℕ),
      (∀ i, f i ≤ q) ∧
      3 * q + 2 * (∑ i, f i) ≤ 2 * premium k ∧
      6 * k ≤ q ^ 2 + 6 * premium k ∧
      9 * k ≤ (∑ i, f i ^ 2) + 24 * premium k := by
  classical
  let n := k + 2 * premium k
  obtain ⟨S, M, hb, hd, hk, hg⟩ := optimum k
  have hm := hb.isGeneratedBy
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  let g := fun j => (M j).toSymp
  let D := light g 2
  have hs : singles M ⊆ D := fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by decide : 1 ≤ 2)⟩
  have hf := (stability hm hd hk hg).2
  obtain ⟨q, e, U, hq, hdq, hu, hk'⟩ := hm.visible_corners hd D hs
    (fun _ hi => (mem_filter.mp hi).2) (fun i _ t ht => (hf i).mp ⟨t, ht⟩)
  rw [Fintype.card_fin] at hdq
  let a := g ∘ e
  change Clean a U at hu
  have ho (i j : Fin q) : form (a i) (a j) = 0 :=
    isIsotropic_iff.mp S.isIsotropic_hat _ (toSymp_mem_hat (hm.mem (e i))) _
      (toSymp_mem_hat (hm.mem (e j)))
  have hlow (d : ℕ) : #(light g d) ≤ #(light a d) :=
    card_le_card (fun i hi =>
      mem_filter.mpr ⟨mem_univ _, (siteLoad_rows g e i).trans (mem_filter.mp hi).2⟩)
  have he : ∑ i, excess a i ≤ ∑ i, excess g i :=
    sum_le_sum fun i _ => Nat.sub_le_sub_right (siteLoad_rows g e i) 3
  have hw := incidence_identity g (hm.touched hd)
  rw [Fintype.card_fin] at hw
  change 3 * n + ∑ i, excess g i =
    (∑ j, (M j).weight) + #(singles M) + #D at hw
  have h₁ : #(singles M) ≤ #(light a 1) := hlow 1
  have h₂ : #D ≤ #(light a 2) := hlow 2
  have hu' := triangles_many hu
  have ht := triangles_capacity hu
  rw [Fintype.card_fin] at ht
  have hx := moment hu ho
  rw [Fintype.card_fin] at hx
  refine ⟨q, excess a, fun i => ?_, ?_, ?_, ?_⟩
  · exact (Nat.sub_le _ _).trans ((card_le_univ _).trans_eq (Fintype.card_fin q))
  · unfold n at hw
    omega
  · unfold n at hw
    omega
  unfold n at hw
  omega

private theorem capped {ι : Type*} [Fintype ι] {q : ℕ} (f : ι → ℕ) (hf : ∀ i, f i ≤ q)
    (hh : 3 * (∑ i, f i) ≤ 5 * q) :
    25 * (∑ i, f i ^ 2) ≤ (3 * q + 2 * ∑ i, f i) ^ 2 := by
  let H := ∑ i, f i
  by_cases hl : H ≤ q
  · have hl' : 5 * (∑ i, f i) ≤ 3 * q + 2 * ∑ i, f i := by unfold H at hl; omega
    have he := Nat.pow_le_pow_left hl' 2
    rw [mul_pow] at he
    exact (Nat.mul_le_mul_left 25
      (sum_sq_le_sq_sum_of_nonneg fun i _ => Nat.zero_le (f i))).trans he
  have hc := sum_sq_add_le_of_cap (s := univ) (fun i _ => hf i)
  have hx : (q : ℤ) ≤ H := by omega
  have hy : (21 : ℤ) * H ≤ 41 * q := by unfold H; omega
  have hz := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  unfold H at hz
  simp only [Nat.cast_sum] at hz
  zify at hc ⊢
  linarith

/-- **Premium lower bound within a factor 6/5 of the two-square
construction at leading order.** In particular
`premium k ≥ (15/2) √k - 75`. No purity or locality hypothesis. -/
theorem premium_moment_lower (k : ℕ) :
    225 * k ≤ 4 * premium k ^ 2 + 600 * premium k := by
  obtain ⟨q, f, hf, he, hc, hm⟩ := moments k
  by_cases hh : 3 * (∑ i, f i) ≤ 5 * q
  · have ht := (capped f hf hh).trans (Nat.pow_le_pow_left he 2)
    linarith
  have ht := Nat.pow_le_pow_left (show 19 * q ≤ 6 * premium k by omega) 2
  linarith

end StabCode.Work
