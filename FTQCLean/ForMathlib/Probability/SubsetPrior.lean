/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Averaging over subsets when a test reads only some coordinates

Independently include every coordinate with odds `1/z`. A nonnegative
test that reads only the coordinates in `S` can be compared to its
average using a price depending on `S` and the number of positive
answers there. The ambient size disappears completely. Both the
coordinate set and the test may be chosen after fixing this law.
-/

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single probability law dominates every test constant on the
fiber specified by the restriction of `V` to `S`. -/
theorem exists_subset_prior {z : ℝ} (hz : 0 < z) :
    ∃ p : Finset ι → ℝ, (∀ W, 0 ≤ p W) ∧ (∑ W, p W = 1) ∧
      ∀ (S V : Finset ι) (F : Finset ι → ℝ), (∀ W, 0 ≤ F W) →
        (∀ W, W ∩ S = V ∩ S → F W = F V) →
        F V ≤ ((1 + z⁻¹) ^ S.card * z ^ (V ∩ S).card) * ∑ W, p W * F W := by
  have he (T : Finset ι) : ∑ U ∈ T.powerset, (z⁻¹) ^ U.card = (1 + z⁻¹) ^ T.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => z⁻¹) T).symm
  let p := fun W : Finset ι => (z⁻¹) ^ W.card / (1 + z⁻¹) ^ Fintype.card ι
  have hn (W : Finset ι) : 0 ≤ p W := by unfold p; positivity
  refine ⟨p, hn, ?_, ?_⟩
  · unfold p
    rw [← sum_div, ← powerset_univ, he, card_univ, div_self (by positivity)]
  intro S V F hF hc
  let extend (U : Finset ι) := U ∪ (V ∩ S)
  have hd {U : Finset ι} (hu : U ∈ Sᶜ.powerset) : Disjoint U S :=
    disjoint_left.mpr fun _ h h' => (mem_compl.mp (mem_powerset.mp hu h)) h'
  have hi : Set.InjOn extend (↑Sᶜ.powerset : Set (Finset ι)) := by
    intro U hu W hw h
    ext i
    by_cases hs : i ∈ S
    · have hnu : i ∉ U := fun h => disjoint_left.mp (hd hu) h hs
      have hnw : i ∉ W := fun h => disjoint_left.mp (hd hw) h hs
      simp [hnu, hnw]
    simpa [extend, hs] using congrArg (i ∈ ·) h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (sum_le_univ_sum_of_nonneg (s := Sᶜ.powerset.image extend)
      (fun W => mul_nonneg (hn W) (hF W))) (by positivity))
  rw [sum_image hi]
  have hf (U : Finset ι) (hu : U ∈ Sᶜ.powerset) :
      p (extend U) * F (extend U) =
        (z⁻¹) ^ U.card * ((z⁻¹) ^ (V ∩ S).card / (1 + z⁻¹) ^ Fintype.card ι * F V) := by
    have hh : extend U ∩ S = V ∩ S := by
      rw [show extend U = U ∪ (V ∩ S) by rfl, union_inter_distrib_right,
        disjoint_iff_inter_eq_empty.mp (hd hu), empty_union, inter_assoc, inter_self]
    rw [hc _ hh]
    unfold p extend
    rw [card_union_of_disjoint ((hd hu).mono_right inter_subset_right), pow_add,
      mul_div_assoc, mul_assoc]
  rw [sum_congr rfl hf, ← sum_mul, he, ← card_compl_add_card S,
    pow_add, inv_pow]
  field_simp

end Finset
