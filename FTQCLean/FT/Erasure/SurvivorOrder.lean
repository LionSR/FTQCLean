/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErasureOverlap

/-!
# Stability of the common-survivor converse

Given two stochastically ordered erasure laws, a bound on common
survivors transfers in both directions. Increasing losses preserves
the bound. Decreasing losses costs at most twice the difference of
the expected erasure counts. We work directly in the dual, so neither
coupling has to be constructed.
-/

open Finset

namespace PatternLoss.CommonBound

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype Ξ]
    {X : Ω → Finset ι} {Y : Ξ → Finset ι} {u : Ω → ℝ} {v : Ξ → ℝ} {b : ℝ}

private theorem covered (E F A B : Finset ι) :
    (#(A ∪ B)ᶜ : ℝ) ≤ #(E ∪ F)ᶜ + (#(E \ A) : ℝ) + #(F \ B) := by
  have h : (A ∪ B)ᶜ ⊆ (E ∪ F)ᶜ ∪ (E \ A) ∪ (F \ B) := by
    intro i hi
    simp only [mem_compl, mem_union, mem_sdiff] at hi ⊢
    tauto
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Every dual test admits a larger dual test with a one-sided
Lipschitz bound. The envelope is the maximum of f(A) − 2L|E ∖ A|. -/
private theorem envelope {L : ℝ} (hL : 0 ≤ L) {f : Finset ι → ℝ}
    (hf : ∀ E F, f E + f F ≤ 2 * #(E ∪ F)ᶜ * L) :
    ∃ g : Finset ι → ℝ, (∀ E, f E ≤ g E) ∧ Antitone g ∧
      Monotone (fun E => g E + 2 * E.card * L) ∧
      ∀ E F, g E + g F ≤ 2 * #(E ∪ F)ᶜ * L := by
  let a (E A : Finset ι) := f A - 2 * #(E \ A) * L
  choose G _ hG using fun E => exists_max_image univ (a E) univ_nonempty
  refine ⟨fun E => a E (G E), ?_, ?_, ?_, ?_⟩
  · intro E
    simpa [a] using hG E E (mem_univ _)
  · intro E F h
    refine le_trans ?_ (hG E (G F) (mem_univ _))
    have hd : (#(E \ G F) : ℝ) ≤ #(F \ G F) := by
      exact_mod_cast card_le_card (sdiff_subset_sdiff h Subset.rfl)
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hd hL]
  · intro E F h
    refine le_trans ?_ (add_le_add_left (hG F (G E) (mem_univ _)) _)
    have hd : (E.card : ℝ) + #(F \ G E) ≤ F.card + (#(E \ G E) : ℝ) := by
      have := card_le_card (inter_subset_inter h (Subset.rfl : G E ⊆ G E))
      have := card_sdiff_add_card_inter E (G E)
      have := card_sdiff_add_card_inter F (G E)
      exact_mod_cast (show E.card + #(F \ G E) ≤ F.card + #(E \ G E) by omega)
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hd hL]
  · intro E F
    unfold a
    linarith only [hf (G E) (G F), mul_le_mul_of_nonneg_right (covered E F (G E) (G F)) hL]

variable (horder : ∀ f : Finset ι → ℝ, Monotone f →
  ∑ a, u a * f (X a) ≤ ∑ c, v c * f (Y c))

include horder

theorem of_lower (hv : ∀ c, 0 ≤ v c) (h : CommonBound X u b) :
    CommonBound Y v b := by
  intro f L hL hf
  obtain ⟨g, hg, ha, _, hg'⟩ := envelope hL hf
  have ho := horder (fun E => -g E) (fun _ _ h => neg_le_neg (ha h))
  simp only [mul_neg, sum_neg_distrib, neg_le_neg_iff] at ho
  exact (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg _) (hv a)).trans
    (ho.trans (h g L hL hg'))

/-- Reduce the amount of loss, paying once for each copy. -/
theorem of_upper (hu : ∀ a, 0 ≤ u a) (h : CommonBound Y v b) :
    CommonBound X u (b + 2 * ((∑ c, v c * (Y c).card) - ∑ a, u a * (X a).card)) := by
  intro f L hL hf
  obtain ⟨g, hg, _, hm, hg'⟩ := envelope hL hf
  have ho := horder _ hm
  have hc (x y : ℝ) : x * (2 * y * L) = 2 * (x * y) * L := by ring
  simp only [mul_add, sum_add_distrib, hc, ← sum_mul, ← mul_sum] at ho
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hg _) (hu a)).trans ?_
  linarith only [ho, h g L hL hg']

end PatternLoss.CommonBound
