/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.ForcedFaults

/-!
# Independent triggers on disjoint blocks

A coarse trigger fires when any of its underlying triggers fires. For
disjoint blocks the coarse flags have a product law with an exact
parameter for each block. Unused positions and empty blocks are allowed.
-/

open Finset

namespace IndependentBlocks

variable {α β : Type*} [Fintype β] [DecidableEq α]

/-- Flags on blocks hit by the fine configuration A. -/
def active (B : β → Finset α) (A : Finset α) : Finset β :=
  univ.filter fun j => ¬Disjoint (B j) A

@[simp] theorem mem_active {B : β → Finset α} {A : Finset α} {j : β} :
    j ∈ active B A ↔ ∃ i ∈ B j, i ∈ A := by
  simp only [active, mem_filter, mem_univ, true_and, not_disjoint_iff]

variable [DecidableEq β]

private theorem subset_active_iff (B : β → Finset α) (A : Finset α) (S : Finset β) :
    active B A ⊆ S ↔ Disjoint (Sᶜ.biUnion B) A := by
  simp only [subset_iff, mem_active, disjoint_left, mem_biUnion, mem_compl]
  grind

variable [Fintype α]

private theorem avoid (p : α → ℝ) (S : Finset α) :
    ∑ A with Disjoint S A, faultWeight p A = ∏ i ∈ S, (1 - p i) := by
  simpa using sum_faultWeight_forced p (show Disjoint (∅ : Finset α) S by simp)

/-- Exact pushforward, proved by determining all probabilities of
the form P(active ⊆ S) and subtracting the proper subsets. -/
theorem prob_active {B : β → Finset α} (hb : Pairwise fun j k => Disjoint (B j) (B k))
    (p : α → ℝ) (S : Finset β) :
    ∑ A with active B A = S, faultWeight p A =
      faultWeight (fun j => 1 - ∏ i ∈ B j, (1 - p i)) S := by
  let q (j) := 1 - ∏ i ∈ B j, (1 - p i)
  let f (T) := ∑ A with active B A = T, faultWeight p A
  have hc (T : Finset β) : ∑ U ∈ T.powerset, f U = ∑ U ∈ T.powerset, faultWeight q U := by
    have h₁ : ∑ U ∈ T.powerset, f U = ∑ A with active B A ⊆ T, faultWeight p A := by
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun A => active B A ⊆ T)
        (t := T.powerset) (g := active B)
        (fun A hA => mem_powerset.2 (mem_filter.1 hA).2)]
      refine sum_congr rfl fun U hU => ?_
      unfold f
      rw [filter_filter]
      refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
      exact (and_iff_right_of_imp fun h => h.symm ▸ mem_powerset.1 hU).symm
    have h₂ : T.powerset = univ.filter (fun U => Disjoint Tᶜ U) := by
      ext U
      simp [disjoint_comm (a := Tᶜ), ← subset_compl_iff_disjoint_right]
    rw [h₁, h₂, avoid]
    simp_rw [subset_active_iff, avoid]
    rw [prod_biUnion (fun j _ k _ h => hb h)]
    simp [q]
  change f S = faultWeight q S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have he := hc S
    rw [← add_sum_erase _ _ (mem_powerset_self _), ← add_sum_erase _ (faultWeight q)
      (mem_powerset_self _)] at he
    apply add_right_cancel (b := ∑ T ∈ S.powerset.erase S, faultWeight q T)
    refine Eq.trans ?_ he
    congr 1
    exact sum_congr rfl fun T hT =>
      (ih T (lt_of_le_of_ne (mem_powerset.1 (mem_of_mem_erase hT)) (mem_erase.1 hT).1)).symm

theorem sum_active {B : β → Finset α} (hb : Pairwise fun j k => Disjoint (B j) (B k))
    (p : α → ℝ) (g : Finset β → ℝ) :
    ∑ A, faultWeight p A * g (active B A) =
      ∑ S, faultWeight (fun j => 1 - ∏ i ∈ B j, (1 - p i)) S * g S := by
  rw [← sum_fiberwise univ (active B)]
  refine sum_congr rfl fun S _ => ?_
  rw [← prob_active hb, sum_mul]
  exact sum_congr rfl fun A hA => by rw [(mem_filter.1 hA).2]

end IndependentBlocks
