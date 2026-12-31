/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.LetterCount
import Mathlib.Data.Fintype.EquivFin

/-!
# One multiplier for every comparison in a finite table calculation

A report on a nonzero syndrome is an injective function of its multiplier.
Additional dependence on that multiplier may pass through a short vector
of symbols. No linearity assumption on this second part is needed.
We give both the count of bad multipliers and the sharp criterion when
the maps describing these extra symbols may be arbitrary.
-/

open Finset

namespace Reliability.CommonMultiplier

noncomputable section

variable {K X Y : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype Y]

/-- A comparison can conceal the syndrome by a dependence on the
multiplier through a single element of the auxiliary alphabet. -/
def bad (s : K) (f : K → Y) (g : Y → K) : Finset K :=
  {w ∈ univ.erase 0 | w * s = g (f w)}

theorem bad_bound {s : K} (hs : s ≠ 0) (f : K → Y) (g : Y → K) :
    #(bad s f g) ≤ Fintype.card Y := by
  rw [← card_univ]
  refine card_le_card_of_injOn f (fun _ _ ↦ mem_univ _) ?_
  intro w hw z hz he
  apply mul_right_cancel₀ hs
  rw [(mem_filter.mp hw).2, (mem_filter.mp hz).2, he]

omit [DecidableEq K] in
/-- A single nonzero multiplier works for the entire prescribed list. -/
theorem simultaneous (t : Finset X) (s : X → K) (f : X → K → Y) (g : X → Y → K)
    (ht : t.card * Fintype.card Y < Fintype.card K - 1) :
    ∃ w : K, w ≠ 0 ∧ ∀ x ∈ t, w * s x = g x (f x w) → s x = 0 := by
  classical
  let u := t.filter (fun x ↦ s x ≠ 0)
  let a := fun x ↦ bad (s x) (f x) (g x)
  have hc : #(u.biUnion a) ≤ t.card * Fintype.card Y := by
    calc
      _ ≤ ∑ x ∈ u, #(a x) := card_biUnion_le
      _ ≤ ∑ _x ∈ u, Fintype.card Y :=
        sum_le_sum fun x hx ↦ bad_bound (mem_filter.mp hx).2 _ _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hn : ¬ univ.erase (0 : K) ⊆ u.biUnion a := by
    intro hall
    have h := (card_le_card hall).trans hc
    rw [card_erase_of_mem (mem_univ _), card_univ] at h
    exact (not_le_of_gt ht) h
  obtain ⟨w, hw, hnot⟩ := not_subset.mp hn
  refine ⟨w, (mem_erase.mp hw).1, ?_⟩
  intro x hx he
  by_contra h
  exact hnot (mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩, mem_filter.mpr ⟨hw, he⟩⟩)

/-- The criterion is sharp if the only restriction on the dependence
is the number of symbols revealed. In the converse the syndrome is one
on every comparison. The maps realizing equality need not be linear. -/
theorem criterion (K X Y : Type*) [Field K] [Fintype K]
    [Fintype X] [Fintype Y] :
    (∀ (s : X → K) (f : X → K → Y) (g : X → Y → K),
      ∃ w : K, w ≠ 0 ∧ ∀ x, w * s x = g x (f x w) → s x = 0) ↔
      Fintype.card X * Fintype.card Y < Fintype.card K - 1 := by
  classical
  refine ⟨?_, ?_⟩
  · intro h
    by_contra! hle
    let W := {w : K // w ≠ 0}
    have hc : Fintype.card W ≤ Fintype.card (X × Y) := by
      change Fintype.card {w : K // w ≠ 0} ≤ _
      rw [Fintype.card_prod, Fintype.card_subtype_compl (fun w : K ↦ w = 0)]
      simpa using hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let : Nonempty W := ⟨⟨1, one_ne_zero⟩⟩
    let d := Function.invFun e
    have hd : Function.LeftInverse d e := Function.leftInverse_invFun e.injective
    let u : K → W := fun w ↦ if h : w ≠ 0 then ⟨w, h⟩ else ⟨1, one_ne_zero⟩
    obtain ⟨w, hw, he⟩ := h (fun _ ↦ 1) (fun _ z ↦ (e (u z)).2)
      (fun x y ↦ (d (x, y)).val)
    exact one_ne_zero (he (e (u w)).1 (by
      change w * 1 = (d (e (u w))).val
      rw [hd, mul_one]
      simp [u, hw]))
  · intro h s f g
    obtain ⟨w, hw, he⟩ := simultaneous univ s f g (by rwa [card_univ])
    exact ⟨w, hw, fun x ↦ he x (mem_univ x)⟩

end

end Reliability.CommonMultiplier
