/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Universal.Computation

/-!
# Pulling a witnessed event back through bounded fault propagation

Each effective slot has a set of candidate physical sources. The sum of their
rates is at most q^k and each source reaches at most k slots. A certificate at
effective rate q then gives a certificate at the original physical rates,
with the same weight bound. In particular the new certificate still composes
with other events on disjoint physical regions.

The covering argument follows the local-stochastic estimate in
IsLocalStochastic.sum_cover_le, but constructs physical witness families.
No distribution on runs or independence between sources is needed here.
-/

open Finset

namespace SurfaceComputation.Witnessed

variable {Loc S Ω : Type*} [DecidableEq Loc] [Fintype S]
  {path : Ω → Finset Loc} {eff : Ω → Finset S} {ρ : Loc → ℝ} {q : ℝ} {k : ℕ}

/-- To cover a set of effective slots, charge a physical source for one
slot and remove *all* slots it can reach before recursing. The two regions
are disjoint, even when one source affects several slots. -/
private theorem cover (pool : S → Finset Loc)
    (hit : ∀ ω s, s ∈ eff ω → ∃ l ∈ pool s, l ∈ path ω)
    (fan : ∀ l, #(univ.filter fun s => l ∈ pool s) ≤ k)
    (hρ : ∀ l, 0 ≤ ρ l) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (cost : ∀ s, ∑ l ∈ pool s, ρ l ≤ q ^ k) (U : Finset S) :
    Witnessed path ρ (U.biUnion pool) (fun ω => U ⊆ eff ω) (q ^ U.card) := by
  classical
  refine Finset.strongInductionOn U ?_
  intro V ih
  obtain rfl | ⟨s, hs⟩ := V.eq_empty_or_nonempty
  · simpa using (top (path := path) (ρ := ρ) ∅)
  let rest (l : Loc) := V \ (univ.filter fun t => l ∈ pool t)
  have sub (l : Loc) : rest l ⊆ V := sdiff_subset
  have recStep (l : Loc) (hl : l ∈ pool s) :
      Witnessed path ρ (V.biUnion pool) (fun ω => l ∈ path ω ∧ rest l ⊆ eff ω)
        (ρ l * q ^ (V.card - k)) := by
    have strict : rest l ⊂ V :=
      (ssubset_iff_of_subset (sub l)).mpr ⟨s, hs, by simp [rest, hl]⟩
    have disj : Disjoint {l} ((rest l).biUnion pool) := by
      rw [disjoint_singleton_left]
      intro mem
      obtain ⟨t, ht, hlt⟩ := mem_biUnion.mp mem
      exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    have one : Witnessed path ρ {l} (fun ω => l ∈ path ω) (ρ l) := by
      simpa using ofAnyFault (path := path) (ρ := ρ) {l} (E := fun ω => l ∈ path ω)
        (fun _ h => ⟨l, mem_singleton_self _, h⟩)
    have size : V.card - k ≤ (rest l).card := by
      have h := card_sdiff_add_card_inter V (univ.filter fun t => l ∈ pool t)
      have le := (card_le_card (inter_subset_right (s₁ := V))).trans (fan l)
      unfold rest
      omega
    refine (and hρ disj one (ih _ strict)).mono (union_subset ?_ ?_) (fun _ h => h)
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 size) (hρ l))
    · exact singleton_subset_iff.mpr (mem_biUnion.mpr ⟨s, hs, hl⟩)
    · exact biUnion_subset_biUnion_of_subset_left _ (sub l)
  have H := biUnion hρ (pool s) (R := fun _ => V.biUnion pool)
    (E := fun l ω => l ∈ path ω ∧ rest l ⊆ eff ω) (b := fun l => ρ l * q ^ (V.card - k))
    recStep
  refine H.mono (biUnion_subset_iff_forall_subset.mpr (fun _ _ => subset_rfl)) ?_ ?_
  · intro ω hω
    obtain ⟨l, hl, fault⟩ := hit ω s (hω hs)
    exact ⟨l, hl, fault, (sub l).trans hω⟩
  · rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (cost s) (pow_nonneg hq _)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq hq1 (by omega)

/-- Transfer an effective certificate to physical sources, keeping the
region, event and weight information needed by the composition rules. -/
theorem ofSpread (pool : S → Finset Loc)
    (hit : ∀ ω s, s ∈ eff ω → ∃ l ∈ pool s, l ∈ path ω)
    (fan : ∀ l, #(univ.filter fun s => l ∈ pool s) ≤ k)
    (hρ : ∀ l, 0 ≤ ρ l) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (cost : ∀ s, ∑ l ∈ pool s, ρ l ≤ q ^ k)
    {R : Finset S} {E : Ω → Prop} {b : ℝ}
    (h : Witnessed eff (fun _ => q) R E b) :
    Witnessed path ρ (R.biUnion pool) E b := by
  classical
  obtain ⟨F, reg, event, bound⟩ := h
  have H := biUnion hρ F (R := fun U => U.biUnion pool)
    (E := fun U ω => U ⊆ eff ω) (b := fun U => q ^ U.card)
    (fun U _ => cover pool hit fan hρ hq hq1 cost U)
  exact H.mono (biUnion_subset_iff_forall_subset.mpr fun U hU =>
    biUnion_subset_biUnion_of_subset_left pool (reg U hU)) event
      (by simpa only [BadFamily.enumerator, prod_const] using bound)

end SurfaceComputation.Witnessed
