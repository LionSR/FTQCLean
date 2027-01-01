/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.StepLower

/-!
# What is paid on sites outside a free register?

A site touched at most once supplies an independent single-site
stabilizer. Upon restriction to the free sites it disappears.
Counting the kernel of the restriction therefore charges each
unit of remaining rank at least one extra incidence, above one
interaction per discarded site. This distinguishes fixed ancillas
from sites useful for reducing the check density.
-/

open Finset Module Symp Symp.Checks

namespace StabCode

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  {S : StabCode ι} {M : κ → Pauli ι}

section Local

variable [DecidableEq ι]

omit [Fintype κ] in
private theorem IsGeneratedBy.zero_letter (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {p : ι × Fin 3} (hp : columns (fun j => (M j).toSymp) p = 0) :
    letter p ∈ S.hat := by
  refine distGE_iff_symp.mp hd _ ?_ (by rw [weight_letter]; decide)
  rw [hM.hat_eq, mem_dual_iff, readout_letter, hp]

/-- Even a fixed ancilla needs to be touched once. -/
theorem IsGeneratedBy.touched (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) (i : ι) :
    1 ≤ siteLoad (fun j => (M j).toSymp) i := by
  let g := fun j => (M j).toSymp
  have hh := local_weight g i
  rw [Fin.sum_univ_three] at hh
  change 1 ≤ siteLoad g i
  by_contra! hl
  have h₁ := hM.zero_letter hd (p := (i, 0))
    (hammingNorm_eq_zero.mp (show hammingNorm (columns g (i, 0)) = 0 by omega))
  have h₂ := hM.zero_letter hd (p := (i, 1))
    (hammingNorm_eq_zero.mp (show hammingNorm (columns g (i, 1)) = 0 by omega))
  have he := isIsotropic_iff.mp S.isIsotropic_hat _ h₁ _ h₂
  simp [form_eq_add, letter, dotProduct_single] at he

/-- A single row cannot test all Pauli directions on a site.
The unchecked direction belongs to the stabilizer. -/
theorem IsGeneratedBy.fixed_of_once (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {i : ι} (hi : siteLoad (fun j => (M j).toSymp) i ≤ 1) :
    ∃ t, letter (i, t) ∈ S.hat := by
  by_contra! hh
  let g := fun j => (M j).toSymp
  have ht (t : Fin 3) : 0 < hammingNorm (columns g (i, t)) :=
    Nat.pos_of_ne_zero fun h => hh t (hM.zero_letter hd (hammingNorm_eq_zero.mp h))
  have hl := local_weight g i
  rw [Fin.sum_univ_three] at hl
  change siteLoad g i ≤ 1 at hi
  have := ht 0
  have := ht 1
  have := ht 2
  omega

omit [Fintype ι] in
private theorem distinct_sites {U : Finset ι} (t : ↥U → Fin 3) :
    LinearIndependent F2 (fun i : ↥U => letter (i.val, t i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hx := congrFun hc (.inl i.val)
  have hz := congrFun hc (.inr i.val)
  have hi (j : ↥U) (hj : j ≠ i) : i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
  simp only [Finset.sum_apply] at hx hz
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    simp [letter, hi j hj])] at hx hz
  generalize ht : t i = u at hx hz
  fin_cases u <;> simp [letter] at hx hz <;> assumption

omit [Fintype α] in
/-- Lower bound on the lost rank under restriction. -/
theorem fixed_kernel (f : α ↪ ι) {U : Finset ι} (hu : ∀ i ∈ U, ∀ j, f j ≠ i)
    (ht : ∀ i ∈ U, ∃ t, letter (i, t) ∈ S.hat) :
    #U ≤ finrank F2 (LinearMap.ker ((comap f).domRestrict S.hat)) := by
  choose t ht' using fun i : ↥U => ht i.val i.property
  let F := (comap f).domRestrict S.hat
  have he (i : ↥U) : (⟨letter (i.val, t i), ht' i⟩ : S.hat) ∈ LinearMap.ker F := by
    rw [LinearMap.mem_ker]
    change comap f (letter (i.val, t i)) = 0
    ext (j | j) <;> simp [letter, hu _ i.property j]
  let v : ↥U → LinearMap.ker F := fun i => ⟨⟨_, ht' i⟩, he i⟩
  have hl : LinearIndependent F2 v := by
    apply LinearIndependent.of_comp (S.hat.subtype.comp (LinearMap.ker F).subtype)
    exact distinct_sites t
  simpa only [Fintype.card_coe] using hl.fintype_card_le_finrank

end Local

/-- Number of independent checks still seen on the free sites. -/
noncomputable def visibleRank (S : StabCode ι) (f : α ↪ ι) :=
  finrank F2 (LinearMap.range ((comap f).domRestrict S.hat))

/-- Data sites touched at most once. At distance three all of them
are touched exactly once and are fixed by single-site stabilizers. -/
def singles [DecidableEq ι] (M : κ → Pauli ι) :=
  univ.filter fun i => siteLoad (fun j => (M j).toSymp) i ≤ 1

/-- The charge includes all rows outside the chosen register,
even if they are unused in its restriction. -/
theorem IsGeneratedBy.visible_work [DecidableEq ι] (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (f : α ↪ ι) (hf : Fintype.card α = S.numLogical) :
    (∑ j, weight (comap f (M j).toSymp)) + S.rank + S.visibleRank f ≤
      ∑ j, (M j).weight ∧
    (∑ j, weight (comap f (M j).toSymp)) + 2 * S.rank ≤
      ∑ j, (M j).weight + #(singles M) := by
  classical
  let g := fun j => (M j).toSymp
  let P := univ.map f
  let L := (Pᶜ).filter fun i => siteLoad g i ≤ 1
  have hfix : ∀ i ∈ L, ∃ t, letter (i, t) ∈ S.hat :=
    fun _ hi => hM.fixed_of_once hd (mem_filter.mp hi).2
  have hr : S.visibleRank f + #L ≤ S.rank := by
    have hu (i : ι) (hi : i ∈ L) (j : α) : f j ≠ i :=
      fun he => mem_compl.mp (mem_filter.mp hi).1 (Finset.mem_map.mpr ⟨_, mem_univ j, he⟩)
    exact (Nat.add_le_add_left (fixed_kernel f hu hfix) _).trans_eq
      (LinearMap.finrank_range_add_finrank_ker _)
  have hp : #Pᶜ = S.rank := by
    rw [card_compl, show #P = Fintype.card α by simp [P], hf, ← S.rank_add_numLogical]
    omega
  have hl : 2 * S.rank ≤ (∑ i ∈ Pᶜ, siteLoad g i) + #L := by
    have ha (i : ι) (_hi : i ∈ Pᶜ) :
        2 ≤ siteLoad g i + (if siteLoad g i ≤ 1 then 1 else 0 : ℕ) := by
      have hh : 1 ≤ siteLoad g i := hM.touched hd i
      split <;> omega
    have hh := sum_le_sum ha
    rw [sum_const, hp, smul_eq_mul, mul_comm _ 2, sum_add_distrib, ← card_filter] at hh
    exact hh
  have hj : (∑ j, weight (comap f (M j).toSymp)) = ∑ i ∈ P, siteLoad g i := by
    rw [← sum_siteLoad (fun j => comap f (M j).toSymp), sum_map]
    refine sum_congr rfl fun i _ => ?_
    simp only [siteLoad, mem_support, comap_apply_inl, comap_apply_inr, g]
  have hu : #L ≤ #(singles M) := card_le_card (fun _ hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
  have hw : (∑ j, (M j).weight) = (∑ i ∈ P, siteLoad g i) + ∑ i ∈ Pᶜ, siteLoad g i :=
    (sum_siteLoad g).symm.trans (sum_add_sum_compl P _).symm
  rw [hj, hw]
  omega

end StabCode
