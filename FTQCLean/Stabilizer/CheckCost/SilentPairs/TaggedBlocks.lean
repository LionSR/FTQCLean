/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.DiagonalTriples
import FTQCLean.Stabilizer.CheckCost.DistanceFour.TaggedTriples
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairTrade
import FTQCLean.Stabilizer.CheckCost.SilentPairs

/-!
# Keeping forced silent errors inside specified groups

Two tag bits suffice to distinguish the three Pauli labels.
If every mixed additive relation stays inside one group of
sites, no silent double spans two groups. A local address
of size `M` then gives the bound `n (M - 1) / 2` on vulnerable
pairs, including partially filled groups.
-/

open Symp Symp.Checks Finset Function

namespace StabCode

variable {ι κ ρ A B : Type*} [Fintype ι] {S : StabCode ι} {g : κ → Symp ι F2}
  {x y z : ι → ρ → F2}

/-- A collision for every choice of ordering on a vulnerable pair. -/
theorem silentPairs_columns (hd : S.DistGE 3)
    (hg : S.hat = Submodule.span F2 (Set.range g))
    {U : Finset ι} (hu : U ∈ S.silentPairs) {i j : ι} (he : (i, j) ∈ U.offDiag) :
    ∃ a b r, columns g (i, a) + columns g (j, b) = columns g r := by
  classical
  obtain ⟨hc, u, v, rfl, hv, ht⟩ := mem_silentPairs.mp hu
  obtain ⟨⟨k, a⟩, ⟨l, b⟩, hkl, h⟩ := two_letters (v := u) hc
  have hp : u.support ⊆ {k, l} := by
    rw [h]
    exact (support_add_subset _ _).trans (by simp)
  obtain ⟨hi, hj, hn⟩ := mem_offDiag.mp he
  have hi' : i = k ∨ i = l := by simpa using hp hi
  have hj' : j = k ∨ j = l := by simpa using hp hj
  change i ≠ j at hn
  have hw := ht.cost hd
  change weight u = 2 at hc
  obtain ⟨r, hr⟩ := (eq_zero_or_letter hv).resolve_left fun h' => by
    rw [h', weight_zero] at hw
    omega
  have hh := ht.1
  rw [hg, mem_dual_iff, map_sub, sub_eq_zero, h, hr, map_add,
    readout_letter, readout_letter, readout_letter] at hh
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · contradiction
  · exact ⟨a, b, r, hh⟩
  · exact ⟨b, a, r, (add_comm _ _).trans hh⟩
  contradiction

/-- Counting the diagonal as well as both orientations saves one
candidate per site in the resulting pair budget. -/
theorem silentPairs_grouped [Fintype B] (label : ι → A) (addr : ι → B)
    (hi : Injective fun i => (label i, addr i))
    (hg : ∀ U ∈ S.silentPairs, ∀ i ∈ U, ∀ j ∈ U, label i = label j) :
    2 * #S.silentPairs + Fintype.card ι ≤ Fintype.card ι * Fintype.card B := by
  classical
  let E := S.silentPairs.biUnion offDiag
  let D := (univ : Finset ι).diag
  have hd : Disjoint E D := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨_, _, he⟩ := mem_biUnion.mp hp
    exact (mem_offDiag.mp he).2.2 (mem_diag.mp hq).2
  have he (p : ι × ι) (hp : p ∈ E ∪ D) : label p.1 = label p.2 := by
    rcases mem_union.mp hp with ha | ha
    · obtain ⟨U, hu, hh⟩ := mem_biUnion.mp ha
      exact hg U hu _ (mem_offDiag.mp hh).1 _ (mem_offDiag.mp hh).2.1
    exact congrArg label (mem_diag.mp ha).2
  have hc : #(E ∪ D) ≤ #(univ : Finset (ι × B)) := by
    apply card_le_card_of_injOn (fun p => (p.1, addr p.2)) (fun _ _ => mem_univ _)
    intro p hp q hq h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (hi (Prod.ext ((he _ hp).symm.trans
      ((congrArg label h₁).trans (he _ hq))) h₂))
  rw [card_union_of_disjoint hd, show #E = #S.silentPairs * 2 from
    oriented_card silentPairs_card, show #D = Fintype.card ι by simp [D],
    card_univ, Fintype.card_prod, mul_comm #S.silentPairs 2] at hc
  exact hc

/-- **Two-level tagged code.** An additive list with all collisions
confined to individual groups yields a stabilizer with the same
localization of vulnerable double-error supports. -/
theorem tagged_groups [Fintype ρ] [Fintype B] (h : F2.Triangles x y z)
    (label : ι → A) (addr : ι → B) (hi : Injective fun i => (label i, addr i))
    (hl : ∀ i j k, x i + y j = z k → label i = label j ∧ label i = label k)
    (ho : ∀ j k, form (tagged x y j) (tagged x y k) = 0) :
    ∃ S : StabCode ι, S.rank ≤ Fintype.card ρ + 2 ∧ S.DistGE 3 ∧
      2 * #S.silentPairs + Fintype.card ι ≤ Fintype.card ι * Fintype.card B := by
  classical
  obtain ⟨S, M, hm, he⟩ := exists_generated ho
  have hs := Tagged.separate h.add h.left h.right h.output
  have hh := hm.hat_eq
  simp_rw [he] at hh
  have hd : S.DistGE 3 := by
    rw [distGE_iff_symp, hh]
    intro u hu hw
    rw [separate_iff.mp hs u hu hw]
    exact zero_mem _
  refine ⟨S, hm.rank_le_card.trans_eq (by simp [add_comm]), hd,
    silentPairs_grouped label addr hi ?_⟩
  intro U hu i hi' j hj
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨a, b, ⟨k, c⟩, hc⟩ := silentPairs_columns hd hh hu
    (show (i, j) ∈ U.offDiag from mem_offDiag.mpr ⟨hi', hj, hij⟩)
  rcases Tagged.collision h.add hc with hf | hf | hf | hf | hf | hf
  · exact (hl _ _ _ hf).1
  · exact (hl _ _ _ hf).1.symm
  · exact (hl _ _ _ hf).2
  · exact (hl _ _ _ hf).2.symm
  · exact (hl _ _ _ hf).1.symm.trans (hl _ _ _ hf).2
  exact (hl _ _ _ hf).2.symm.trans (hl _ _ _ hf).1

end StabCode
