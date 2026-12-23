/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Slots
import FTQCLean.FT.AharonovBenOr.Network.Induction.Script
import FTQCLean.FT.AharonovBenOr.Foundation.AlphabetMajority

/-!
# Strict majority of the physical symbols

The tie rule and enumeration are explicit. A strictly correct
majority is independent of the remaining symbols.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
namespace Reader

def voteRow (S : Ports) (q : Q) (x : Wire S Q) : Q :=
  Word.majorityRow univ.toList q (x ∘ (Fintype.equivFin S).symm)

theorem voted_row (q a : Q) (x : Wire S Q) (s : Finset S)
    (hs : 2 * s.card < Fintype.card S) (hx : ∀ i ∉ s, x i = a) : voteRow S q x = a := by
  let e := Fintype.equivFin S
  let y := x ∘ e.symm
  let t := (univ : Finset S) \ s
  have he : t.map e.toEmbedding ⊆ univ.filter (fun j => decide (y j = a) = true) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    have ha := hx i (mem_sdiff.mp hi).2
    simp only [mem_filter, mem_univ, y, Function.comp_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply, ha, decide_true, and_self]
  apply Word.majorityRow_eq (by simp)
  change Fintype.card S < 2 * Word.score y a
  have hh := card_le_card he
  rw [card_map, show t = univ \ s from rfl, card_sdiff_of_subset (subset_univ s), card_univ] at hh
  rw [Word.score, tally_eq_filter_card]
  omega

variable (R : Reader G S m)

def damaged (h : Fin m → Bool) := univ.filter fun i => h (R.last i)

theorem shared (h : Fin m → Bool) :
    R.body.fired h + (R.damaged h).card ≤ tally h := by
  let t := (R.body.events.filter h).toFinset
  let s := (R.damaged h).map R.last
  have hd : Disjoint t s := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    obtain ⟨i, _, rfl⟩ := mem_map.mp hxs
    exact R.fresh i (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  have he : t ∪ s ⊆ univ.filter (fun i => h i = true) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hx with hx | hx
    · exact (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp hi).2
  have hh := card_le_card he
  rw [card_union_of_disjoint hd, show s = (R.damaged h).map R.last from rfl, card_map,
    show t = (R.body.events.filter h).toFinset from rfl,
    List.toFinset_card_of_nodup (R.once.filter h)] at hh
  rw [tally_eq_filter_card]
  exact hh

end Reader

end

end FTQCLean.AharonovBenOr.LevelReduction
