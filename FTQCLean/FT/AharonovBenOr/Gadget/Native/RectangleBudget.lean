/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.OccurrenceBound

/-!
# A native leading-correction SUM rectangle on an arbitrary global clock

A single marked occurrence in either addressed syndrome acquisition, its
private conditional tail (including the listed waits), or a transversal SUM
has at most one terminal column. This proof counts only the restriction
of the draw to the current rectangle. Consequently a long sequence can
pay for the incoming and fresh faults separately at *every* boundary.
-/

open Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RecoveryFaultSets

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

def columnFoot (clock : PairedClock s order ↪ A) : PairedClock s order → Finset I
  | .inl u => ((pairedIncoming clock).footprint u.1 u.2).terminal
  | .inr u => (addressedSUM (p := p) order)[u].ports.image Prod.snd

theorem columnFoot_card (clock : PairedClock s order ↪ A) (u : PairedClock s order) :
    (columnFoot clock u).card ≤ 1 := by
  rcases u with ⟨j, l⟩ | l
  · exact nativeSchedule_terminal_card_le_one (s j) l
  · obtain ⟨h, he⟩ := addressedSUM_portColumn (p := p) order l.val l.isLt
    change ((addressedSUM (p := p) order)[l.val].ports.image Prod.snd).card ≤ 1
    rw [he, card_singleton]

variable [DecidableEq A]

def localDraw (clock : PairedClock s order ↪ A) (F : Finset A) : Finset (PairedClock s order) :=
  univ.filter fun u => clock u ∈ F

theorem pairedResidual_eq_columns (clock : PairedClock s order ↪ A) (F : Finset A) :
    pairedResidual clock F = (localDraw clock F).biUnion (columnFoot clock) := by
  simp only [pairedResidual, incomingMasks, RecoveryMasks.terminal_ofOccurrences]
  ext i
  simp only [sumDrawColumns, mem_union, mem_biUnion, OwnedRecovery.mem_draw, mem_sumDraw,
    localDraw, mem_filter, mem_univ, true_and]
  constructor
  · rintro ((⟨u, hu, hi⟩ | ⟨u, hu, hi⟩) | ⟨u, hu, hi⟩)
    · exact ⟨.inl ⟨false, u⟩, hu, hi⟩
    · exact ⟨.inl ⟨true, u⟩, hu, hi⟩
    · exact ⟨.inr u, hu, hi⟩
  · rintro ⟨⟨j, u⟩ | u, hu, hi⟩
    · cases j
      · exact Or.inl (Or.inl ⟨u, hu, hi⟩)
      · exact Or.inl (Or.inr ⟨u, hu, hi⟩)
    · exact Or.inr ⟨u, hu, hi⟩

/-- Outgoing spread from actual marked occurrences. Incoming errors
are deliberately absent on the right. -/
theorem pairedResidual_le_draw (clock : PairedClock s order ↪ A) (F : Finset A) :
    (pairedResidual clock F).card ≤ (localDraw clock F).card := by
  rw [pairedResidual_eq_columns]
  exact card_biUnion_le.trans ((sum_le_sum (fun l _ => columnFoot_card clock l)).trans
    (by simp))

theorem terminal_subset_residual (clock : PairedClock s order ↪ A) (F : Finset A) (j : Bool) :
    (incomingMasks clock j F).terminal ⊆ pairedResidual clock F := by
  cases j
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left

/-- Sufficient code headroom for a rectangle with arbitrary incoming
support and its own restricted fresh marks. The two sets may overlap. -/
theorem inputFits_of_draw (clock : PairedClock s order ↪ A) (F : Finset A)
    {D : Finset I} {k : ℕ} (hd : D.card ≤ k) (hf : (localDraw clock F).card ≤ k)
    (hx : ∀ j, 2 * k ≤ (s j).ditRadius) (hz : ∀ j, 2 * k ≤ (s j).phaseRadius)
    (j : Bool) :
    (incomingMasks clock j F).InputFits D (s j).ditRadius (s j).phaseRadius := by
  let v := incomingMasks clock j F
  have hc : v.terminal.card ≤ k := (card_le_card (terminal_subset_residual clock F j)).trans
    ((pairedResidual_le_draw clock F).trans hf)
  have hc' (E : Finset I) (he : E ⊆ v.terminal) : (D ∪ E).card ≤ 2 * k :=
    (card_union_le _ _).trans ((Nat.add_le_add hd ((card_le_card he).trans hc)).trans
      (by omega))
  exact ⟨(hc' _ v.ditExtract_subset_terminal).trans (hx j),
    (hc' _ v.beforePhaseTail_subset_terminal).trans (hz j)⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
