/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.MeasuredAccuracy

/-!
# One occurrence ledger for the factories and the recovery rectangle

Every target has its own source clock. Either physical frame may have
a different number of source operations. A marked source counts against
the same budget as an extraction, private arithmetic gate, wait or SUM.
-/

open Finset

namespace FTQCLean.AharonovBenOr

noncomputable section

namespace RecoveryFaultSets.RecoveryMasks

variable {I L : Type}

/-- Count stage supports separately, even at a repeated column. -/
def charge (m : RecoveryMasks I) : ℕ :=
  m.ditExtract.card + m.ditTail.card + m.phaseExtract.card + m.phaseTail.card

variable [DecidableEq I]

theorem charge_occurrences (foot : L → RecoveryMasks I) (S : Finset L)
    (h : ∀ l, (foot l).charge ≤ 1) : (ofOccurrences foot S).charge ≤ S.card := by
  calc
    _ ≤ ∑ l ∈ S, (foot l).charge := by
      simp only [charge, ofOccurrences, sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add card_biUnion_le card_biUnion_le)
        card_biUnion_le) card_biUnion_le
    _ ≤ ∑ _ ∈ S, 1 := sum_le_sum (fun l _ => h l)
    _ = _ := by simp

theorem terminal_le_charge (m : RecoveryMasks I) : m.terminal.card ≤ m.charge := by
  unfold terminal beforePhaseTail charge
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl)) le_rfl)

end RecoveryFaultSets.RecoveryMasks

namespace TwoBlockSumBoundary

open RecoveryFaultSets

variable {I A : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

theorem one_stage (clock : PairedClock s order ↪ A) (j : Bool) (l : (s j).Clock) :
    ((pairedIncoming clock).footprint j l).charge ≤ 1 := by
  apply le_trans _ (nativeSchedule_terminal_card_le_one (s j) l)
  change (nativeRecoveryFootprint (s j).ditCode (s j).phaseCode (s j).ditRadius
    (s j).phaseRadius (s j).ditSchedule (s j).phaseSchedule (s j).ditWaits
      (s j).phaseWaits l).charge ≤ _
  rcases l with l | (l | (l | l)) <;>
    simp [RecoveryMasks.charge, RecoveryMasks.terminal, RecoveryMasks.beforePhaseTail,
      nativeRecoveryFootprint, RecoveryClock.footprint]

variable [DecidableEq A]

theorem draw_decomposition (clock : PairedClock s order ↪ A) (F : Finset A) :
    (localDraw clock F).card =
      ((pairedIncoming clock).draw false F).card + ((pairedIncoming clock).draw true F).card +
      (sumDraw clock F).card := by
  have h (b : Bool) : ((pairedIncoming clock).draw b F).card =
      ∑ u : (s b).Clock, if clock (.inl ⟨b, u⟩) ∈ F then 1 else 0 := by
    rw [OwnedRecovery.draw, card_filter]
    rfl
  rw [localDraw, card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool,
    h false, h true, sumDraw, card_filter]
  exact congrArg₂ Nat.add (Nat.add_comm _ _) rfl

theorem charge_body (clock : PairedClock s order ↪ A) (F : Finset A) :
    (incomingMasks clock false F).charge + (incomingMasks clock true F).charge +
      (sumDrawColumns clock F).card ≤ (localDraw clock F).card := by
  rw [draw_decomposition]
  refine Nat.add_le_add (Nat.add_le_add
    (RecoveryMasks.charge_occurrences _ _ (one_stage clock false))
    (RecoveryMasks.charge_occurrences _ _ (one_stage clock true))) ?_
  exact card_biUnion_le.trans ((sum_le_sum
    (fun l _ => columnFoot_card clock (.inr l))).trans (by simp))

namespace PolynomialFrame

/-- Order of the indices is block, frame, copy, then source occurrence.
The right summand has all the existing non-source operations. -/
abbrev SuppliedClock (f : PolynomialFrame I p) (w : Waits I p) (G : Bool → Type) :=
  (Bool × (Σ b, I × G b)) ⊕ f.Clock w

variable {f : PolynomialFrame I p} {w : Waits I p} {G : Bool → Type}
  (clock : f.SuppliedClock w G ↪ A)

def bodyPart : f.Clock w ↪ A := ⟨fun u => clock (.inr u),
  fun _ _ h => Sum.inr.inj (clock.injective h)⟩

def sourcePart (j b : Bool) (i : I) : G b ↪ A :=
  ⟨fun u => clock (.inl (j, ⟨b, i, u⟩)), by
    intro x y he
    have h := congrArg Prod.snd (Sum.inl.inj (clock.injective he))
    have h' : (i, x) = (i, y) := sigma_mk_injective (β := fun b : Bool => I × G b) h
    exact congrArg Prod.snd h'⟩

variable [∀ b, Fintype (G b)] (F : Finset A)

def copies (j b : Bool) : Finset I :=
  univ.filter fun i => 0 < (hits (sourcePart clock j b i) F).card

def spent (j b : Bool) : ℕ := ∑ i, (hits (sourcePart clock j b i) F).card

theorem copies_le (j b : Bool) : (copies clock F j b).card ≤ spent clock F j b := by
  rw [copies, card_filter]
  exact sum_le_sum fun _ _ => by split <;> omega

theorem single_source_le (j b : Bool) (i : I) :
    (hits (sourcePart clock j b i) F).card ≤ spent clock F j b :=
  single_le_sum (f := fun i => (hits (sourcePart clock j b i) F).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Partition the actual draw, with no bound on its multiplicity
outside this rectangle. -/
theorem supplied_decomposition :
    (hits clock F).card = spent clock F false false + spent clock F false true +
      (spent clock F true false + spent clock F true true) +
      (localDraw (bodyPart clock) F).card := by
  have h (j b : Bool) : spent clock F j b =
      ∑ i : I, ∑ u : G b, if clock (.inl (j, ⟨b, i, u⟩)) ∈ F then 1 else 0 := by
    apply sum_congr rfl
    intro i _
    rw [hits, card_filter]
    rfl
  rw [hits, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  refine congrArg₂ Nat.add ?_ ?_
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, h]
    omega
  · rw [localDraw, card_filter]
    rfl

def paid (j : Bool) : ℕ := (incomingMasks (bodyPart clock) j F).charge +
  (copies clock F j false).card + (copies clock F j true).card

theorem paid_le :
    paid clock F false + paid clock F true + (sumDrawColumns (bodyPart clock) F).card ≤
      (hits clock F).card := by
  rw [supplied_decomposition]
  unfold paid
  have h := charge_body (bodyPart clock) F
  have a := copies_le clock F false false
  have b := copies_le clock F false true
  have c := copies_le clock F true false
  have d := copies_le clock F true true
  omega

theorem source_le (j b : Bool) (i : I) :
    (hits (sourcePart clock j b i) F).card ≤ (hits clock F).card := by
  refine (single_source_le clock F j b i).trans ?_
  rw [supplied_decomposition]
  cases j <;> cases b <;> omega

end PolynomialFrame
end TwoBlockSumBoundary

end

end FTQCLean.AharonovBenOr
