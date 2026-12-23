/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.DataAccuracy
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Examples

/-!
# Accounting for the weighted data rotations

Each of the two blocks gets two sets of onsite rotations. These are
additional locations, even when the previous private tail ends in a
wait on the very same wire. The probability estimate counts them.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open NativeSource RecoveryFaultSets RecoveryFaultLocations PhysicalFrame

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

private theorem four_lengths (a b c d : ℕ) :
    Fintype.card (RecoveryClock.Location (Fin a) (Fin b) (Fin c) (Fin d)) =
      a + (b + (c + d)) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]
  simp only [Fintype.card_fin]

theorem block_turns (w : Waits I p) (j : Bool) :
    Fintype.card (f.schedule (withTurns w) j).Clock =
      Fintype.card (f.schedule w j).Clock + 2 * Fintype.card I := by
  rw [four_lengths, four_lengths]
  simp only [schedule, withTurns, tailWithWaits, positions,
    List.length_append, List.length_map, length_toList, card_univ]
  omega

theorem pair_turns (w : Waits I p) :
    Fintype.card (f.Clock (withTurns w)) = Fintype.card (f.Clock w) + 4 * Fintype.card I := by
  have h (v : Waits I p) : Fintype.card (f.Clock v) =
      Fintype.card (f.schedule v true).Clock + Fintype.card (f.schedule v false).Clock +
        Fintype.card (SUMClock I p (fullSchedule I).order) := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.sum_bool]
  rw [h, h w, block_turns, block_turns]
  omega

theorem source_turns (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] :
    Fintype.card (f.SuppliedClock (withTurns w) G) =
      Fintype.card (f.SuppliedClock w G) + 4 * Fintype.card I := by
  have h (v : Waits I p) : Fintype.card (f.SuppliedClock v G) =
      Fintype.card (Bool × (Σ b, I × G b)) + Fintype.card (f.Clock v) := Fintype.card_sum
  rw [h, h w, pair_turns, add_assoc]

theorem ledger_turns (w : Waits I p) (G : Bool → Type) [∀ b, Fintype (G b)] (t : ℕ) :
    Fintype.card (f.SuppliedLedger (withTurns w) G t) =
      Fintype.card (f.SuppliedLedger w G t) + t * (4 * Fintype.card I) := by
  rw [work_card, work_card, source_turns]
  ring

namespace Thirteen

attribute [local instance] prime

abbrev Live (t : ℕ) := frame.PhysicalLedger (withTurns waits) t

theorem live_count (t : ℕ) :
    Fintype.card (Live t) = Fintype.card (Occurrences t) + t * 52 := by
  simpa only [Fintype.card_fin] using frame.ledger_turns waits (fun _ => Port (Fin 13) 17) t

open scoped Classical in
def apparatus (t : ℕ) (F : Finset (Live t)) :
    frame.Machine (frame.workClock (withTurns waits) _ t)
      (frame.workRead (withTurns waits) _ t) positive F :=
  frame.omissionsMachine positive _ _ F

end Thirteen

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
