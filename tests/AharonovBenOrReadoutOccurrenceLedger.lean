/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.ReadoutOccurrenceLedger

/-! Exact shared and wide physical report-origin regressions. -/

open Finset
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open FTQCLean.AharonovBenOr.RecoveryFaultSets

namespace FTQCLean.Tests.AharonovBenOr.ReadoutOccurrenceLedger

variable {b s : Bool → OwnedRecovery.NativeSchedule (Fin 2) 2}
  {pre post : List (Fin 2)}

local notation "Clock" => (PairedClock b pre ⊕ PairedClock s post)

noncomputable local instance reportOriginDecEq : DecidableEq (Clock ⊕ Fin 2) :=
  Classical.decEq _

private def reportClock : Clock ↪ Clock ⊕ Fin 2 :=
  ⟨Sum.inl, fun _ _ h => Sum.inl.inj h⟩

private noncomputable def reports (origin : Wire (Fin 2) → Fin 2) :
    ReadoutOccurrenceLedger (reportClock (b := b) (s := s) (pre := pre) (post := post)) [] :=
  ReadoutOccurrenceLedger.ofOrigins (p := 2) (b := b) (s := s) (pre := pre) (post := post)
    reportClock [] Fin.elim0 (fun w => Sum.inr (origin w))

/-- The two dit outputs in column zero may share a single fault. -/
example :
    ((reports (b := b) (s := s) (pre := pre) (post := post) Prod.snd).reporterColumns
      {Sum.inr 0}).card = 1 := by
  classical
  have he : (reports (b := b) (s := s) (pre := pre) (post := post) Prod.snd).reporterColumns
      {Sum.inr 0} = ({0} : Finset (Fin 2)) := by
    ext i
    simp only [ReadoutOccurrenceLedger.reporterColumns, reports, ReadoutOccurrenceLedger.ofOrigins,
      mem_image, mem_filter, mem_univ, true_and, mem_singleton, Sum.inr.injEq]
    constructor
    · rintro ⟨w, h, rfl⟩
      exact h
    · rintro rfl
      exact ⟨(none, 0), rfl, rfl⟩
  rw [he, card_singleton]

/-- A common origin covering both different columns must instead be
charged width two, even though its occurrence count is still one. -/
example :
    ((reports (b := b) (s := s) (pre := pre) (post := post) (fun _ => 0)).reporterColumns
      {Sum.inr 0}).card = 2 := by
  classical
  have he : (reports (b := b) (s := s) (pre := pre) (post := post)
      (fun _ => 0)).reporterColumns {Sum.inr 0} = (univ : Finset (Fin 2)) := by
    ext i
    simp only [ReadoutOccurrenceLedger.reporterColumns, reports, ReadoutOccurrenceLedger.ofOrigins,
      mem_image, mem_filter, mem_univ, true_and, mem_singleton, eq_self]
    exact ⟨fun _ => trivial, fun _ => ⟨(none, i), rfl⟩⟩
  rw [he, card_univ, Fintype.card_fin]

end FTQCLean.Tests.AharonovBenOr.ReadoutOccurrenceLedger
