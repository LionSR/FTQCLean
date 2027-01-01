/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Model

/-!
# A real off-code input at the first controller boundary

This physical input is sampled with all preparation faults,
including the final mark on a data corner. The mark is at the
last pulse before a scheduled controller can use this patch.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (RowIndex)
open Route (marks corner)
open Bell.LastPulse (corner_seen)
open Calendar (instant idOf jobTime beginAt)

namespace Strike

variable {K r n k : ℕ} (hk : 0 < k)

noncomputable def key (K r : ℕ) (i : Fin n) : Calendar.Key K r n k :=
  .inr (.inr ⟨Basis.site (Basis.atData K r hk i), (square (K + 1)).last (corner K)⟩)

theorem gate (i : Fin n) :
    idOf (key hk K r i) = Basis.Strike.gate (Basis.atData K r hk i) (corner K) := rfl

theorem final_mark (a : RowIndex K r n k) (q : SurfaceQubit (K + 1)) :
    (jobTime (Basis.site a) ((square (K + 1)).last q)).val + 1 =
      Calendar.cost (Basis.site a) := by
  have siteCost : Calendar.cost (Basis.site a) =
      scan (Fintype.card (SurfaceQubit (K + 1))) := by
    rw [Calendar.cost, show Calendar.extra (Basis.site a) = 0 from rfl, add_zero]
    rfl
  have ht : (jobTime (Basis.site a) ((square (K + 1)).last q)).val =
      (Calendar.patchTime (square (K + 1)) ((square (K + 1)).last q)).val := rfl
  rw [ht, siteCost]
  exact Offset.last_scan (T := Fintype.card (SurfaceQubit (K + 1))) (square (K + 1)).R q

theorem boundary (i : Fin n) :
    instant hk (key hk K r i) + 1 = start K r := by
  let a := Basis.atData K r hk i
  change beginAt hk (Basis.site a) +
    (jobTime (Basis.site a) ((square (K + 1)).last (corner K))).val + 1 = _
  rw [add_assoc, final_mark, Calendar.just_in_time]
  exact Calendar.data_due hk i

noncomputable abbrev draw (K r : ℕ) (i : Fin n) (x : Logical.Bits n) :=
  Basis.sample (Basis.Strike.path K r hk i) (fuse marks) x true

theorem off (K r : ℕ) (i : Fin n) (x : Logical.Bits n) :
    (draw hk K r i x).Ensures (fun v =>
      (Basis.blocks hk v i.succ).ket ∉ (surfaceCode (K + 1)).toStabCode.codeSpace ∧
      Basis.input hk v ∉ surfRegCode (n + 1) (K + 1)) := by
  intro t ht
  have h := Basis.lands (Basis.Strike.path K r hk i) marks x true t ht
  have o := Basis.Strike.outside h
  exact ⟨o, fun e => o (Basis.component _ e i.succ)⟩

end Strike

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
