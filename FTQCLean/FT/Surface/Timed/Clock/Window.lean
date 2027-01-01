/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Moments

/-!
# Exact native locations at each time

A region may have more physical inputs than outputs, as in bridge
readout. Each entry, matching, idle, check measurement, final data
slot and terminal pulse is in bijection with a specific site in the
corresponding layer. The bijection uses the native two-wire ledger.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Memory.Extraction (Beat Moment Round clock clock_length clock_perm)
open Bell (Pulse)
open Bell.Native (Wire owner)
variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq Z] [DecidableEq X]

noncomputable def order (T : ℕ) : Fin (span T) ≃ When T :=
  (finCongr (timeline_length T).symm).trans <|
    Equiv.ofBijective (timeline T).get
      ⟨(timeline_nodup T).injective_get, fun x => List.mem_iff_get.mp (covered x)⟩

theorem order_get (T : ℕ) (i : Fin (span T)) :
    order T i = (timeline T).get (i.cast (timeline_length T).symm) := rfl

variable (R : Round P Z X) (Q : Type)

abbrev Occurrence (T : ℕ) := R.Events T ⊕ Q × Pulse

def Site {T : ℕ} : When T → Type
  | .inl (.inl (_, b)) => R.Native b
  | .inl (.inr _) => P
  | .inr d => Q × {p : Pulse // stage p = d}

noncomputable def byTime (T : ℕ) :
    Occurrence R Q T ≃ Σ t : When T, Site R Q t :=
  (Equiv.sumCongr (R.ledgerEquiv T) (Equiv.refl (Q × Pulse))).trans
    { toFun
        | .inl (.inl ⟨a, x⟩) => ⟨.inl (.inl a), x⟩
        | .inl (.inr p) => ⟨.inl (.inr ()), p⟩
        | .inr (q, p) => ⟨.inr (stage p), q, p, rfl⟩
      invFun
        | ⟨.inl (.inl a), x⟩ => .inl (.inl ⟨a, x⟩)
        | ⟨.inl (.inr _), p⟩ => .inl (.inr p)
        | ⟨.inr _, q, p, _⟩ => .inr (q, p)
      left_inv := by rintro ((⟨a, x⟩|p)|⟨q, p⟩) <;> rfl
      right_inv := by
        rintro ⟨((a|⟨⟩)|d), x⟩
        · rfl
        · rfl
        rcases x with ⟨q, p, rfl⟩
        rfl }

noncomputable def window (T : ℕ) :
    Occurrence R Q T ≃ Σ i : Fin (span T), Site R Q (order T i) :=
  (byTime R Q T).trans (Equiv.sigmaCongrLeft (order T)).symm

theorem terminal_time {T : ℕ} (q : Q) (p : Pulse) :
    (byTime R Q T (.inr (q, p))).1 = .inr (stage p) := rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
