/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.Stamp

/-!
# Port certificates and the repeated native circuit

Assignments are pointwise in the physical seed and independent of
the selected controller operation. The chronological matrix product
starts at the entry marks and keeps both scan records.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Memory.Extraction (Round pairRound Ledger atRound finalMark MemoryDraw)
open Bell (MemTape MergeTape Pulse)
variable {K n : ℕ}

structure Assigned (s : Line (K + 1)) (labels : Local K → Stamp) : Prop where
  reset : s.mask = 0
  terminal : s.station.base = Bell.packet (fun q t => labels (.inr (.inr (q, t))))
  memory : ∀ e : Recovery K,
    let d := (pairRound (K + 1)).embed (K + 1) e
    s.memory d.1 d.2 = labels (.inl e)
  seam : ∀ e : Join K,
    let d := (Merged.checks (K + 1)).embed (K + 1) e
    s.merge d.1 d.2 = labels (.inr (.inl e))

theorem assigned {A B Ω : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (path : Ω → Finset (Route.Space K A B)) (L : Ω → Route.Space K A B → Stamp)
    (ω : Ω) (v : Inputs K A B) (a : A) :
    Assigned (Route.port path (fuse L) ω v a) (strike path L ω a) :=
  ⟨mask _ _ _ _ _, on_pulse _ _ _ _ _, on_pair _ _ _ _ _, on_merge _ _ _ _ _⟩

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq Z] [DecidableEq X] {T : ℕ}

noncomputable def rounds (R : Round P Z X) (f : Ledger P Z X T)
    (o : Fin (T + 1) → (Z → F2) × (X → F2)) :=
  runPrefix (1 : QubitOp P) (fun i s => R.native (atRound f i) s.1 s.2) o (Fin.last T)

theorem rounds_eq (R : Round P Z X) (f : Ledger P Z X T)
    (o : Fin (T + 1) → (Z → F2) × (X → F2)) :
    rounds R f o = R.run f o (Fin.last T) := R.native_run f o _

def lastMark (f : Ledger P Z X T) : Bell.Mask P :=
  (fun q => (finalMark f q).1, fun q => (finalMark f q).2)

theorem before {m : ℕ} (f : MemoryDraw m T) (o : Memory.Reports m T) :
    MemoryDraw.beforeTerminal f o = pa (lastMark f) * rounds (pairRound m) f o := by
  rw [rounds_eq, pa, CodeGrowth.W, Matrix.mul_assoc]
  rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
