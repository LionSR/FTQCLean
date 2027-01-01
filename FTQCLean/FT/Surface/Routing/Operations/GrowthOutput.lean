/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.GrowthInput

/-!
# Outlets of the seed and rectangular stages

At the first size the raw CNOT or idle supplies the next
rectangle. Every later inlet takes the preceding rectangle's
feedback pin, without an uncharged waiting layer.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace Wiring

namespace Growing

open Relay.Ledger.Growth (First Second Before)
open Expansion.Lines (addZeros addPluses)
open Seed (firstScan secondScan)
open Bell (Pulse)

open Calendar (growStart growth_chain)

def exitWide (i : Fin K) : First i.val ↪ Pin (Seed.Sites K) where
  toFun q := pins (wide i) (Strip.contact (firstScan i) (i.val + 1) q .feedback)
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj ((pins (wide i)).injective h)).1)).1

def exitTall (i : Fin K) : Second i.val ↪ Pin (Seed.Sites K) where
  toFun q := pins (tall i) (Strip.contact (secondScan i) (i.val + 1) q .feedback)
  inj' _ _ h := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj ((pins (tall i)).injective h)).1)).1

noncomputable def outlet : (j : Site K) → Old j ↪ Pin (Seed.Sites K)
  | (i, true) => exitWide i
  | (⟨0, _⟩, false) => (PatchWire.raw 4).trans (pins (initial K))
  | (⟨i + 1, h⟩, false) => exitTall ⟨i, by omega⟩

theorem last (j : Site K) (q : Old j) : (base K).sink (outlet j q) := by
  rcases j with ⟨⟨_|i, h⟩, _|_⟩
  · exact Part.sink part (disjoint K) (i := none) (a := PatchWire.raw 4 q) (Encoder.finish q)
  · let i : Fin K := ⟨0, h⟩
    exact Part.sink part (disjoint K) (i := some (i, false))
      (a := Strip.contact (firstScan i) (i.val + 1) q .feedback) (Strip.output _ _ _)
  · let l : Fin K := ⟨i, by omega⟩
    exact Part.sink part (disjoint K) (i := some (l, true))
      (a := Strip.contact (secondScan l) (l.val + 1) q .feedback) (Strip.output _ _ _)
  let l : Fin K := ⟨i + 1, h⟩
  exact Part.sink part (disjoint K) (i := some (l, false))
    (a := Strip.contact (firstScan l) (l.val + 1) q .feedback) (Strip.output _ _ _)

theorem wide_end (i : Fin K) (q : First i.val) :
    tick (exitWide i q) + 1 = growStart i true := by
  change growStart i false + (Offset.atPulse (i.val + 1) .feedback).val + 1 = _
  rw [add_assoc, Offset.feedback]
  exact (growth_chain i).1

theorem tall_end (i : Fin K) (q : Second i.val) :
    tick (exitTall i q) + 1 = 6 + growTime (i.val + 1) := by
  change growStart i true + (Offset.atPulse (i.val + 1) .feedback).val + 1 = _
  rw [add_assoc, Offset.feedback]
  exact (growth_chain i).2

theorem outlet_time (j : Site K) (q : Old j) : tick (outlet j q) + 1 = begins j := by
  rcases j with ⟨i, _|_⟩
  · rcases i with ⟨_|i, h⟩
    · exact congrArg (· + 1) (Encoder.final_time q)
    exact tall_end (K := K) ⟨i, by omega⟩ q
  exact wide_end i q

end Growing

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
