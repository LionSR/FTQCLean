/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Routed

/-!
# Loading the actual T packet directly into a ZZ scan

The next operation requests the work patch as the first member
of a merging pair. Each emitted carrier reaches the correct merged
input at the next pulse and retires on the incoming Bell path.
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

namespace PatchWire

open Calendar (Key)

theorem Pipeline.merge_at {p w t d : ℕ} (F : Pipeline K r n k p w t d)
    (j : Fin d) (g : Pair p) (h : F.step j = some (.merge g)) :
    (F.route.contact (j, g.i)).surgery = true := by
  change surgery (F.step j) ((plan F.size (F.step j)).symm g.i).1 = true
  have u : (plan F.size (some (.merge g))).symm g.i = (0, false) :=
    (Equiv.symm_apply_eq _).mpr ((Pairs.at_both _ g.ne).1.symm)
  rw [h, u]
  exact decide_eq_true rfl

namespace RunLog

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k)
    (x : A n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω) (v : Tape path L x hk P ω)

theorem loaded {j l : Fin (8 * k)} (g : Pair (Pad.width n + 1)) (e : j.val + 1 = l.val)
    (h : (instructions path L x hk P ω v).1 j = some (.read g.i .t))
    (m : (instructions path L x hk P ω v).1 l = some (.merge g)) (q : Q K) :
    let c := (register path L x hk P ω v).route.contact (l, g.i)
    let a := emit (device path L x hk P ω v j).parcel.source q
    let C := plan path L x hk P ω v
    let z := Wiring.Global.pulse c.dst (c.rename q) .readX
    c.surgery = true ∧ C.link a (inlet c.dst true (c.rename q)) ∧
      C.Chain a z ∧ C.retires z := by
  intro c a C z
  have u := routed path L x hk P ω v
  have hc : c ∈ (network path L x hk P ω v).board := u.data l g.i
  have src : c.src = (device path L x hk P ω v j).parcel.source := u.magic e h
  have mode : c.surgery = true := (register path L x hk P ω v).merge_at l g m
  have f := u.gates.incoming c hc q
  have b := u.gates.bell c hc q
  rw [src, mode] at f
  have g₁ := b.1
  rw [src] at g₁
  exact ⟨mode, f, g₁, b.2.1⟩

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
