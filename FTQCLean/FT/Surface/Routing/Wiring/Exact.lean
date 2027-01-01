/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Online

/-!
# The exact source of each global edge

Every connection belongs to a local native circuit, to a Bell
supply, or to a selected cable. There are no other carriers.
Each Bell CNOT uses two distinct wires at one location.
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

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

open PatchWire (Network Cable)

variable (G : Network K r n k)

theorem exact_link (a b : Leg K r n k) :
    (flow G).link a b ↔ (base (mode G)).edge a b ∨
      (∃ d, give d = a ∧ take d = b) ∨
      ∃ c ∈ G.board, ∃ q, emit c.src q = a ∧ inlet c.dst c.surgery (c.rename q) = b := by
  constructor
  · rintro ((e|⟨d, x, y⟩)|⟨⟨c, q⟩, x, y⟩)
    · exact Or.inl e
    · exact Or.inr (Or.inl ⟨d, x, y⟩)
    exact Or.inr (Or.inr ⟨c.val, c.property, q, x, y⟩)
  rintro (e|⟨d, rfl, rfl⟩|⟨c, h, q, rfl, rfl⟩)
  · exact local_link G e
  · exact supply_link G d
  exact contact G c h q

theorem bell_joint (i : PatchWire.Port K r n k) (q : Patches (K + 1)) (p : Bell.Pulse)
    (h : p = .create ∨ p = .consume) :
    #((flow G).layout.qubits (.inl (i, .inr (.inr (q, p))))) = 2 := by
  refine joint G _ ?_
  exact row_live G (i := i) (a := right (right ((q, p), true)))
    (Matching.live.add (right_live _ (right_live _ (Terminal.present q p true (Or.inr h))))
      (Row.available K _))

theorem bare_joint (i : Seeds r k) (j : Fin 5) :
    #((flow G).layout.qubits (.inr (.inl (i, .inl (.inl (.inl (.inr j))))))) = 2 := by
  refine joint G _ ?_
  refine seed_live G (i := i) (a := pins (Growing.initial K) (.inl (.inr j), true)) ?_
  refine Matching.live.add ?_ (Growing.available K)
  exact Part.live _ (Growing.disjoint K) (i := none) (a := (.inl (.inr j), true))
    (Encoder.gate j 1)

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
