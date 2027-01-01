/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Decision

/-!
# Comparing wiring decisions at a clock boundary

Only contacts already requested must agree. Finishing a block
also fixes its output address and the coordinate relabelling,
so its consumer can start at exactly the same boundary.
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

variable {b p w t d : ℕ} {I : Type}

def Seen (b : ℕ) (G H : Board K r n k) :=
  ∀ c : Cable K r n k, Epoch.begins c.dst.1 ≤ b → (c ∈ G ↔ c ∈ H)

namespace Seen

theorem refl (G : Board K r n k) : Seen b G G := fun _ _ => Iff.rfl

theorem union {G H S T : Board K r n k} (p : Seen b G H) (q : Seen b S T) :
    Seen b (G ∪ S) (H ∪ T) := fun c h => or_congr (p c h) (q c h)

theorem parallel {G H : I → Board K r n k} (p : ∀ i, Seen b (G i) (H i)) :
    Seen b (⋃ i, G i) (⋃ i, H i) := by
  intro c h
  simp only [Set.mem_iUnion]
  exact exists_congr fun i => p i c h

theorem contacts (G H : Contacts K r n k I) (clock : I → ℕ)
    (g : ∀ i, Epoch.begins (G.toPatch i).1 = clock i)
    (h : ∀ i, Epoch.begins (H.toPatch i).1 = clock i)
    (p : ∀ i, clock i ≤ b → G.contact i = H.contact i) : Seen b G.board H.board := by
  intro c e
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (p i ((g i).symm.trans_le e)).symm⟩
  rintro ⟨i, rfl⟩
  exact ⟨i, p i ((h i).symm.trans_le e)⟩

end Seen

theorem Cable.same {c d : Cable K r n k} (a : c.src = d.src) (e : c.dst = d.dst)
    (g : c.surgery = d.surgery) (r : c.rename = d.rename) : c = d := by
  cases c
  cases d
  dsimp only at a e g r
  subst_vars
  rfl

structure Parcel.Same (b : ℕ) (A B : Parcel K r n k t) : Prop where
  seen : Seen b A.net.board B.net.board
  result : t ≤ b → A.source = B.source ∧ A.label = B.label

theorem Parcel.Same.retime {A B : Parcel K r n k t} (e : Same b A B) {t' : ℕ} (h : t = t') :
    Same b (A.retime h) (B.retime h) :=
  ⟨e.seen, fun u => e.result (h.trans_le u)⟩

theorem Rack.same {A B : Rack K r n k w t} (p : A.port = B.port)
    (q : A.packet = B.packet) (a : A.packetLabel = B.packetLabel) : A = B := by
  cases A
  cases B
  dsimp only at p q a
  subst_vars
  rfl

theorem Rack.same_inputs {A B : Rack K r n k w t} (e : A.port = B.port)
    (h : p = (w + 1) * 2) (a : Step p) : A.inputs h a = B.inputs h a := by
  cases A
  cases B
  dsimp only at e
  subst_vars
  rfl

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
