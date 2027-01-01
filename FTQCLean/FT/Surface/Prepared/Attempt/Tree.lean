/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Attempt.Retry
import FTQCLean.FT.Surface.Prepared.Attempt.Growth

/-!
# The prepared retry tree

The encoder, both strip shapes, all holds and the three attempts
are kernels on the actual preparation records. The comparison
tree is used only to certify which deliveries retain a live frame.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet)
open Relay.Tree (slot child)
open Bell (Allowed EndDraw)

namespace Tree

variable {K r : ℕ} {R : Type}

noncomputable def sample : (r : ℕ) → (Relay.Tree.Ports r → Line (K + 1)) →
    (Relay.Tree.Seeds r → Leaf K) → Draw (Packet (K + 1))
  | 0, _, F => (F ()).draw
  | r + 1, H, F => retry (fun c => H ∘ slot r c)
    (fun c i => sample r (H ∘ Relay.Tree.branch r c i) (F ∘ child r c i))

theorem good (D : R → EndDraw (K + 1)) (H : Relay.Tree.Ports r → Line (K + 1))
    (F : Relay.Tree.Seeds r → Leaf K)
    (G : Relay.Tree.Ports r → Relay.Row (K + 1)) (J : Relay.Tree.Seeds r → Relay.Leaf K)
    (all : ∀ j, Valid D (H j) (G j))
    (leaf : ∀ i, (F i).Compatible (J i))
    (frames : ∀ i, Allowed D (Relay.Stages.outputFrame (J i).path))
    (ok : ¬ Relay.Tree.Bad r J) : (sample r H F).Ensures (Packet.Good D) := by
  induction r with
  | zero => exact Leaf.good (leaf ()) ok (frames ())
  | succ r ih =>
    rw [Relay.Tree.Bad] at ok
    rw [sample]
    exact retry_good (d := fun c => G ∘ slot r c) ok (fun c _ j => all _) fun c i =>
      ih _ _ (G ∘ Relay.Tree.branch r c i) (J ∘ child r c i) (fun j => all _)
        (fun j => leaf _) (fun j => frames _)

end Tree

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
