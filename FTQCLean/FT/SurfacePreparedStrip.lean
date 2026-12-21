/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfacePreparedStation

/-!
# Growth strips ending in the prepared Bell circuit

Both rectangular inputs have their own preparation tapes. A strip
uses the same native scans, decoder and physical spectator locations
as before, with its supplied vectors loaded before the two matchings.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open SurfaceGrowth
open CodeGrowth
open Memory.Extraction (Round Ledger GrowthDraw rectRound)
open Expansion.Lines (addZeros addPluses)
open Relay.Ledger.Growth (First Second)
open Relay (Packet)

namespace Strip

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {T : ℕ}
    (G : Growth P X Z) (F : Round P Z X) (f : Ledger P Z X T)
    (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))
    (s : Station P)

noncomputable def circuit (r : Relay.Strip.Tape P X Z T) :=
  s.terminal (Relay.Strip.decode G dx dz r.1) r.2 * Relay.Strip.before F f r.1

theorem tp : Kraus.IsTP (circuit G F f dx dz s) :=
  tp_pair (Relay.Strip.before_tp F f)
    (L := fun o => s.terminal (Relay.Strip.decode G dx dz o)) (fun _ => s.tp _)

theorem compare {d : Bell.Draw P}
    (h : s.Loaded (Relay.Strip.plus G.toCode) (Relay.Strip.zero G.toCode) d)
    (r : Relay.Strip.Tape P X Z T) :
    Scanned.Phase (circuit G F f dx dz s r) (Relay.Strip.circuit G F f dx dz d r) :=
  (h.same (Relay.Strip.decode G dx dz r.1) r.2).mul (Scanned.Phase.refl _)

end Strip

structure Stage (k : ℕ) where
  scans : GrowthDraw k
  left : Station (First k)
  right : Station (Second k)

namespace Stage

variable {k : ℕ} (s : Stage k)

noncomputable def first :=
  Strip.circuit (G₁ (Nat.le_succ (k + 1))) (rectRound _ _) (GrowthDraw.a s.scans)
    (DistProblem.minWeightDecoder _) (DistProblem.minWeightDecoder _) s.left

noncomputable def second :=
  Strip.circuit (G₂ (Nat.le_succ (k + 1))) (rectRound _ _) (GrowthDraw.b s.scans)
    (DistProblem.minWeightDecoder _) (DistProblem.minWeightDecoder _) s.right

noncomputable def op (r : Relay.Stage.Tape k) :=
  (s.second r.2 * Expansion.fresh (addPluses k) true) *
    (s.first r.1 * Expansion.fresh (addZeros k) false)

theorem complete : Kraus.IsTP s.op := by
  have left : Kraus.IsTP s.first := Strip.tp _ _ _ _ _ _
  have right : Kraus.IsTP s.second := Strip.tp _ _ _ _ _ _
  exact tp_pair (tp_after left (Expansion.fresh_iso (addZeros k) false))
    (L := fun _ i => s.second i * Expansion.fresh (addPluses k) true)
    (fun _ => tp_after right (Expansion.fresh_iso (addPluses k) true))

noncomputable def process : Process (PatchWord (k + 1)) (PatchWord (k + 2)) Unit :=
  ⟨Relay.Stage.Tape k, fun _ => (), s.op, s.complete⟩

end Stage

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
