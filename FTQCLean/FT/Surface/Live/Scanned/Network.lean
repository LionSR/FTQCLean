/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Selection

/-!
# One physical experiment for all factory trees and the register

Everything passed to a circuit is derived from the same path and
the same pair of Pauli marks per occurrence. A coupling of the
private tapes is proved separately for each physical draw.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Relay (Packet Leaf RowIndex Roots)
open Relay.Tree (slot child)
open Wiring (padded expand reduced labels line)

namespace Tree

open Relay.Tree (Seeds)

variable {K : ℕ}

noncomputable def sample : (r : ℕ) → (Relay.Tree.Ports r → Line (K + 1)) →
    (Seeds r → Leaf K) → Draw (Packet (K + 1))
  | 0, _, F => (F ()).draw
  | r + 1, H, F => retry (fun c => H ∘ slot r c)
    (fun c i => sample r (H ∘ Relay.Tree.branch r c i) (F ∘ child r c i))

theorem coupled (r : ℕ) (H : Relay.Tree.Ports r → Line (K + 1))
    (J : Relay.Tree.Ports r → Relay.Row (K + 1)) (F : Seeds r → Leaf K)
    (ok : ∀ j, Matches (H j) (J j)) :
    Coupled SamePacket (sample r H F) (Relay.Tree.sample r J F) := by
  induction r with
  | zero =>
    rw [sample, Relay.Tree.sample]
    exact Coupled.refl _ SamePacket.refl
  | succ r ih =>
    rw [sample, Relay.Tree.sample]
    exact retry_same (fun c j => ok (slot r c j))
      fun c u => ih _ _ _ fun j => ok (Relay.Tree.branch r c u j)

end Tree

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

noncomputable def row (ω : Ω) (i : RowIndex K r n k) :=
  line (padded path) (expand L) ω (.inl i)

noncomputable def panel (ω : Ω) (j : Fin (8 * k)) (a : Relay.Tree.Ports r) :=
  line (padded path) (expand L) ω (.inr (j, a))

noncomputable def leaves (ω : Ω) (j : Fin (8 * k)) (i : Relay.Tree.Seeds r) :=
  Relay.Ledger.Growth.leaf
    (Relay.Ledger.seedPath (Wiring.original (padded path)) (j, i))
    (fun u x => expand L u (.inl (Relay.Ledger.seedPort (j, i) x))) ω

noncomputable def root (ω : Ω) (j : Fin (8 * k)) :=
  Tree.sample r (panel path L ω j) (leaves path L ω j)

noncomputable def roots (ω : Ω) : Draw (Roots K k) := Draw.all (root path L ω)

noncomputable def comparePath := reduced (padded path)
noncomputable def compareLabels := labels (padded path) (expand L)

theorem row_same (ω : Ω) (i : RowIndex K r n k) :
    Matches (row path L ω i) (Relay.row (comparePath path) (compareLabels path L) ω i) :=
  Wiring.line_matches _ _ _ _

theorem panel_same (ω : Ω) (j : Fin (8 * k)) (i : Relay.Tree.Ports r) :
    Matches (panel path L ω j i)
      (Relay.panel (comparePath path) (compareLabels path L) ω j i) :=
  Wiring.line_matches _ _ _ _

theorem leaves_eq (ω : Ω) (j : Fin (8 * k)) :
    Relay.leaves (comparePath path) (compareLabels path L) ω j = leaves path L ω j := by
  funext i
  exact Wiring.leaf_eq (padded path) (expand L) ω (j, i)

theorem root_same (ω : Ω) (j : Fin (8 * k)) :
    Coupled SamePacket (root path L ω j)
      (Relay.root (comparePath path) (compareLabels path L) ω j) := by
  rw [Relay.root, leaves_eq]
  exact Tree.coupled _ _ _ _ (panel_same path L ω j)

theorem roots_same (ω : Ω) :
    Coupled (fun x y => ∀ j, SamePacket (x j) (y j)) (roots path L ω)
      (Relay.roots (comparePath path) (compareLabels path L) ω) :=
  Coupled.all (root_same path L ω)

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
