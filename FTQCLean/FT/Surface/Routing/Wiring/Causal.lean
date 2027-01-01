/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Seam

/-!
# Choosing physical wire labels from present and past contacts

Matching changes in an unreached rack cannot change earlier labels.
In particular every register or factory output is assigned a wire
without knowing whether a later instruction will consume it.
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

variable (H : Network K r n k) {t : ℕ}

/-- Equality of contacts already requested on entering layer t. -/
def Known (t : ℕ) := ∀ c : Cable K r n k, Epoch.begins c.dst.1 ≤ t →
  (c ∈ G.board ↔ c ∈ H.board)

theorem Known.symm (e : Known G H t) : Known H G t := fun c h => (e c h).symm

theorem same_mode (e : Known G H t) (i : PatchWire.Port K r n k)
    (hi : Epoch.begins i ≤ t) : mode G i = mode H i := by
  classical
  have a : (∃ x ∈ G.board, x.dst.1 = i ∧ x.surgery) ↔
      (∃ x ∈ H.board, x.dst.1 = i ∧ x.surgery) := by
    constructor
    · rintro ⟨x, h, rfl, u⟩
      exact ⟨x, (e x hi).mp h, rfl, u⟩
    rintro ⟨x, h, rfl, u⟩
    exact ⟨x, (e x hi).mpr h, rfl, u⟩
  exact Bool.eq_iff_iff.mpr (by simpa only [mode, decide_eq_true_eq] using a)

theorem prior (e : Known G H t) {a b : Leg K r n k} (l : instant a < t)
    (h : (base (mode G)).edge a b) : (base (mode H)).edge a b := by
  rcases h with ⟨i|s|j, x, y, rfl, rfl, g⟩
  · change Pin (Local K) at x y
    change Epoch.time (.inl (i, x.1)) < t at l
    rw [Epoch.port_time] at l
    change (Row.edges K (mode G i)).edge x y at g
    rw [same_mode G H e i (by omega)] at g
    exact Part.link _ (separate (mode H)) (i := .inl i) (a := x) (b := y) g
  · exact Part.link _ (separate (mode H)) (i := .inr (.inl s)) (a := x) (b := y) g
  exact Part.link _ (separate (mode H)) (i := .inr (.inr j)) (a := x) (b := y) g

theorem prior_link (e : Known G H t) {a b : Leg K r n k} (l : instant a < t)
    (h : (flow G).link a b) : (flow H).link a b := by
  rcases h with (h|h)|⟨⟨c, q⟩, rfl, rfl⟩
  · exact local_link H (prior G H e l h)
  · exact Or.inl (Or.inr h)
  change instant (emit c.val.src q) < t at l
  have hi : Epoch.begins c.val.dst.1 ≤ t := by
    rw [← c.val.time, ← PatchWire.out_time _ q]
    exact l
  exact contact H c.val ((e _ hi).mp c.property) q

theorem causal (e : Known G H t) {a : Leg K r n k} (ha : instant a ≤ t) :
    (flow G).wire a = (flow H).wire a := by
  apply (flow G).causal
  intro j hj
  funext x y
  apply propext
  exact and_congr_left fun h => ⟨prior_link G H e (h.symm ▸ hj.trans_le ha),
    prior_link H G (Known.symm _ _ e) (h.symm ▸ hj.trans_le ha)⟩

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
