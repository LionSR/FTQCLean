/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Marks
import FTQCLean.FT.Surface.Prepared.Attempt.Station

/-!
# Terminal inputs on both strip shapes and every register pair

For each physical pulse, identify the comparison label. At a
register port the two halves are a pair of independent preparations
conditional on the physical seed. The strip coordinates are disjoint.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Scanned.Wiring (Used Admitted)
open Bell (Contact Pulse)

namespace Route

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Space K A B)) (L : Ω → Space K A B → Stamp)

open Scanned.Wiring (original reduced)
open Relay.Ledger (ends)
open Relay.Ledger.Growth (First Second)
open Bell (Allowed packMask)

variable [DecidableEq B]

theorem injected (ω : Ω) (j : Job K A B) (q : Job.Shape j) :
    let d := residual path L ω j
    marked path L ω (index j) (point j q) (pulse j) =
      native path L ω (index j) (point j q) (pulse j) + ((d.1 q, d.2 q), 0) := by
  rw [marked_eq, delta_at]

theorem same (ω : Ω) (i : LineIndex K A B) (hi : real i)
    (u : Patches (K + 1)) (t : Pulse) (hp : t ≠ .plus) (hz : t ≠ .zero) :
    marked path L ω i u t = native path L ω i u t := by
  rw [marked_eq, after_input _ i hi u t hp hz, add_zero]

noncomputable def both (ω : Ω) (a : A) (p : Bool) :=
  packMask (residual path L ω (Job.ancilla a p false)) (residual path L ω (Job.ancilla a p true))

theorem register (ω : Ω) (a : A) :
    Input.Added (native path L ω (.inl (core a))) (marked path L ω (.inl (core a)))
      (both path L ω a true) (both path L ω a false) := by
  intro u
  refine ⟨?_, ?_, same path L ω _ (main a) u⟩
  · cases u with
    | inl q => exact injected path L ω (Job.ancilla a true false) q
    | inr q => exact injected path L ω (Job.ancilla a true true) q
  cases u with
  | inl q => exact injected path L ω (Job.ancilla a false false) q
  | inr q => exact injected path L ω (Job.ancilla a false true) q

theorem wide (ω : Ω) (b : B) (i : Fin K) :
    Input.Added (native path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.first i)
      (marked path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.first i)
      (residual path L ω (Job.strip b i true false))
      (residual path L ω (Job.strip b i false false)) :=
  fun q => ⟨injected path L ω (Job.strip b i true false) q,
    injected path L ω (Job.strip b i false false) q, same path L ω _ (plant b i) _⟩

theorem tall (ω : Ω) (b : B) (i : Fin K) :
    Input.Added (native path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.second i)
      (marked path L ω (.inr (b, i)) ∘ Relay.Ledger.Growth.second i)
      (residual path L ω (Job.strip b i true true))
      (residual path L ω (Job.strip b i false true)) :=
  fun q => ⟨injected path L ω (Job.strip b i true true) q,
    injected path L ω (Job.strip b i false true) q, same path L ω _ (plant b i) _⟩

end Route

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
