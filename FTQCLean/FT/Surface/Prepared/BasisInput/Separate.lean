/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Source

/-!
# Separation between input data and later supplies

The data kets are consumed by the register input alone. Replacing
them by arbitrary normalized vectors cannot affect the private
root draw, the prepared work block, or the action at any register
row. A comparison stock in the proof can therefore fill the unused
entries with zero representatives of the same residuals.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

def replace (v : Stock K r n k) (u : RowIndex K r n k → Square (K + 1)) : Stock K r n k :=
  fill (D := fun j => Block (Job.Shape j)) v u

variable (ω : Ω) (v : Stock K r n k) (u : RowIndex K r n k → Square (K + 1))

theorem same_work (i : RowIndex K r n k) :
    replace v u (Route.workJob (.inl i)) = v (Route.workJob (.inl i)) := rfl

theorem same_root (j : Fin (8 * k)) :
    root path L ω (replace v u) j = root path L ω v j := by
  have a : panel path L ω (replace v u) j = panel path L ω v j := rfl
  have b : leaves path L ω (replace v u) j = leaves path L ω v j := rfl
  rw [root, root, a, b]

theorem same_roots : roots path L ω (replace v u) = roots path L ω v :=
  congrArg Draw.all (funext (same_root path L ω v u))

theorem same_actual (i : RowIndex K r n k) (p : Packet (K + 1)) :
    actual (n := n + 1) (row path L ω (replace v u) i) p = actual (row path L ω v i) p := by
  funext a
  cases a with
  | gate | merge => rfl
  | read _ dst => cases dst <;> rfl

theorem same_program (R : Roots K k) :
    program path L ω (replace v u) R = program path L ω v R := by
  funext i j
  exact same_actual path L ω v u i _

variable {path L x ω v}

theorem comparison_stock (h : Lands path L x ω v) :
    ∃ u, Route.Lands path L ω (replace v u) := by
  let u (i : RowIndex K r n k) : Square (K + 1) :=
    ⟨pa (Route.residual path L ω (site i)) *ᵥ Target.ket (K + 1) .zero,
      (Register.mass_isometry (Bell.pa_iso _) _).trans (Target.norm _ _)⟩
  refine ⟨u, ?_⟩
  intro j
  by_cases e : ∃ i, j = site i
  · obtain ⟨i, rfl⟩ := e
    exact Scanned.Phase.refl (u i).ket
  have a := h j
  erw [goal, original (D := fun t => (Job.Shape t → F2) → ℂ) _ _ j e] at a
  erw [replace, original (D := fun t => Block (Job.Shape t)) _ _ j e]
  exact a

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
