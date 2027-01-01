/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Lower
import FTQCLean.FT.Surface.Window.Decoder.Logical

/-!
# Optimal observable output with zero lookahead

At each cut there exists a minimum-weight explanation for the
current cumulative correction, modulo the unknown product-state
gauge. The same explanation need not work at another cut. No
past data correction or report flip is rewritten by the controller.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

open FrameDem Detector SurfaceComputation.Window

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}
    (A : Checks P Q) (known : Bool) (r : Trace Q T)

noncomputable def output := (run A known r (Fin.last T)).frame

theorem minimum_path :
    ∃ u : Trace P T, u (Fin.last T) = point A known r (Fin.last T) ∧
      ∀ v, prefixCost A known r u (Fin.last T) ≤ prefixCost A known r v (Fin.last T) := by
  obtain ⟨u, endpt, cost⟩ := attained A known r (Fin.last T) (point A known r (Fin.last T))
  refine ⟨u, endpt, fun v => ?_⟩
  rw [cost]
  exact (minimizes _ _ _ _ _).trans (lower A known r v _)

theorem readout {u : Trace P T} (hu : u (Fin.last T) = point A known r (Fin.last T)) :
    let f := fitted A known r u
    A.state known (output A known r) =
      A.state known (final f + A.gauge known (r 0 + FrameDem.record A.H f 0)) := by
  have e : FrameDem.record A.H (fitted A known r u) 0 =
      raw known r 0 + A.H *ᵥ offset known (u 0) := record_fit A known r u 0
  dsimp only
  rw [final_fit, hu, point, e]
  cases known with
  | true => simp [Checks.gauge, offset, output]
  | false =>
    simp only [Checks.state, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Checks.lineAt, output,
      Checks.gauge, offset, raw, Bool.false_eq_true, ↓reduceIte, F2.vec_add_self, zero_add,
      Matrix.mulVec_add, A.onto, Prod.mk.injEq, and_true]
    rw [add_add_add_comm, F2.vec_add_self, add_zero, add_comm (r 0), add_assoc, F2.vec_add_self,
      add_zero]

theorem optimal [DecidableEq Q] :
    ∃ f, Optimal (dem A.H known T) (changes known r) f ∧
      A.state known (output A known r) =
        A.state known (final f + A.gauge known (r 0 + FrameDem.record A.H f 0)) := by
  obtain ⟨u, hu, light⟩ := minimum_path A known r
  refine ⟨fitted A known r u, ⟨(on_record _ _ (matches_fit A known r u)).symm, ?_⟩,
    readout A known r hu⟩
  intro g fit
  rw [cost_fit]
  exact (light (track A known g)).trans (track_cost A known r g (recover_offset _ _ _ _ fit))

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
