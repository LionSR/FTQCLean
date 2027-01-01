/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Patch

/-!
# The phase component is independent of the private tape

One may choose its representative after fixing the physical
faults. No sparsity or success condition is needed. Removing
the initial offset leaves the same detector word on all
positive-weight branches of the preparation.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling

open SurfaceComputation.Window FrameDem

variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq Q]
    (A : Checks P Q) (b : ℕ) (g : Checks.Site P Q → F2)

noncomputable def forecastPhase :=
  let M := Detector.band A.H false (Fintype.card P)
  M.decode b ((Detector.dem A.H false _).H *ᵥ g)

noncomputable def remainder :=
  let f := forecastPhase A b g
  final f + A.gauge false (A.report g + A.report f) + final g

theorem phase_result {u : Q → F2} {r : Checks.Reports P Q}
    (h : Detector.Matches A.H false g u r) :
    A.state false (A.buffered false b r + final g + A.gauge false u) =
      A.state false (remainder A b g) := by
  rw [Checks.buffered_eq, Detector.on_record _ _ h]
  have first : r 0 = A.report g + u := h.2 0
  change A.state false (final (forecastPhase A b g) +
    A.gauge false (r 0 + A.report (forecastPhase A b g)) + final g + A.gauge false u) = _
  simp only [remainder, Checks.state, Checks.lineAt, Checks.gauge, Bool.false_eq_true,
    ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec_add, A.onto,
    first, Prod.mk.injEq, and_true]
  have t (a r s z : Q → F2) : a + (r + u + s) + z + u = a + (r + s) + z := by
    rw [add_right_comm r u, ← add_assoc a, add_right_comm _ u z, add_assoc _ u u,
      F2.vec_add_self, add_zero]
  exact t _ _ _ _

end LatticeSurgery.Seam.Parallel.Initialization.Rolling
