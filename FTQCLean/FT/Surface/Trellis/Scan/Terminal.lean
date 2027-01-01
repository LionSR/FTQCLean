/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Outputs
import FTQCLean.FT.Surface.Trellis.Scan.Growth

/-!
# A finite cut before the Bell measurements

The streaming state just before the terminal sheet is computed
without an argument for the sheet. A single last transition takes
its spatial syndrome. This factors the full feedback *function*,
including every possible outcome of that last measurement.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

open CodeGrowth

variable {Q L O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {T N : ℕ} {D : DistProblem (Fin N × Q) O V}

abbrev State (_B : Port D L) := Register Q L (Fintype.card V)

variable (B : Port D L) (first : Word Q → Word Q)

noncomputable def Port.prefixState (r : Fin T → Word Q) : ℕ → State B
  | 0 => (0, emptyBook Q L _)
  | i + 1 => B.push first i (Port.prefixState r i) (sample r i)

theorem Port.prefix_eq (r : Fin T → Word Q) (o : Fin N → Word Q) (i : ℕ)
    (h : ∀ j < i, sample r j = sample o j) :
    B.prefixState first r i = B.stream first o (Fintype.card V) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Port.prefixState, Port.stream, h i (Nat.lt_succ_self _), ih (fun j hj => h j (by omega))]

variable {A : DistProblem (Fin (T + 2) × Q) O V} (F : Port A L)

noncomputable def Port.ready (r : Fin (T + 1) → Word Q) : State F :=
  F.prefixState first r (T + 1)

noncomputable def Port.finish (s : State F) (w : Word Q) :=
  close (F.push first (T + 1) s w).2

theorem Port.last (r : Fin (T + 1) → Word Q) (w : Word Q) :
    F.emit first (CodeGrowth.rec r w) = F.finish first (F.ready first r) w := by
  have h (j : ℕ) (hj : j < T + 1) : sample r j = sample (CodeGrowth.rec r w) j := by
    simp [sample, CodeGrowth.rec, hj, show j < T + 2 by omega]
  have e : sample (CodeGrowth.rec r w) (T + 1) = w := by
    simp [sample, CodeGrowth.rec]
  rw [Port.emit, Port.stream, e, Port.finish, Port.ready, Port.prefix_eq _ _ _ _ _ h]

end SurfaceComputation.Frontier
