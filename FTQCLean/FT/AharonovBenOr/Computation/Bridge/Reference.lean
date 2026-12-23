/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Closed
import FTQCLean.FT.AharonovBenOr.Computation.Interface.Digits

/-!
# The comparison map is evaluated on actual hardware digits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable (a : Adapter Q (words E T)) [DecidableEq O]

def repack (D : Device Q B F) : Device T (grid B E) (grid F E) :=
  (injectDigits a F).comp (extract a D)

omit [DecidableEq O] in
theorem repack_tp {D : Device Q B F} (h : D.IsTP) : (repack a D).IsTP :=
  (injectDigits_tp a F).comp (extract_tp a h)

theorem inject_test (f : Wire F Q → O) (z : O) :
    (injectDigits a F).adjoint.map (test (f ∘ a.read) z) = test f z := by
  have he : test (f ∘ a.read) z =
      ((a.unpack _).adjoint.map (test f z)).submatrix (collect F E T) (collect F E T) := by
    rw [a.unpack_test]
    change test ((f ∘ a.output) ∘ collect F E T) z = _
    ext i j
    simp [test, Matrix.diagonal_apply]
  rw [injectDigits, he, pull_reindex, a.pack_unpack_pull]
  rfl

theorem repack_born (D : Device Q B F) (f : Wire F Q → O) (M : Act T (grid B E) (grid B E)) :
    born (f ∘ a.read) ((repack a D).map M) = born f ((extract a D).map M) := by
  funext z
  rw [repack, KrausFamily.map_comp, born, born, ← trace_test, ← trace_test,
    Matrix.trace_mul_comm, (injectDigits a F).trace_map_mul, inject_test,
    Matrix.trace_mul_comm]

omit [DecidableEq O] in
theorem unpack_one (B : Ports) : (a.unpack B).adjoint.map 1 = 1 := by
  simpa only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
    Matrix.conjTranspose_conjTranspose, KrausFamily.effect] using
    KrausFamily.isTP_iff_effect_eq_one.mp (a.unpack_tp B)

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
