/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Oracle
import FTQCLean.FT.Surface.Trellis.MergeRecord.Distribution
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Suffix

/-!
# Disclosing the entire physical trial

After the deadline we still run the bridge measurement, feedback
and terminal circuit. A finite suffix draw can depend on the tape,
record and emitted answer. Its realization can choose the terminal
marks also as a function of the bridge outcome. Disclose every
one of these values to the next trial, without postselection.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A)

open Bell (EndDraw Sheet)

variable {w : ℕ} {B : Type} [Fintype B]

abbrev Report (A B : Type) (m T : ℕ) :=
  Reports m T × Tape A m T × B × (Fin m → F2) × Sheet m

structure Suffix (A B : Type) [Fintype B] (m T : ℕ) where
  law : Tape A m T → Reports m T → F2 → B → ℝ
  total : ∀ z o y, IsProbDist (law z o y)
  terminal : Tape A m T → Reports m T → F2 → B → (Fin m → F2) → EndDraw m

variable (D : Decision m T w) (d : Suffix A B m T)

noncomputable def joint (b y : F2) (x : Report A B m T) : ℝ :=
  let (o, z, u, t, r) := x
  M.weight z * d.law z o y u *
    mass (Merged.merge (physical (M.record z)) (d.terminal z o y u t) ((o, t), r) *ᵥ
      basis m b 0) * D.answer o y

theorem marginal (b y : F2) :
    ∑ x, M.joint D d b y x = Trial.answer M.raw D b y := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_prod_type, raw, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  have e (u : B) :
      (∑ x, M.joint D d b y (o, z, u, x)) =
      M.weight z * d.law z o y u * born (physical (M.record z)) b o * D.answer o y := by
    rw [Fintype.sum_prod_type]
    simp only [joint, ← sum_mul, ← mul_sum, after]
  simp only [e, ← sum_mul, ← mul_sum, (d.total z o y).sum_eq_one, mul_one]

noncomputable def disclose :
    Trial.Extension (M.raw (m := m) (T := T)) w (Report A B m T) where
  decision := D
  joint := M.joint D d
  nonneg b y x := by
    obtain ⟨o, z, u, t, r⟩ := x
    exact mul_nonneg (mul_nonneg (mul_nonneg (M.distribution.nonneg z)
      ((d.total z o y).nonneg u)) (mass_nonneg _)) ((D.prob o).nonneg _)
  forget := M.marginal D d

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
