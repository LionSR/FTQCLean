/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Erase
import FTQCLean.FT.Surface.Syndrome.Timeline

/-!
# Normalizing each Z readout while retaining all Born probabilities

Replace only the final ancilla mark by its first X component.
This choice leaves the native operator for each joint report
unchanged up to an outcome-dependent sign.
-/

open Finset Matrix ZFrame SurfaceComputation
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X] {T : ℕ}

def reduceZ (f : Pattern P Z X) : Pattern P Z X
  | .inr (.inl c), .inr (.inl (.inr (.inr _))) =>
      (((f (.inr (.inl c)) (zBeat last)).1.1, 0), 0)
  | v, a => f v a

def simple (f : Ledger P Z X T) : Ledger P Z X T :=
  fun v a => match (frameOrder P Z X T).symm v with
    | .inl (i, u) => reduceZ (atRound f i) u a
    | .inr _ => f v a

omit [Fintype P] [Fintype Z] [Fintype X] in
theorem simple_round (f : Ledger P Z X T) (i : Fin (T + 1)) :
    atRound (simple f) i = reduceZ (atRound f i) := by
  funext u a
  simp only [atRound, simple, Equiv.symm_apply_apply]

variable [DecidableEq P] [DecidableEq Z] [DecidableEq X]

theorem round_phase (R : Round P Z X) (f : Pattern P Z X) (s : Z → F2) (t : X → F2) :
    ∃ a, R.native f s t = F2.sign ℂ a • R.native (reduceZ f) s t := by
  have z : zDraw (reduceZ f) = Scan.trim (zDraw f) := by
    funext v b
    rcases v with c|q <;> rcases b with _|i|u <;> rfl
  have x : xDraw (reduceZ f) = xDraw f := by
    funext v b
    cases v <;> rfl
  refine ⟨(R.sz.hit (zDraw f) last).az ⬝ᵥ s, ?_⟩
  rw [Round.native_eq, Round.native_eq, Round.record, Round.record,
    Round.scans, Round.scans, z, x, Scan.erase, Matrix.mul_smul, Matrix.smul_mul]
  rfl

end LatticeSurgery.Seam.Parallel.Memory.Extraction
