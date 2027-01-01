/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.MergeRecord.Toggle

/-!
# A phase on the ancilla just before destructive Z readout

A change of the last ancilla Z mark changes the effective Pauli
representative on the data by a check. On the measured operator
it contributes just a sign, including on arbitrary entangled inputs.
-/

open Finset Matrix ZFrame SurfaceComputation
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]
    (S : Scan P C) (s : C → F2)

theorem last_phase (d : Hit P C) :
    S.finish s * Frame.noise d =
      F2.sign ℂ (d.az ⬝ᵥ s) • (S.finish s * Frame.noise {d with az := 0}) := by
  have pair (a : C → F2) (b y : P → F2) :
      Sum.elim a b ⬝ᵥ Sum.elim s y = a ⬝ᵥ s + b ⬝ᵥ y := by
    rw [dotProduct, Fintype.sum_sum_type]
    rfl
  ext y w
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_apply]
  simp only [finish_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true,
    Frame.noise, zph_eq, Matrix.diagonal_mul, pair, zero_dotProduct, zero_add, sign_add,
    smul_eq_mul, mul_assoc]

def trim (f : Draw P C) : Draw P C
  | .inl c, .inr (.inr _) => (((f (.inl c) last).1.1, 0), 0)
  | w, t => f w t

variable (f : Draw P C)

theorem before (ts : List Color) : S.circuit (trim f) ts = S.circuit f ts := by
  have same (a : Pulse) (h : a ≠ last) : S.hit (trim f) a = S.hit f a := by
    have e (w : C ⊕ P) : trim f w a = f w a := by
      rcases a with _ | t | t
      · cases w <;> rfl
      · cases w <;> rfl
      exact (h rfl).elim
    simp [hit, mark, e]
  induction ts with
  | nil => rw [circuit, circuit, same _ (by decide)]
  | cons t ts ih => rw [circuit, circuit, same _ (by simp [link, last]), ih]

theorem erase (s : C → F2) :
    S.record f s = F2.sign ℂ ((S.hit f last).az ⬝ᵥ s) • S.record (trim f) s := by
  have eq : S.hit (trim f) last = {S.hit f last with az := 0} := by
    have e (g : Draw P C) (w : C ⊕ P) := (S.endpoint_marks g w).2
    simp only [hit, e]
    rfl
  rw [record, record, ← Matrix.mul_assoc, last_phase, before, eq,
    Matrix.smul_mul, Matrix.mul_assoc]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
