/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeRound

/-!
# Each marked layer factors into one-qubit Paulis

The bits attached to a single-wire gate contribute Z^z X^x. At an
occupied target the two factors are precisely the two halves of the
same stamp. The sign convention fixes the order even on a Y fault.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

noncomputable def wirePauli (a : F2 × F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun y x => (-1 : ℂ) ^ (a.2.val * y.val) * if y = x + a.1 then 1 else 0

theorem wire_zero : wirePauli 0 = 1 := by
  ext y x
  simp [wirePauli, Matrix.one_apply]

theorem tensor_pauli {I : Type} [Fintype I] [DecidableEq I] (x z : I → F2) :
    zph z * shift x = Matrix.piKronecker (fun i => wirePauli (x i, z i)) := by
  ext v u
  rw [zph_eq, Matrix.diagonal_mul, LatticeSurgery.Seam.Persistent.shift_apply]
  simp only [Matrix.piKronecker_apply, wirePauli, Matrix.of_apply, prod_mul_distrib,
    Toric.Extraction.prod_character]
  by_cases h : v = u + x
  · subst v
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have e : v i ≠ u i + x i := hi
    rw [prod_eq_zero (mem_univ i) (by simp [e])]

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

theorem Scan.tensor_hit (S : Scan P C) (f : Draw P C) (a : Pulse) :
    Frame.noise (S.hit f a) = Matrix.piKronecker (fun w => wirePauli (S.mark f a w)) := by
  rw [Frame.noise, tensor_pauli]
  congr 1
  funext w
  cases w <;> rfl

theorem Scan.idle_mark (S : Scan P C) (f : Draw P C) (t : Color) (w : (S.stage t).Free) :
    S.mark f (link t) w.val = (f w.val (link t)).1 := by
  simp [mark, S.waiting t w]

omit [DecidableEq P] [DecidableEq C] in
theorem Scan.endpoint_marks (S : Scan P C) (f : Draw P C) (w : C ⊕ P) :
    S.mark f first w = (f w first).1 ∧ S.mark f last w = (f w last).1 := by
  simp [mark, (S.endpoints w).1, (S.endpoints w).2]

end LatticeSurgery.Seam.Parallel.Memory.Extraction
