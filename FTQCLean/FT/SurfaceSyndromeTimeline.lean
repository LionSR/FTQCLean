/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeHadamard
import FTQCLean.FT.SurfaceSyndromeClock
import FTQCLean.FT.SurfaceSyndromeNormalization

/-!
# Chronological layer products for a complete two-basis round

The same eight matchings run in each basis. This expression uses
combined Hadamard boundary layers for the X scan. The outcome and
fault arguments are exactly those of the round in the threshold proof.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open HierarchyTeleportation (hadamardAll)

variable {P C Z X : Type} [Fintype P] [Fintype C] [Fintype Z] [Fintype X]
  [DecidableEq P] [DecidableEq C] [DecidableEq Z] [DecidableEq X]

namespace Scan

variable (S : Scan P C) (f : Draw P C)

noncomputable def forwardX (ts : List Color) :=
  ts.foldl (fun M t => Frame.noise (S.hit f (link t)) * (S.couple t * M))
    (Frame.noise (S.hit f first) * S.startX)

theorem forwardX_eq (ts : List Color) :
    S.forwardX f ts.reverse = S.circuit f ts * hadamardAll := by
  induction ts with
  | nil => simp only [forwardX, List.reverse_nil, List.foldl_nil, circuit, startX_eq,
      Matrix.mul_assoc]
  | cons t ts ih =>
    unfold forwardX at *
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, circuit]
    simp only [Matrix.mul_assoc]

noncomputable def nativeX (s : C → F2) :=
  S.finishX s * (Frame.noise (S.hit f last) * S.forwardX f order.reverse)

theorem nativeX_eq (s : C → F2) : S.nativeX f s = S.recordX f s := by
  rw [nativeX, finishX_eq, forwardX_eq, recordX, record]
  simp only [Matrix.mul_assoc]

end Scan

namespace Round

variable (R : Round P Z X) (f : Pattern P Z X)

noncomputable def native (s : Z → F2) (t : X → F2) :=
  (R.sx.nativeX (xDraw f) t *
    (R.sz.finish s * (Frame.noise (R.sz.hit (zDraw f) last) *
      R.sz.forward (zDraw f) order.reverse))) *
    Matrix.piKronecker (fun q => wirePauli (f (.inl q) single).1)

theorem native_eq (s : Z → F2) (t : X → F2) : R.native f s t = R.record f s t := by
  rw [native, Scan.nativeX_eq, ← Scan.chronological, record, scans, tensor_pauli]
  rfl

theorem native_complete :
    Kraus.IsTP (fun r : (Z → F2) × (X → F2) => R.native f r.1 r.2) := by
  simp_rw [native_eq]
  exact R.complete f

theorem native_clean (s : Z → F2) (t : X → F2) :
    R.native 0 s t = xMeas R.sx.check t * project R.sz.check s := by
  rw [native_eq, clean]

theorem native_run {T : ℕ} (g : Ledger P Z X T)
    (r : Fin (T + 1) → (Z → F2) × (X → F2)) (i : Fin (T + 1)) :
    runPrefix 1 (fun j o => R.native (atRound g j) o.1 o.2) r i = R.run g r i := by
  induction i using Fin.induction with
  | zero => simp only [run, runPrefix, Fin.induction_zero, Matrix.mul_one, native_eq]
  | succ j ih =>
    simp only [run, runPrefix, Fin.induction_succ, native_eq] at ih ⊢
    rw [ih]

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
