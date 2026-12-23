/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Eight
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Environment
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Uniform

/-!
# Emitting the timed approximation from scalar-entry algorithms
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision FinitePrecision.BitTime
open Turing

variable {Q A B C D : Ports} {G H : Alphabet Q} {I J E F : Type}
    {m n w t d : ℕ}

open Program

variable {Z : Type} [Fintype Z] [DecidableEq Z] {L : Layout Q Z}
    {S : Set (Matrix.unitaryGroup Z ℂ)}

def PolyUnitaries (G : Alphabet Q) (L : Layout Q Z) :=
  ∀ U : Matrix.unitaryGroup Z ℂ, PolyEntries U.val →
    Generates G L L (KrausFamily.single U.val).map

theorem print_poly_unitaries [Nonempty Z] (B : Builder G L S w) (hw : 0 < w)
    (hs : PolySet S) : PolyUnitaries G L := by
  intro V hv
  obtain ⟨t, ht, h⟩ := B.book.tape_poly B.q hs (V := V) hv
  let p k := t (k + 1)
  have hf : Fast unary (word B.m) (fun k => emit B.q B.on (p k)) :=
    ((emit_fast B.ready.offset.pos B.on).comp ht).comp Fast.succ
  let r := B.q.baseline * 2 ^ B.degree + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨w * r, B.degree, fun k => B.compile (p k), Nat.mul_pos hw hr, print_assemble B hf,
    fun k => ?_⟩
  have hl := (clean_length B.on (machine B.q (p k))).trans (B.ready.machine_length _)
  have hk : (p k).1 = k + 1 := (h _).1
  rw [hk] at hl
  have ho : w * ((emit B.q B.on (p k)).length + 1) ≤ clock (w * r) B.degree k :=
    overhead (t := k) (d := B.degree) hl
  refine ⟨(B.assemble_cost _).mono (Nat.le_mul_of_pos_right _ hr) ho, ?_⟩
  apply (B.diamond (h (k + 1)).2).mono
  rw [(h (k + 1)).1, FinitePrecision.radius_step]
  linarith

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
