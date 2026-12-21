/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicUniform
import FTQCLean.FT.AharonovBenOr.CompilerAlgebraicEnvironment

/-!
# From the numeric compiler to a printer for all algebraic unitaries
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

variable {X : Type} [Fintype X] [DecidableEq X] {L : Layout Q X}
    {S : Set (Matrix.unitaryGroup X ℂ)}

def Unitaries (G : Alphabet Q) (L : Layout Q X) :=
  ∀ U : Matrix.unitaryGroup X ℂ, Algebraic U.val →
    Generates G L L (KrausFamily.single U.val).map

theorem print_unitaries [Nonempty X] (B : Builder G L S w) (hw : 0 < w)
    (hs : AlgebraicSet S) : Unitaries G L := by
  intro V hv
  obtain ⟨U, μ, hμ, he, hu⟩ := lift_fixed B.e (V := V) hv
  let p k := describe B.q B.g U (k + 1)
  have hp (k) : ValidFor B.q B.e B.g V (p k) :=
    ⟨U, μ, hμ, he, describe_valid _ _ _ _⟩
  have hf : Fast unary (word B.m) (fun k => emit B.q B.on (p k)) :=
    (addresses_fast (U := U) B.ready (B.book.algebraic hs) hu B.on).comp Fast.succ
  let r := B.q.baseline * 2 ^ B.degree + 1
  have hr : 0 < r := Nat.succ_pos _
  refine ⟨w * r, B.degree, fun k => B.compile (p k), Nat.mul_pos hw hr, print_assemble B hf,
    fun k => ?_⟩
  have hl := (clean_length B.on (machine B.q (p k))).trans (B.ready.machine_length _)
  have ho : w * ((emit B.q B.on (p k)).length + 1) ≤ clock (w * r) B.degree k :=
    overhead (t := k) (d := B.degree) hl
  refine ⟨(B.assemble_cost _).mono (Nat.le_mul_of_pos_right _ hr) ho, ?_⟩
  apply (B.diamond (hp k)).mono
  change 2 * FinitePrecision.radius (k + 1) ≤ _
  rw [FinitePrecision.radius_step]
  linarith

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
