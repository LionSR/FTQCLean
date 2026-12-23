/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineUniversal
import FTQCLean.FT.AharonovBenOr.Compiler.Program.Dilation

/-!
# The exact workspace release channel

The trace-preserving condition fixes the multiplicity of each
basis bra. This proof uses the implemented readout and therefore
also verifies the channel on off-diagonal inputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem sum_labels [Fintype I] (v : I → Y)
    (h : ∀ y, ∑ i, (if y = v i then (1 : ℂ) else 0) = 1) (f : Y → ℂ) :
    ∑ i, f (v i) = ∑ y, f y := by
  calc
    _ = ∑ i, ∑ y, (if y = v i then (1 : ℂ) else 0) * f y := by simp
    _ = ∑ y, (∑ i, (if y = v i then (1 : ℂ) else 0)) * f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [h, one_mul]

theorem trace_family (x : X) (K : KrausFamily (X × Y) X) (hk : K.IsTP)
    (h : ∀ i, ∃ y, K.op i = selectRow X y) :
    K.map = (KrausFamily.traceRight X Y).map := by
  choose v hv using h
  have he (i : K.Index) :
      K.op i = (basisInclusion (Function.Embedding.sectL X (v i)))ᴴ := by
    rw [hv]
    ext j ⟨k, l⟩
    simp [selectRow, Matrix.basisInclusion, Matrix.one_apply, eq_comm]
  have hc (y : Y) : ∑ i, (if y = v i then (1 : ℂ) else 0) = 1 := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect] at hk
    have hh := congrArg (fun A => A (x, y) (x, y)) hk
    simp only [Matrix.sum_apply, Matrix.one_apply_eq] at hh
    refine Eq.trans (Finset.sum_congr rfl ?_) hh
    intro i _
    by_cases hy : y = v i <;>
      simp [hv, selectRow, Matrix.mul_apply, hy, eq_comm]
  apply LinearMap.ext
  intro A
  rw [KrausFamily.map_traceRight, KrausFamily.map_apply]
  ext i j
  simp only [Matrix.sum_apply, he, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply,
    Matrix.partialTraceRight_apply]
  exact sum_labels v hc fun y => A (i, y) (j, y)

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M]

theorem trace_channel :
    (release L M).channel.map = (KrausFamily.traceRight X Y).map :=
  trace_family (origin L) _ (release L M).channel_tp fun i =>
    release_matrix L M ((release L M).channel_act i)

omit [Fintype Y] in
theorem allocate_channel :
    (allocate L M).channel.map =
      (KrausFamily.embed (Function.Embedding.sectL X (origin M))).map := by
  let := Fintype.ofEquiv _ M.unpack
  let : Nonempty X := ⟨origin L⟩
  let e := Function.Embedding.sectL X (origin M)
  have hh : (allocate L M).Exact (basisInclusion e) := by
    intro A ha
    rw [allocate_matrix _ _ _ ha]
    ext x y
    rw [columnsOf, Matrix.of_apply, Matrix.basisInclusion, Matrix.submatrix_apply,
      Matrix.one_apply]
    rfl
  exact hh.line.channel (basisInclusion_isIsometry _)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
