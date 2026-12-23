/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Complete
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.FourierSyndrome

/-!
# The actual seventeen-dimensional gate

Use the zero column of one weighted Fourier gate, leaving the
data word alone. The two exchanged basis states differ on data
and both have last digit zero. Only a single Fourier is needed.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

local instance mu14Inst1 : Fact (Nat.Prime 17) := ⟨by decide⟩
local notation "Q" => ZMod 17
local notation "XQ" => N × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (N × ZMod 17) ℂ
local notation "MQ" => Matrix (N × ZMod 17) (N × ZMod 17) ℂ

def omega17 := QuditPauli.phaseChar 17 1

theorem omega_norm : ‖omega17‖ = 1 := by
  rw [omega17, QuditPauli.phaseChar, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem omega_nonreal : omega17.im ≠ 0 := by
  intro h
  have he : star omega17 = omega17 := by
    apply Complex.ext <;> simp [h]
  rw [omega17, GenPauli.star_addChar] at he
  exact (by decide : (-1 : ZMod 17) ≠ 1) (QuditPauli.phaseChar_injective 17 he)

def spread (N : Type) [Fintype N] [DecidableEq N] : Matrix.unitaryGroup (N × ZMod 17) ℂ :=
  ⟨(1 : Matrix N N ℂ) ⊗ₖ weightedFourier 17 1, Matrix.kronecker_mem_unitary
    (one_mem (Matrix.unitaryGroup N ℂ)) (weightedFourier_unitary _ _)⟩

def scale : ℂ := ((Real.sqrt 17 : ℝ) : ℂ)⁻¹

theorem scale_square : scale * scale = 1 / 17 := by
  have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 17)
  rw [scale, ← mul_inv, ← Complex.ofReal_mul, h, one_div]
  norm_num

theorem spread_entry (a b : N) (x : Q) :
    (spread N : MQ) (a, 0) (b, x) = if a = b then scale else 0 := by
  change ((1 : Mat) ⊗ₖ weightedFourier 17 1) _ _ = _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, weightedFourier_apply, scale,
    AddChar.map_zero_eq_one]

theorem spread_mixes [Nonempty N] : Mixes (spread N) := by
  let a : N := Classical.choice ‹Nonempty N›
  have hs : scale ≠ 0 := fun h => by
    have hv := scale_square
    norm_num [h] at hv
  refine ⟨(a, 0), (a, 0), (a, 1), by simp, ?_, ?_⟩ <;> simp [spread_entry, hs]

theorem spread_overlap (h : a ≠ b) : Overlap (a, 0) (b, 0) (spread N) := by
  have hc : star scale = scale := by simp [scale]
  simp only [Overlap, gap_mul, Matrix.conjTranspose_apply, spread_entry,
    h, h.symm, ite_true, ite_false, hc, star_zero]
  linear_combination 4 * scale_square

end

end FTQCLean.AharonovBenOr.PolynomialDensity
