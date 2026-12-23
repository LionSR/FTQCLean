/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Changes
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators

/-!
# A continuous family of gate descriptions

The coordinate is encoded in a single diagonal phase. The
parameter can be recovered from that phase by cross multiplication.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

def phase (x : ℝ) : ℂ :=
  (x + Complex.I) / (x - Complex.I)

theorem denominator (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp at hi

theorem unit_phase (x : ℝ) : ‖phase x‖ = 1 := by
  have he : (x : ℂ) + Complex.I = star ((x : ℂ) - Complex.I) := by simp
  rw [phase, he, norm_div, norm_star]
  exact div_self (norm_ne_zero_iff.mpr (denominator x))

theorem parameter : Function.Injective phase := by
  intro x y h
  unfold phase at h
  have he := (div_eq_div_iff (denominator x) (denominator y)).mp h
  have hz : ((x : ℂ) - y) * (2 * Complex.I) = 0 := by
    linear_combination -he
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hI))

def twist (i : N) (x : ℝ) : Un := axis i (phase x) (unit_phase x)

def label (G : Γ → Matrix.unitaryGroup N ℂ) (i : N) (x : ℝ) : Γ → Un :=
  MulAut.conj (twist i x) ∘ G

end

end FTQCLean.AharonovBenOr.GateNames
