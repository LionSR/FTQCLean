/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Observation

/-!
# A single output stream determines the parameter

Each accuracy may choose a different scalar of modulus one. The
observation still converges to one for a successful compiler.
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

def Approximates (G : Γ → Matrix.unitaryGroup N ℂ) (V : Un) (w : ℕ → List Γ) :=
  ∀ n : ℕ, ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w n).map G).prod.val - V.val‖ < 1 / (n + 1 : ℝ)

variable {w : ℕ → List Γ} {x y : ℝ}

theorem limit (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (h : Approximates (label G i x) (permutation (Equiv.swap i j)) w) :
    Tendsto (fun n => phase x * observe i j k ((w n).map G).prod.val) atTop (𝓝 1) := by
  choose z hz he using h
  let M (n : ℕ) := z n • ((w n).map (label G i x)).prod.val
  have hm : Tendsto M atTop (𝓝 (permutation (Equiv.swap i j)).val) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (he n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := ((continuous_observe i j k).tendsto _).comp hm
  rw [observe_exchange hki hkj] at hl
  exact hl.congr' (Eventually.of_forall fun n =>
    (observe_phase i j k _ (hz n)).trans (observe_label hji hki x (w n)))

theorem unique (hji : j ≠ i) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : Approximates (label G i x) (permutation (Equiv.swap i j)) w)
    (hy : Approximates (label G i y) (permutation (Equiv.swap i j)) w) : x = y := by
  have h₁ := (limit hji hki hkj hx).const_mul (phase y)
  have h₂ := (limit hji hki hkj hy).const_mul (phase x)
  simp only [mul_one] at h₁ h₂
  apply parameter
  exact tendsto_nhds_unique h₂ (h₁.congr' (Eventually.of_forall fun _ => mul_left_comm _ _ _))

end

end FTQCLean.AharonovBenOr.GateNames
