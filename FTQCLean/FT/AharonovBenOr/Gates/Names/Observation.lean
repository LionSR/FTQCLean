/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Universal

/-!
# An observable invariant under global phases

The exchange of two basis states has an anchor at a third state.
The two entries record the parameter independently of scalar lifts.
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

open ReversibleArithmetic LevelReduction

def observe (i j k : N) (X : Mat) := X i j * star (X k k)

omit [Fintype N] [DecidableEq N] in
theorem continuous_observe (i j k : N) : Continuous (observe i j k) := by
  unfold observe
  fun_prop

omit [Fintype N] [DecidableEq N] in
theorem observe_phase (i j k : N) (X : Mat) {z : ℂ} (hz : ‖z‖ = 1) :
    observe i j k (z • X) = observe i j k X := by
  have hh : z * star z = 1 := by simp [Complex.mul_conj', hz]
  simp only [observe, Matrix.smul_apply, smul_eq_mul, star_mul]
  calc
    _ = z * star z * (X i j * star (X k k)) := by ring
    _ = _ := by rw [hh, one_mul]

theorem observe_exchange (hk : k ≠ i) (hk' : k ≠ j) :
    observe i j k (permutation (Equiv.swap i j)).val = 1 := by
  change observe i j k (forwardMatrix (Equiv.swap i j)) = 1
  simp [observe, forward_entry, Equiv.swap_apply_of_ne_of_ne hk hk']

theorem observe_label (hji : j ≠ i) (hki : k ≠ i) (x : ℝ) (w : List Γ) :
    observe i j k (w.map (label G i x)).prod.val =
      phase x * observe i j k (w.map G).prod.val := by
  rw [label, ← List.map_map, List.prod_hom, MulAut.conj_apply]
  simp only [Submonoid.coe_mul, coe_inv', observe, twist, axis_entry, mark,
    ite_eq_right hji, ite_eq_right hki, ↓reduceIte, star_one, mul_one, one_mul]
  rw [mul_assoc]

end

end FTQCLean.AharonovBenOr.GateNames
