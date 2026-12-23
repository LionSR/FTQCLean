/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Lifts

/-!
# Solovay–Kitaev with the original generators

Identity lifts disappear and phase choices accumulate in one
scalar. No determinant or arbitrary phase gate is charged as an
available physical operation.
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.AharonovBenOr.PolynomialDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

local notation "Special" => Matrix.specialUnitaryGroup N ℂ
variable {S : Set (Matrix.unitaryGroup N ℂ)}
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}

theorem unlift {l : List Special} (hl : IsWord (lifts S) l) :
    ∃ (u : List Un) (z : ℂ), (∀ g ∈ u, g ∈ S) ∧ ‖z‖ = 1 ∧
      (l.prod : Mat) = z • (u.prod : Mat) ∧ u.length ≤ l.length := by
  induction l with
  | nil => exact ⟨[], 1, by simp, norm_one, by simp, le_rfl⟩
  | cons v l ih =>
    obtain ⟨u, z, hu, hz, he, hb⟩ := ih fun _ h => hl _ (List.mem_cons_of_mem _ h)
    obtain ⟨g, hg, w, hw, hf⟩ := hl v List.mem_cons_self
    have hn : ‖w * z‖ = 1 := by rw [norm_mul, hw, hz, one_mul]
    rw [List.prod_cons, Submonoid.coe_mul, hf, he, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rcases hg with rfl | hg
    · exact ⟨u, w * z, hu, hn, by simp, hb.trans (Nat.le_succ _)⟩
    refine ⟨g :: u, w * z, ?_, hn, by rw [List.prod_cons, Submonoid.coe_mul],
      Nat.succ_le_succ hb⟩
    simpa using And.intro hg hu

theorem Universal.words [Nonempty N] (hs : Universal S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (V : Un) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ (u : List Un) (z : ℂ), (∀ g ∈ u, g ∈ S) ∧ ‖z‖ = 1 ∧
        ‖z • (u.prod : Mat) - (V : Mat)‖ < ε ∧
        (u.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM (Fintype.card N - 1) := by
  obtain ⟨K, hK⟩ := solovayKitaev_specialUnitary hs.lift_inverse hs.lift_dense
  refine ⟨max 1 K, le_max_left _ _, fun V ε hp hb => ?_⟩
  obtain ⟨μ, hμ, hV⟩ := exists_phase_mem_specialUnitaryGroup V
  obtain ⟨l, hl, hdist, hlen⟩ := hK ⟨_, hV⟩ ε hp hb
  obtain ⟨u, z, hu, hz, he, hsize⟩ := unlift hl
  refine ⟨u, μ * z, hu, by rw [norm_mul, hμ, hz, one_mul], ?_, ?_⟩
  · have hm : μ ≠ 0 := fun h => by simp [h] at hμ
    have ha : (μ * z) • (u.prod : Mat) - (V : Mat) =
        μ • ((l.prod : Mat) - μ⁻¹ • (V : Mat)) := by
      rw [smul_sub, he, smul_smul, smul_smul, mul_inv_cancel₀ hm, one_smul]
    rw [ha, norm_smul, hμ, one_mul]
    exact hdist
  have hh : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  exact (Nat.cast_le.mpr hsize).trans (hlen.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh _)))

end

end FTQCLean.AharonovBenOr.PolynomialDensity
