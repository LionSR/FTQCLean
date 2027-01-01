/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Patch

/-!
# Gauge freedom on the known product input

A known check cannot give a nonzero clean outcome on the first
projection. For the other basis the right inverse of the check
matrix is a Pauli stabilizing the product state. These identities
are used only in the comparison with a noisy scan record.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

omit [DecidableEq Z] in
theorem goal_raw :
    B.goal plus = Relay.Strip.unitKet (B.G.proj *ᵥ raw plus P) := by
  cases plus <;> rfl

omit [DecidableEq Z] in
theorem projected :
    ∃ c : ℂ, B.G.proj *ᵥ product plus P = c • B.goal plus := by
  let w := B.G.proj *ᵥ raw plus P
  have ne : Relay.Strip.factor w ≠ 0 := by
    intro h
    have m := B.unit plus
    rw [goal_raw, Relay.Strip.unitKet] at m
    change mass (Relay.Strip.factor w • w) = 1 at m
    simp [h] at m
  refine ⟨Relay.Strip.factor (raw plus P) / Relay.Strip.factor w, ?_⟩
  rw [goal_raw, product, Relay.Strip.unitKet, Relay.Strip.unitKet, Matrix.mulVec_smul, smul_smul]
  exact congrArg (fun a : ℂ => a • w) (div_mul_cancel₀ _ ne).symm

omit [DecidableEq X] [DecidableEq Z] in
theorem raw_invariant (x z : P → F2) (hx : (!plus) = true → x = 0)
    (hz : plus = true → z = 0) : W x z *ᵥ raw plus P = raw plus P := by
  cases plus
  · rw [W, hx rfl, shift_zero', Matrix.one_mul]
    funext v
    rw [Code.zph_mulVec_apply]
    by_cases h : v = 0 <;> simp [raw, h, F2.sign]
  · rw [W, hz rfl, zph_zero, Matrix.mul_one]
    exact funext fun v => LatticeSurgery.Seam.Time.shift_apply _ _ v

omit [DecidableEq X] [DecidableEq Z] in
theorem product_invariant (x z : P → F2) (hx : (!plus) = true → x = 0)
    (hz : plus = true → z = 0) : W x z *ᵥ product plus P = product plus P := by
  rw [product, Relay.Strip.unitKet, Matrix.mulVec_smul, raw_invariant plus x z hx hz]

omit [DecidableEq Z] in
theorem first {s : Z → F2} {t : X → F2}
    (h : M B.G.HZ B.G.HX s t *ᵥ product plus P ≠ 0) :
    ((!plus) = true → s = 0) ∧ (plus = true → t = 0) := by
  cases plus
  · refine ⟨fun _ => ?_, by simp⟩
    by_contra ne
    apply h
    have a : zMeas B.G.HZ s *ᵥ raw false P = 0 := by
      funext v
      by_cases hv : v = 0
      · simp [zMeas, Matrix.mulVec_diagonal, hv, Ne.symm ne]
      simp [zMeas, Matrix.mulVec_diagonal, raw, hv]
    rw [M, zMeas_mul_xMeas B.G.orth, ← Matrix.mulVec_mulVec, product,
      Relay.Strip.unitKet, Matrix.mulVec_smul, a, smul_zero, Matrix.mulVec_zero]
  · refine ⟨by simp, fun _ => ?_⟩
    by_contra ne
    apply h
    have a : xMeas B.G.HX t *ᵥ raw true P = 0 := by
      have e := xMeas_zph B.G.HX t 0 (Φ := raw true P)
        (fun _ => funext fun _ => LatticeSurgery.Seam.Time.shift_apply _ _ _)
      simpa [ne] using e
    rw [M, ← Matrix.mulVec_mulVec, product, Relay.Strip.unitKet, Matrix.mulVec_smul, a,
      smul_zero, Matrix.mulVec_zero]

omit [DecidableEq Z] in
theorem gauge {s : Z → F2} {t : X → F2}
    (hs : (!plus) = true → s = 0) (ht : plus = true → t = 0) :
    M B.G.HZ B.G.HX s t *ᵥ product plus P =
      W (B.x.gauge (!plus) s) (B.z.gauge plus t) *ᵥ (B.G.proj *ᵥ product plus P) := by
  have ax : B.G.HZ *ᵥ B.x.gauge (!plus) s = s := by
    rw [← B.dataX, Checks.gauge]
    split
    · rename_i h
      rw [Matrix.mulVec_zero, hs h]
    exact B.x.onto _
  have az : B.G.HX *ᵥ B.z.gauge plus t = t := by
    rw [← B.dataZ, Checks.gauge]
    split
    · rename_i h
      rw [Matrix.mulVec_zero, ht h]
    exact B.z.onto _
  have e := product_invariant plus (B.x.gauge (!plus) s) (B.z.gauge plus t)
    (fun h => by simp [Checks.gauge, h]) (fun h => by simp [Checks.gauge, h])
  conv_lhs => rw [← e]
  rw [Matrix.mulVec_mulVec, M_mul_W, ax, az, F2.vec_add_self, F2.vec_add_self,
    ← Matrix.mulVec_mulVec]
  rfl

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
