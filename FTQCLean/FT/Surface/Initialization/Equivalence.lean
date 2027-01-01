/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Eigen

/-!
# Residuals modulo the stabilizers of the requested state

Equality of the responses computed by the two decoders suffices.
The extra logical generator of each prepared stabilizer state
absorbs changes of gauge on the initially random side.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] (B : Patch P X Z) (plus : Bool)

theorem free (x z : P → F2) (sx : B.G.HZ *ᵥ x = 0) (sz : B.G.HX *ᵥ z = 0)
    (hx : (!plus) = true → x = 0) (hz : plus = true → z = 0) :
    W x z *ᵥ B.goal plus = B.goal plus := by
  have eq : B.G.proj * W x z = W x z * B.G.proj := by
    rw [Code.proj, M_mul_W, sx, sz, zero_add, zero_add]
  rw [goal_raw, Relay.Strip.unitKet, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← eq,
    ← Matrix.mulVec_mulVec, raw_invariant plus x z hx hz]

theorem fixes (x z : P → F2)
    (hx : B.x.state (!plus) x = 0) (hz : B.z.state plus z = 0) :
    W x z *ᵥ B.goal plus = B.goal plus := by
  have sx : B.G.HZ *ᵥ x = 0 := by rw [← B.dataX]; exact congrArg Prod.fst hx
  have sz : B.G.HX *ᵥ z = 0 := by rw [← B.dataZ]; exact congrArg Prod.fst hz
  have mem : B.G.proj *ᵥ B.goal plus = B.goal plus := by
    rw [goal_raw, Relay.Strip.unitKet, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      B.G.toCode.proj_mul_proj]
  rw [W, ← Matrix.mulVec_mulVec]
  cases plus
  · have f := B.free false 0 z (Matrix.mulVec_zero _) sz (by simp) (by simp)
    rw [W, shift_zero', Matrix.one_mul] at f
    rw [f]
    have l : B.G.zL ⬝ᵥ x = 0 := by rw [← B.lineX]; exact congrArg Prod.snd hx
    obtain ⟨g, e⟩ := B.G.toCode.stabX _ sx l
    rw [← e, ← mem, Matrix.mulVec_mulVec, B.G.toCode.shift_stab_mul_proj]
  · have f := B.free true x 0 sx (Matrix.mulVec_zero _) (by simp) (by simp)
    rw [W, zph_zero, Matrix.mul_one] at f
    have l : B.G.xL ⬝ᵥ z = 0 := by rw [← B.lineZ]; exact congrArg Prod.snd hz
    obtain ⟨g, e⟩ := B.G.toCode.stabZ _ sz l
    have fz : zph z *ᵥ B.goal true = B.goal true := by
      rw [← e, ← mem, Matrix.mulVec_mulVec, B.G.toCode.zph_stab_mul_proj]
    rw [fz, f]

theorem equivalent (a b : Mask P)
    (hx : B.x.state (!plus) a.1 = B.x.state (!plus) b.1)
    (hz : B.z.state plus a.2 = B.z.state plus b.2) :
    ∃ c : ℂ, pa a *ᵥ B.goal plus = c • pa b *ᵥ B.goal plus := by
  have self (w : (Z → F2) × F2) : w + w = 0 :=
    Prod.ext (F2.vec_add_self _) (CharTwo.add_self_eq_zero _)
  have f : pa (a + b) *ᵥ B.goal plus = B.goal plus := by
    apply B.fixes
    · rw [Prod.fst_add, map_add, hx, self]
    rw [Prod.snd_add, map_add, hz]
    exact Prod.ext (F2.vec_add_self _) (CharTwo.add_self_eq_zero _)
  obtain ⟨c, e⟩ := Bell.pa_split b (a + b)
  have t : b + (a + b) = a := by
    rw [add_left_comm, show b + b = 0 from Prod.ext (F2.vec_add_self _) (F2.vec_add_self _),
      add_zero]
  rw [t] at e
  exact ⟨c, by rw [e, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, f]⟩

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
