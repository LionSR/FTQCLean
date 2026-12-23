/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.HalfInputNormalization

/-! Regression checks for complete physical recovery instruments. -/

open Matrix QuantumCircuit
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr
namespace RecoveryFaultSets

open AddressedFaultSupport JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations RecoveryLaneFault

local notation "I" => Fin 1
local notation "W" => Word I 3
local notation "In" => Input I 3
local notation "Out" => Output I 3
local notation "Env" => OtherPorts I 3
local notation "Raw" => JointExtractionFault.Raw I 3

noncomputable local instance envFinite : Fintype Env := inferInstance

-- Two stochastic labels with different weights. The underlying operators
-- can be any native unitaries, not just supported on a good coset.
private noncomputable def split {A : Type} [DecidableEq A]
    (U V : Matrix A A ℂ) (k : Bool) : Matrix A A ℂ :=
  if k then (3 / 5 : ℂ) • U else (4 / 5 : ℂ) • V

private theorem split_complete {A : Type} [Fintype A] [DecidableEq A]
    (U V : Matrix A A ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    (∑ k, (split U V k)ᴴ * split U V k) = 1 := by
  rw [Fintype.sum_bool]
  simp only [split, Bool.false_eq_true, ite_false, ite_true, Matrix.conjTranspose_smul,
    star_div₀, star_ofNat, Matrix.smul_mul, Matrix.mul_smul, hU, hV, smul_smul, ← add_smul]
  have hc : (3 / 5 : ℂ) * (3 / 5) + (4 / 5) * (4 / 5) = 1 := by norm_num
  rw [hc, one_smul]

example (C : LinearCode (ZMod 3) I) (b : W)
    (U V : Matrix In In ℂ) (X Y : Matrix Out Out ℂ)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1)
    (v w : Bool × W → ℂ) :
    (∑ kl : Bool × Bool, slicePair (runHalfInput C b (split U V kl.1) (split X Y kl.2) v)
      (runHalfInput C b (split U V kl.1) (split X Y kl.2) w) false true) =
      slicePair v w false true :=
  runHalfInput_kraus_slicePair C b _ _ (split_complete U V hU hV)
    (split_complete X Y hX hY) v w false true

example (v w : (Bool × Env) × Out → ℂ) :
    (∑ rs : Raw × Raw, jointPair (selectBothFinal rs.1 rs.2 v)
      (selectBothFinal rs.1 rs.2 w)) = jointPair v w :=
  selectBothFinal_jointPair_sum v w

example (v w : (Bool × Env) × Out → ℂ)
    (r s : Bool × Env) (h : earlierRaw r.2 ≠ earlierRaw s.2) :
    (∑ rs : Raw × Raw, slicePair (selectBothFinal rs.1 rs.2 v)
      (selectBothFinal rs.1 rs.2 w) r s) = 0 := by
  rw [selectBothFinal_slicePair_dephase, ite_eq_right h]

end RecoveryFaultSets
end FTQCLean.AharonovBenOr
