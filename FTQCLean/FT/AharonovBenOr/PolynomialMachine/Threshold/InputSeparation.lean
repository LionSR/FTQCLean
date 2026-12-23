/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.InputOffDiagonal
import FTQCLean.FT.AharonovBenOr.Network.Channel.Pure

/-!
# The supplied external register is a classical input

The negative control uses the entire noiseless loader channel,
including all branches of its verified factory. The procedure
destroys the off-diagonal matrix units between distinct repeated
words. An isometric quantum encoder would preserve them.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

private theorem forget_unit {Q A B : Ports} {G : Alphabet Q} (u : Script G A B) :
    u.forget = u := by
  induction u <;> simp_all only [Net.forget, Net.index]

private theorem ideal_branch {Q A B : Ports} {G : Alphabet Q} (u : Script G A B)
    (i : u.ideal.Index) : Branch u 0 (u.ideal.op i) := by
  have he := u.run_branch (fun _ => false) (G.intact Unit) i
  rw [forget_unit, Net.fired_false] at he
  exact he

variable [Nonempty I]

theorem loader_dephases {a b : κ} (hab : a ≠ b) :
    f.physicalLoader.net.ideal.map
      (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) = 0 := by
  let F : KrausFamily Wd Wd := f.physicalLoader.net.ideal
  suffices F.map (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) = 0 from this
  rw [KrausFamily.map_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact f.loader_cross ⟨_, ideal_branch f.physicalLoader.net i, rfl⟩ hab

omit [Nonempty I] [DecidableEq I] in
theorem encoded_cross_ne (a b : κ) : (0 : Matrix Wd Wd ℂ) ≠
    f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ := by
  classical
  intro he
  have ht := congrArg (fun M : Matrix Wd Wd ℂ => f.encodeWordᴴ * M * f.encodeWord) he
  change f.encodeWordᴴ * 0 * f.encodeWord =
    f.encodeWordᴴ * (f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ) *
      f.encodeWord at ht
  rw [Matrix.mul_zero, Matrix.zero_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    f.encodeWord_gram, Matrix.one_mul, Matrix.mul_assoc, f.encodeWord_gram,
    Matrix.mul_one] at ht
  have hv := congrArg (fun M : Matrix κ κ ℂ => M a b) ht
  simp [Matrix.mul_apply, freshState] at hv

theorem loader_not_quantum {a b : κ} (hab : a ≠ b) :
    f.physicalLoader.net.ideal.map
      (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) ≠
      f.encodeWord * (freshState a * (freshState b)ᴴ) * f.encodeWordᴴ := by
  rw [f.loader_dephases hab]
  exact f.encoded_cross_ne _ _

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
