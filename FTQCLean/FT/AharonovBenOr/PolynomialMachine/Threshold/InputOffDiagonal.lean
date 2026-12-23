/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.InputRecord

/-!
# A clean loader has only one possible input label per branch

A coherent superposition of two repeated labels cannot be loaded
as though this were a quantum encoder. The two classical labels
give disjoint records in the very last physical trace.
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

local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

variable [Nonempty I]

theorem physicalLoader_record {T : Matrix Wd Wd ℂ} (h : f.physicalLoader.act 0 T) :
    ∃ v : Wd, ∀ a : κ, v ≠ (fun _ => a) → T * freshState (fun _ : I => a) = 0 := by
  obtain ⟨T, ht, rfl⟩ := LevelReduction.Program.route_act h
  change f.writeWord.act 0 T at ht
  obtain ⟨P, B, hp, hb, rfl⟩ := LevelReduction.Program.seq_clean ht
  obtain ⟨v, hv⟩ := clean_erase (J := Unit) hb
  refine ⟨v, ?_⟩
  intro a ha
  have hm : Moves (writeBatch I p).program 1
      (besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC))
      (besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a))) := by
    rw [← f.transfer_repetition]
    exact writeBatch_moves _
  obtain ⟨c, hc⟩ := Moves.line (Moves.seq (Source.live C₁ (verified_source ZeroC) _) hm) hp
  change B * P * freshState (fun _ : I => a) = 0
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, hv, erased_word _ ha, smul_zero]

theorem loader_cross {T : Matrix Wd Wd ℂ} (h : f.physicalLoader.act 0 T)
    {a b : κ} (hab : a ≠ b) :
    T * (freshState (fun _ : I => a) * (freshState (fun _ : I => b))ᴴ) * Tᴴ = 0 := by
  obtain ⟨v, hv⟩ := f.physicalLoader_record h
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ Tᴴ, ← Matrix.conjTranspose_mul]
  by_cases ha : v = fun _ => a
  · have hb : v ≠ fun _ => b := by
      intro he
      exact hab (congrFun (ha.symm.trans he) (Classical.choice ‹Nonempty I›))
    rw [hv b hb, Matrix.conjTranspose_zero, Matrix.mul_zero]
  rw [hv a ha, Matrix.zero_mul]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
