/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Readout
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Transfer

/-!
# Why taking a vote on the original code block fails

The affine polynomial X plus one has nonzero amplitude at label
one. Its evaluations are all distinct, so a vote with zero fallback
returns zero even on this fault-free record.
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

theorem no_repetition (x : Wd) (hx : Function.Injective x)
    (hI : 2 ≤ Fintype.card I) :
    LevelReduction.Reader.voteRow (Q := fieldPorts p) (positionsOf I) (0 : κ) x = (0 : κ) := by
  let e := Fintype.equivFin I
  let y := x ∘ e.symm
  have hh (a : κ) : Word.score y a ≤ 1 := by
    rw [Word.score, tally_eq_filter_card, card_le_one]
    intro i hi j hj
    apply e.symm.injective
    apply hx
    exact (of_decide_eq_true (mem_filter.mp hi).2).trans
      (of_decide_eq_true (mem_filter.mp hj).2).symm
  change Word.majorityRow univ.toList (0 : κ) y = 0
  have he : univ.toList.find? (fun a => decide (Fintype.card I < 2 * Word.score y a)) = none := by
    refine List.find?_eq_none.mpr ?_
    intro a _
    exact fun h => (not_lt_of_ge ((Nat.mul_le_mul_left 2 (hh a)).trans hI))
      (of_decide_eq_true h)
  rw [Word.majorityRow, he]
  rfl

theorem raw_vote_fails (hp : 0 < f.degree) :
    ∃ x : Wd, f.encodeWord x 1 ≠ 0 ∧ f.reportWord x = 1 ∧
      LevelReduction.Reader.voteRow (Q := fieldPorts p) (positionsOf I) (0 : κ) x ≠
        f.reportWord x := by
  let x : Wd := fun i => f.points i + 1
  have hx : Function.Injective x := fun _ _ h => f.inj (add_right_cancel h)
  have hh : x - (fun _ => (1 : κ)) ∈ zeroLabelCode f.points f.nz f.degree := by
    refine (mem_zeroLabelCode _ _).mpr ⟨Polynomial.X, ?_, by simp, fun i => ?_⟩
    · rw [Polynomial.natDegree_X]
      exact hp
    simp [x]
  have hn : f.encodeWord x 1 ≠ 0 := by
    have hc : x - (fun _ => (1 : κ)) ∈ (zeroLabelCode f.points f.nz f.degree).toAddSubgroup := hh
    rw [encodeWord, Matrix.of_apply, polynomialLabelKet, syndromeTarget, ite_eq_left hc]
    exact amp_nonzero _
  have he := f.sector_support (f.encoder_mem _) x 1 hn
  refine ⟨x, hn, he, ?_⟩
  rw [he, no_repetition x hx (by have := f.length; omega)]
  exact (zero_ne_one : (0 : κ) ≠ 1)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
