/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.ReadRecord
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.NativePolynomialReadMargin
import FTQCLean.FT.AharonovBenOr.Network.Read.Room

/-!
# Terminal decoding from the native polynomial block

Each private lane adds the Reed–Solomon label to its own fresh
target. The charge for a bad copy can affect all private records.
The additional unit of readout distance makes those records safe.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk


def readDecision : Decision I κ κ :=
  fun _ v => Equiv.addRight (f.reportWord v)

def physicalDecoder : LevelReduction.Program G₁ (Wₚ I) (Wₚ I) :=
  readProgram f.readDecision

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem adjacent_agrees {x y : I → ZMod p} {s : Finset I}
    (hs : s.card ≤ 1) (h : Agrees s x y) :
    ∃ i : I, ∀ j : I, j ≠ i → x j = y j := by
  rcases s.eq_empty_or_nonempty with h0 | h0
  · exact ⟨Classical.choice ‹Nonempty I›, fun j _ => h j (by simp [h0])⟩
  obtain ⟨i, hi⟩ := h0
  exact ⟨i, fun j hj => h j (fun hj' => hj (card_le_one.mp hs j hj' i hi))⟩

theorem physicalDecoder_restores : LevelReduction.Reader.Restores Pc 1 f.physicalDecoder.net := by
  intro n hn T ht E he x a hx
  have ht' : f.physicalDecoder.act n T := ⟨_, ht, rfl⟩
  rw [Matrix.mul_apply] at hx
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨s, hs, hd⟩ := local_records ht' (left_ne_zero_of_mul hy)
  refine ⟨s, hs, ?_⟩
  intro i hi
  obtain ⟨w, hw, hw'⟩ := hd i hi
  have ha : f.reportWord w = a := f.sector_extra hk he y a w
    (adjacent_agrees (I := I) (hs.trans hn) hw) (right_ne_zero_of_mul hy)
  change x i = 0 + f.reportWord w at hw'
  exact hw'.trans ((zero_add _).trans ha)

def readSlots (m : ℕ) := LevelReduction.Reader.slots f.physicalDecoder.net m

def actualReader (m : ℕ) : LevelReduction.Reader G₁ Γi (f.readSlots m) :=
  LevelReduction.Reader.install f.physicalDecoder.net m f.physicalDecoder.timed (0 : κ)

theorem actualReader_correct (m : ℕ) : (f.actualReader m).Correct Pc 1 := by
  apply LevelReduction.Reader.install_correct _ _ _ _ (f.physicalDecoder_restores hp hk)
  change 2 * 1 < Fintype.card I
  have h := f.length
  omega

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
