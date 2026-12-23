/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Verified
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Resolved

/-!
# A raw syndrome and a physical correction decision

The target is a verified uniform superposition on the classical code.
Every output applies its own scalar field shift. For a legal syndrome
the decisions recover the exact error off any disturbed columns, even
if different lanes read different letters there.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

open RecoveryFaultSets

variable (C : LinearCode (ZMod p) I)

def sumIntoRaw (p : ℕ) : Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (z.1, z.1 + z.2)
  invFun z := (z.1, z.2 - z.1)
  left_inv z := Prod.ext rfl (add_sub_cancel_left _ _)
  right_inv z := Prod.ext rfl (by dsimp; abel)

def correctionDecision : Decision I κ κ :=
  fun i r => Equiv.addRight (-correctionLeader C r i)

def checkInput (U : Matrix Wd J ℂ) : Matrix (I → κ × κ) J ℂ :=
  couple (sumIntoRaw p) (besideFresh U (uniformColumn C))

theorem check_entry (U : Matrix Wd J ℂ) (r x : Wd) (j : J) :
    rows (checkInput C U) r x j = U x j * syndromeTarget C.toAddSubgroup (r - x) := by
  rw [rows, Matrix.submatrix_apply, checkInput, couple, perm_pull]
  rfl

theorem decision_entry (V : Matrix Wd J ℂ) (r x : Wd) (j : J) :
    (decided (correctionDecision C) r * V) x j =
      V (x + correctionLeader C r) j := by
  rw [decided, perm_pull]
  have he : (fun i => (correctionDecision C i r).symm (x i)) =
      x + correctionLeader C r := by
    funext i
    exact (Equiv.addRight _).symm_apply_eq.mpr (add_neg_cancel_right _ _).symm
  rw [he]

variable {C} {k : ℕ}
    (hd : ((2 * (2 * k) + 1 : ℕ) : ℕ∞) ≤ ClassicalCode.minDist (C : Set (I → ZMod p)))

include hd in
omit [DecidableEq I] in
theorem correction_agrees {s : Finset I} (hk : s.card ≤ k) {e r w : Wd}
    (he : hammingNorm e ≤ k) (hr : r - e ∈ C) (hw : Agrees s r w) :
    correctionLeader C w = e + (w - r) := by
  classical
  have ht : wordSupport (w - r) ⊆ s := by
    intro i hi
    by_contra h
    apply (mem_wordSupport _ _).mp hi
    exact sub_eq_zero.mpr (hw i h).symm
  have hl : hammingNorm (e + (w - r)) ≤ 2 * k := by
    rw [hammingNorm_eq_support_card, two_mul]
    exact (card_le_card (wordSupport_add _ _)).trans ((card_union_le _ _).trans
      (Nat.add_le_add he ((card_le_card ht).trans hk)))
  apply correctionLeader_eq_error
  · rwa [show w - (e + (w - r)) = r - e by abel]
  exact le_trans (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 1) hd

include hd in
omit [DecidableEq I] in
theorem decision_reliable {s : Finset I} (hk : s.card ≤ k) {e r : Wd}
    (he : hammingNorm e ≤ k) (hr : r - e ∈ C) :
    Reliable s (correctionDecision C) r := by
  have hr' := correction_agrees hd hk he hr (show Agrees s r r from fun _ _ => rfl)
  rw [sub_self, add_zero] at hr'
  intro i hi w hw
  unfold correctionDecision
  rw [correction_agrees hd hk he hr hw, hr', Pi.add_apply, Pi.sub_apply, hw i hi,
    sub_self, add_zero]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
