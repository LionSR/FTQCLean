/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Labels

/-!
# Connected transfer from the complementary degree

Use a fresh uniform low-degree word. For high word h and fresh word
x, the physical interaction keeps x and exposes h − x as a raw word.
The latter lives in the high-degree code and can be decoded with
private views. No high-degree diagonal phase is used.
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

def uniformColumn (C : LinearCode κ I) : Matrix Wd Unit ℂ :=
  Matrix.of fun x _ => syndromeTarget C.toAddSubgroup x

omit [Fintype I] [DecidableEq I] in
theorem amp_nonzero [Finite I] (C : LinearCode κ I) : syndromeAmplitude C.toAddSubgroup ≠ 0 := by
  have hc : 0 < Nat.card C.toAddSubgroup := Nat.card_pos
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hc)))

def highEncoding : Matrix Wd κ ℂ :=
  Matrix.of fun x a => polynomialLabelKet f.points f.nz (2 * f.degree) a x

def subtractIntoRaw (p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p × ZMod p) where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.2 + z.1, z.1)
  left_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)

def transferDecision : Decision I κ κ :=
  fun _ r => Equiv.addRight (polynomialReadLabel f.points (2 * f.degree) r)

def transferInput : Matrix (I → κ × κ) κ ℂ :=
  couple (subtractIntoRaw p) (besideFresh f.highEncoding (uniformColumn Low))

theorem transfer_apply (r y : Wd) (a : κ) :
    rows f.transferInput r y a =
      polynomialLabelKet f.points f.nz (2 * f.degree) a (r + y) *
        syndromeTarget (Low).toAddSubgroup y := by
  rw [rows, Matrix.submatrix_apply, transferInput, couple, perm_pull]
  rfl

theorem transfer_support (r : Wd) (h : r ∉ High) : rows f.transferInput r = 0 := by
  classical
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  ext y a
  rw [transfer_apply]
  by_cases hy : y ∈ Low
  · have he : r + y ∉ High := by
      intro hm
      exact h (by simpa using (High).sub_mem hm (f.low_high hy))
    rw [f.label_entry hd, ite_eq_right (fun he' => he he'.1), zero_mul]
    rfl
  rw [syndromeTarget, ite_eq_right (show y ∉ (Low).toAddSubgroup from hy), mul_zero]
  rfl

theorem transfer_agrees {s : Finset I} (hs : s.card ≤ 2 * f.budget) {r : Wd}
    (hr : r ∈ High) {v : Wd} (hv : Agrees s r v) :
    polynomialReadLabel f.points (2 * f.degree) v = f.evalWord r := by
  have := f.room
  apply f.read_agrees (by rw [f.length]; omega) _ hr hv
  rw [f.length]
  omega

theorem transfer_reliable {s : Finset I} (hs : s.card ≤ 2 * f.budget)
    {r : Wd} (hr : r ∈ High) : Reliable s f.transferDecision r := by
  intro i _ w hw
  unfold transferDecision
  rw [f.transfer_agrees hs hr hw, f.transfer_agrees hs hr (fun _ _ => rfl)]

omit [DecidableEq I] in
theorem low_shift (y : Wd) (a : κ) :
    y - (fun _ => a) ∈ Low ↔ y ∈ Low := by
  have h := f.const_rs f.degree a
  refine ⟨fun hy => ?_, fun hy => (Low).sub_mem hy h⟩
  simpa using (Low).add_mem hy h

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
