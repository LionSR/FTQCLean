/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Dit
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.ResetFourier

/-!
# A clean dit pass on an arbitrary input block

The actual instrument resolves a raw word. Its selected leader is
in that word's coset even beyond the unique correction radius.
Consequently every surviving column is supported on the target
code and translations along a subcode are preserved.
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

open NativeReset

variable [Nonempty I] (C : LinearCode (ZMod p) I)

theorem dit_resolved {A} (h : (ditPass C).act 0 A) (U : Matrix Wd J ℂ) :
    ∃ (r : Wd) (z : ℂ),
      A * U = z • (decided (correctionDecision C) r * rows (checkInput C U) r) := by
  obtain ⟨B, D, hb, hd, rfl⟩ := Program.seq_clean h
  obtain ⟨a, ha⟩ := Moves.line
    (Moves.seq (Source.live (cell p) (verified_source C) U)
      (apply_moves ((cell p).pair (cell p)) (sumIntoRaw p) _)) hb
  obtain ⟨r, b, he⟩ := feed_resolved (cell p) (cell p) (correctionDecision C) hd (checkInput C U)
  change B * U = a • checkInput C U at ha
  exact ⟨r, a * b, by rw [Matrix.mul_assoc, ha, Matrix.mul_smul, he, smul_smul]⟩

open Classical in
theorem dit_slice {A} (h : (ditPass C).act 0 A) (v : Wd → ℂ) :
    ∃ (e : Wd) (c : ℂ), ∀ x, (A *ᵥ v) x = if x ∈ C then c * v (x + e) else 0 := by
  classical
  let U : Matrix Wd Unit ℂ := Matrix.of fun x _ => v x
  obtain ⟨r, z, hr⟩ := dit_resolved C h U
  refine ⟨correctionLeader C r, z * syndromeAmplitude C.toAddSubgroup, ?_⟩
  intro x
  change (A * U) x () = _
  rw [hr, Matrix.smul_apply, smul_eq_mul, decision_entry, check_entry]
  have hraw := correctionLeader_same_coset C r
  have he : r - (x + correctionLeader C r) ∈ C.toAddSubgroup ↔ x ∈ C := by
    change r - (x + correctionLeader C r) ∈ C ↔ x ∈ C
    rw [show r - (x + correctionLeader C r) = (r - correctionLeader C r) - x by abel]
    exact ⟨fun h => by simpa using C.sub_mem hraw h, C.sub_mem hraw⟩
  by_cases hx : x ∈ C
  · rw [syndromeTarget, ite_eq_left (he.mpr hx), ite_eq_left hx, mul_comm (U _ _),
      ← mul_assoc]
    rfl
  rw [syndromeTarget, ite_eq_right (mt he.mp hx), mul_zero, mul_zero, ite_eq_right hx]

theorem dit_inside {A} (h : (ditPass C).act 0 A) (v : Wd → ℂ) : Inside C (A *ᵥ v) := by
  obtain ⟨e, c, he⟩ := dit_slice C h v
  intro x hx
  by_contra h
  exact hx ((he x).trans (ite_eq_right h))

theorem dit_preserves {A} (h : (ditPass C).act 0 A) {B : LinearCode κ I}
    (hb : B ≤ C) {v : Wd → ℂ} (hv : Invariant B v) : Invariant B (A *ᵥ v) := by
  classical
  obtain ⟨e, c, he⟩ := dit_slice C h v
  intro x t ht
  rw [he, he, show x + t + e = (x + e) + t by abel, hv _ _ ht]
  exact ite_congr (propext (C.toAddSubgroup.add_mem_cancel_right
    (show t ∈ C.toAddSubgroup from hb ht))) (fun _ => rfl) (fun _ => rfl)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
