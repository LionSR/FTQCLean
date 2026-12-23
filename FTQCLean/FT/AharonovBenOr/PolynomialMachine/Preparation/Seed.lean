/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Projection
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Rotation

/-!
# Unverified preparation with explicit blanks and discard

Every clean branch is proportional to a uniform classical code state.
A marked preparation may initially corrupt its entire block. The
factory validation must handle such a vector separately.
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

theorem insert_apply [Fintype X] [DecidableEq X] [DecidableEq Y]
    (U : Matrix X J ℂ) (y : Y) (z : X × Y) (j : J) :
    (columnsOf (fun x : X => (x, y)) * U) z j = if z.2 = y then U z.1 j else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : z.2 = y <;> simp [columnsOf, Prod.ext_iff, h]

theorem split_record (C : LinearCode κ I) (y : Wd) :
    ∃ c : ℂ, selectRow Wd y * (forwardMatrix (projectSwap C) *
      (columnsOf (fun x : Wd => (x, (0 : Wd))) * ambient I p)) = c • uniformColumn C := by
  classical
  let u := ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I
  refine ⟨if projectCode C y = 0 then u / syndromeAmplitude C.toAddSubgroup else 0, ?_⟩
  ext x j
  rw [selection_mul, pre_map, insert_apply, Matrix.smul_apply,
    uniformColumn, Matrix.of_apply, syndromeTarget, smul_eq_mul]
  simp only [project_zero]
  change (if x ∈ C ∧ projectCode C y = 0 then u else 0) = _
  by_cases h : x ∈ C
  · rw [ite_eq_left (show x ∈ C.toAddSubgroup from h)]
    by_cases hy : projectCode C y = 0
    · rw [ite_eq_left ⟨h, hy⟩, ite_eq_left hy, div_mul_cancel₀ _ (amp_nonzero _)]
    rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, zero_mul]
  rw [ite_eq_right (show x ∉ C.toAddSubgroup from h), ite_eq_right (fun hv => h hv.1), mul_zero]

variable [Nonempty I]

def flatWord (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :=
  (load ((cell p).many I)).seq (spin (fun _ : I => (1 : (ZMod p)ˣ)))

theorem spin_exact (w : I → κˣ) : (spin w).Exact (weightedFourierCircuit p w).op := by
  rw [← fourier_tensor]
  exact (Program.Batch.assemble (t := 1) (fun i => fourier (w i)) (fun _ => rfl)).exact_all
    (fun i => fourier_matrix _)

theorem flat_exact : (flatWord I p).Exact (ambient I p) := by
  intro T ht
  rw [((load_exact _).seq (spin_exact _)) T ht]
  ext x y
  change ((weightedFourierCircuit p (fun _ : I => 1)).op *
    columnsOf (fun _ : Unit => (0 : Wd))) x y = _
  rw [post_map, weightedFourierCircuit_op]
  simp [ambient]

def seed (C : LinearCode κ I) : Program G₁ ∅ₚ Letters :=
  let L := (cell p).many I
  (((flatWord I p).seq (allocate L L)).seq
    (reversible (L.pair L) (projectSwap C))).seq (release L L)

theorem seed_clean (C : LinearCode κ I) : (seed C).Line (uniformColumn C) := by
  intro T ht
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨y, rfl⟩ := release_matrix _ _ hb
  obtain ⟨z, rfl⟩ := (flat_exact.line.seq (allocate_matrix _ _).line |>.seq
    (reversible_line _ (projectSwap C))) _ ha
  obtain ⟨c, hc⟩ := split_record C y
  refine ⟨z * c, ?_⟩
  rw [Matrix.mul_smul, ← smul_smul, ← hc]
  rfl

end

end FTQCLean.AharonovBenOr.PolynomialMachine
