/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Reversible

/-!
# Computing a linear phase on a scratch digit

A permutation moves a marked state to a nonzero digit, a native
phase acts and the inverse permutation clears the scratch. Only
the restrictions to the initial scratch slice enter the proof.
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

variable [DecidableEq X] [DecidableEq Y]

theorem conjugate_diagonal [Fintype X] [Fintype Y] (e : Equiv.Perm (X × Y)) (g : Y → ℂ) :
    forwardMatrix e.symm *
        ((1 : Matrix X X ℂ) ⊗ₖ diagonal g * forwardMatrix e) =
      diagonal fun i => g (e i).2 := by
  ext x y
  rw [pre_map, Equiv.symm_symm, post_perm, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · simp [h]
  have hn : ¬ ((e x).1 = (e y).1 ∧ (e x).2 = (e y).2) :=
    fun he => h (e.injective (Prod.ext he.1 he.2))
  split_ifs <;> simp_all

variable {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  [Occupied L] [Occupied M]

theorem scratch_diagonal {U : Program G₁ (L.pair M) (L.pair M)}
    {g : X × Y → ℂ} (h : U.Line (diagonal g)) :
    (scratch U).Line (diagonal fun x => g (x, origin M)) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  intro T ht
  obtain ⟨A, B, he, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨w, rfl⟩ := ((allocate_matrix L M).line.seq h) A he
  obtain ⟨y, rfl⟩ := release_matrix L M hb
  rw [Matrix.mul_smul, ← Matrix.mul_assoc]
  refine ⟨w * if y = origin M then 1 else 0, ?_⟩
  ext z x
  rw [Matrix.smul_apply, post_map, Matrix.mul_diagonal, Matrix.smul_apply,
    Matrix.diagonal_apply]
  simp only [selectRow, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> simp_all

def digitPhase (b : κ) : κ → ℂ := fun t => QuditPauli.phaseChar p (b * t)

theorem native_phase (b : κ) : (single (.phase b)).Exact (diagonal (digitPhase b)) := by
  intro T ht
  rw [single_matrix _ _ ht]
  ext x y
  change (if (cell p).unpack.symm x = (cell p).unpack.symm y
      then digitPhase b x else 0) = _
  rw [Matrix.diagonal_apply]
  simp only [Equiv.apply_eq_iff_eq]

variable (L)

def selectPhase (e : Equiv.Perm (X × κ)) (b : κ) : Program G₁ L L :=
  let V := L.pair (cell p)
  scratch (((reversible V e).seq
    ((hold L).par (single (.phase b)) (hold_time L))).seq (reversible V e.symm))

theorem select_phase_line (e : Equiv.Perm (X × κ)) (b : κ) :
    (selectPhase L e b).Line
      (diagonal fun x => digitPhase b (e (x, 0)).2) := by
  let := Fintype.ofEquiv _ L.unpack
  have hp := ((hold_exact L).par (native_phase b) (hold_time L)).line
  have hr := ((reversible_line (L.pair (cell p)) e).seq hp).seq
    (reversible_line _ e.symm)
  rw [conjugate_diagonal] at hr
  exact scratch_diagonal hr

end

end FTQCLean.AharonovBenOr.PolynomialMachine
