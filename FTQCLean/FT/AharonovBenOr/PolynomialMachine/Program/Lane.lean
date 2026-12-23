/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Exchange

/-!
# Parallel private arithmetic and release

The longest private arithmetic program fixes the duration. Shorter
programs pay explicit waits before releasing the original raw letter
and their row of copied letters.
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

def moveData (f : Decision I X Y) (i : I) : Equiv.Perm (X × Bundle I Y) where
  toFun z := (f i z.2.2 z.1, z.2)
  invFun z := ((f i z.2.2).symm z.1, z.2)
  left_inv _ := Prod.ext (Equiv.symm_apply_apply _ _) rfl
  right_inv _ := Prod.ext (Equiv.apply_symm_apply _ _) rfl

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I] [Nonempty I]
  (f : Decision I X Y)

def applyPrivate (i : I) : Program G₁ (privateLayout L M I) (privateLayout L M I) :=
  reversible _ (moveData f i)

def duration : ℕ := Finset.univ.sup fun i => (applyPrivate L M f i).time

def decisionLane (i : I) : Program G₁ (privateLayout L M I) L :=
  (extraWait (applyPrivate L M f i)
    (duration L M f - (applyPrivate L M f i).time)).seq (release L (copies M I))

omit [Nonempty I] in
theorem decision_time (i : I) : (decisionLane L M f i).time = duration L M f + 1 := by
  have he : (applyPrivate L M f i).time ≤ duration L M f :=
    le_sup (s := univ) (f := fun j => (applyPrivate L M f j).time) (mem_univ i)
  rw [decisionLane, Program.seq_time, wait_time, release_time]
  omega

variable [DecidableEq X] [DecidableEq Y]

omit [Nonempty I] [DecidableEq Y] in
theorem decision_clean (i : I) {T : Matrix X (X × Bundle I Y) ℂ}
    (h : (decisionLane L M f i).act 0 T) (t : Bundle I Y) :
    ∃ c : ℂ, atLane T t = c • forwardMatrix (f i t.2) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  let := M.unpack.symm.decidableEq
  obtain ⟨A, B, ha, hb, rfl⟩ := Program.seq_clean h
  obtain ⟨c, rfl⟩ := wait_line (applyPrivate L M f i)
    (reversible_line _ (moveData f i)) _ A ha
  obtain ⟨y, rfl⟩ := release_matrix _ _ hb
  refine ⟨if y = t then c else 0, ?_⟩
  ext x z
  rw [atLane, Matrix.submatrix_apply, Matrix.mul_smul, Matrix.smul_apply, post_perm,
    Matrix.smul_apply, fwd]
  change c * (if x = f i t.2 z ∧ y = t then (1 : ℂ) else 0) = _
  by_cases hy : y = t <;> simp [hy]

theorem copy_clean {T : Matrix (X × Bundle I Y) (X × Y) ℂ}
    (h : (forkColumn L M I).act 0 T) (t : Bundle I Y) (v : Y) :
    ∃ c : ℂ, atCopy T t v = c • (1 : Matrix X X ℂ) ∧ (t ≠ identical I v → c = 0) := by
  obtain ⟨c, rfl⟩ := fork_line L M I T h
  refine ⟨if t = identical I v then c else 0, ?_, fun hn => ite_eq_right hn⟩
  ext x z
  by_cases ht : t = identical I v <;>
    simp [atCopy, columnsOf, Matrix.one_apply, ht]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
