/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Companion

/-!
# A final idle tick aligned with every physical discard

The comparison idle executes both recovery passes and the charged
waits of the release. Only the final layer replaces the output
traces by single-site identity gates.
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

variable {w : ℕ}

def lastIdle (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :=
  LevelReduction.Program.Batch.assemble (t := 1)
    (fun _ : I => PolynomialMachine.single (.idle : FieldGate p false)) (fun _ => rfl)

def keepBody (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p w : ℕ) [Fact p.Prime] :=
  (delay (cell p) I (w - 1)).seq (lastIdle I p).program

theorem keep_time (hw : 1 ≤ w) : (keepBody I p w).time = w + 1 := by
  rw [keepBody, LevelReduction.Program.seq_time, delay_time, LevelReduction.Program.Batch.time]
  omega

theorem keep_moves : Moves (keepBody I p w) 1 f.encodeWord f.encodeWord := by
  have hk : Moves (lastIdle I p).program 1 f.encodeWord f.encodeWord := by
    intro n R hn ha
    have hh := batch_moves (k := 1) (lastIdle I p) (F := fun _ => 1)
      (fun _ => by simp) (fun _ => idle_matrix.line) f.encodeWord hn ha
    simpa only [Matrix.piKron_one, Matrix.one_mul] using hh
  intro n A hn ha
  exact Moves.seq (delay_moves (w - 1) f.encodeWord) hk hn ha

def keepPart (hb : f.budget = 1) (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (idleLabel p)) (f.guardTime w) := by
  refine (f.singleBank hp hk).guard (f.single_site hp hk hb) _ (keepBody I p w).net
    (keepBody I p w).timed (keep_time hw) ?_
  intro m u he
  have h : (1 : Act Σp one one) ∈ alphabetSpace G₁ (idleLabel p) :=
    field_allowed (.idle : FieldGate p false)
  refine f.cell_carries hp hk h ?_ he
  have hr : Layout.readGate (cell p) (cell p) (1 : Act Σp one one) = 1 :=
    Layout.read_one (L := cell p)
  rw [hr, Matrix.mul_one]
  intro n A hn ha
  exact f.keep_moves (w := w) hn ha

theorem paired_bodies : PairedScript (companion p)
    (discardBody I p w).net (keepBody I p w).net := by
  have h := PairedScript.batch (u := drop p)
    (v := PolynomialMachine.single (.idle : FieldGate p false)) paired_leaf
    (t := 1) rfl rfl I
  exact h.before (delay (cell p) I (w - 1)).net

theorem paired_parts (hb : f.budget = 1) (hw : 1 ≤ w) :
    PairedScript (companion p)
      (f.releasePart hp hk hb hw).net (f.keepPart hp hk hb hw).net :=
  ((paired_bodies (w := w)).before (f.singleBank hp hk).net).before (f.singleBank hp hk).net

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
