/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Banks
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Protect
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Blank

/-!
# Numbered recipes for the three single-word symbols

Initialization has an empty input and fills all the recovery time
with explicit memory locations. Fourier and discard start with two
passes. Discard still traces out every letter.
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

def factoryTime := (verified (zeroLabelCode f.points f.nz f.degree)).time

def loadedPart (hw : f.factoryTime ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.blank)) (f.guardTime w) := by
  let C := zeroLabelCode f.points f.nz f.degree
  let P := verified C
  let n := f.guardTime w - P.time - 1
  have hn : P.time + (n + 1) = f.guardTime w := by
    change P.time ≤ w at hw
    unfold n guardTime
    omega
  let D := P.seq (delay (cell p) I n)
  have hd : (liftSource D).time = f.guardTime w := by
    unfold D
    rw [lift_time, LevelReduction.Program.seq_time, delay_time]
    exact hn
  refine TimedPart.fresh ⟨fun x => Empty.elim x⟩ _ (liftSource D).net
    (liftSource D).timed hd ?_
  intro m u he
  exact f.blank_carries hp hk (Source.pad _ (verified_source C) n) he

def rotationPart (hb : f.budget = 1) (a : κˣ) (hw : (f.physicalFourier a).time ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr (Extra.fourier a))) (f.guardTime w) := by
  have hv : rotation a ∈ alphabetSpace G₁ (Sum.inr (Extra.fourier a)) :=
    Submodule.subset_span (s := Set.range (KrausFamily.single (rotation a)).op) ⟨(), rfl⟩
  refine protectedPart (L := cell p) (M := cell p) (f.singleBank hp hk)
    (f.single_site hp hk hb) _ hv _ hw ?_
  change Moves _ _ ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) * _)
  rw [cell_encoded]
  exact f.physical_fourier_moves hk a

def discardBody (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p w : ℕ)
    [Fact p.Prime] :
    LevelReduction.Program (polynomialAlphabet p) ((cell p).many I) ((vacuum p).many I) :=
  (delay (cell p) I (w - 1)).seq
    (LevelReduction.Program.Batch.assemble (t := 1) (fun _ : I => drop p)
      (fun _ => rfl)).program

theorem discard_time (hw : 1 ≤ w) : (discardBody I p w).time = w + 1 := by
  rw [discardBody, LevelReduction.Program.seq_time, delay_time, LevelReduction.Program.Batch.time]
  omega

def releasePart (hb : f.budget = 1) (hw : 1 ≤ w) :
    TimedPart G₁ Pc (alphabetSpace G₁ (Sum.inr Extra.discard)) (f.guardTime w) :=
  (f.singleBank hp hk).guard (f.single_site hp hk hb) _ (discardBody I p w).net
    (discardBody I p w).timed (discard_time hw)
    fun _ _ _ _ _ _ _ _ => traceWord_sent _ _

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
