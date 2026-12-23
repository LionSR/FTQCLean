/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Threshold.Keep
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.RecipeNames

/-!
# A recursively aligned polynomial library

The computation code is unchanged. The idle ends with a bank of
identity gates, one per corresponding trace. Those gates reuse the
same slot names in the two alternative recipes for a vertex.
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

open Classical in
def synchronizedPart (g : (polynomialAlphabet p).Symbol) :
    TimedPart G₁ Pc (alphabetSpace G₁ g) f.machineTime :=
  if h : g = idleLabel p then h.symm ▸ f.keepPart hp hk hb f.field_fits
  else f.machinePart hp hk hb g

def jointScripts : ScriptBook G₁ Γi f.machineTime :=
  TimedPart.collect (f.synchronizedPart hp hk hb)

local notation "D" => jointScripts f hp hk hb

theorem distinct_labels : traceLabel p ≠ idleLabel p := by
  intro h
  cases h

theorem paired_code : PairedScript (companion p)
    ((D).code (traceLabel p)) ((D).code (idleLabel p)) := by
  change PairedScript _ (f.synchronizedPart hp hk hb (traceLabel p)).net
    (f.synchronizedPart hp hk hb (idleLabel p)).net
  rw [synchronizedPart, dite_eq_right distinct_labels, synchronizedPart, dite_eq_left rfl]
  exact f.paired_parts hp hk hb f.field_fits

theorem synchronized_names :
    ∃ n : ∀ g, (D).Naming g, ((D).named n).Aligned (companion p) := by
  classical
  let D₀ := D
  obtain ⟨d, hd, he⟩ := (f.paired_code hp hk hb).matchNames (D₀.first (traceLabel p)).loc
  let nf : D₀.Naming (idleLabel p) := ⟨d,
    (congrArg List.Nodup hd).mp (D₀.first (traceLabel p)).once⟩
  let n := Function.update D₀.first (idleLabel p) nf
  refine ⟨n, ?_⟩
  intro g e i o hs
  change ReleasePair p g e i o at hs
  cases hs
  change Shadow (companion p) _ _ (Script.name _ (n (traceLabel p)).loc)
    (Script.name _ (n (idleLabel p)).loc)
  have ha : n (traceLabel p) = D₀.first (traceLabel p) :=
    Function.update_of_ne distinct_labels _ _
  have hb' : n (idleLabel p) = nf := Function.update_self _ _ _
  rw [ha, hb']
  exact he (gridLift (positionsOf I) emptyView)

def jointRecipes := (D).named (f.synchronized_names hp hk hb).choose

local notation "B₁" => jointRecipes f hp hk hb

theorem aligned : (B₁).Aligned (companion p) := (f.synchronized_names hp hk hb).choose_spec

theorem joint_schedule : (B₁).Schedule f.machineTime (D).capacity :=
  (D).named_schedule _ polynomial_used

theorem joint_procedures : Procedures (B₁) Pc :=
  (D).named_procedures _ fun g => (f.synchronizedPart hp hk hb g).checks

theorem joint_rule : (B₁).LocalRule f.nativeBoundary 1 :=
  (f.joint_procedures hp hk hb).local_rule (f.joint_schedule hp hk hb)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
