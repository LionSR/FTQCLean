/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.WriteInput
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Reset

/-!
# A verified zero block, transversal SUM and paid discard

This is the encoder of Section 7.2. The original repeated word is
present only on the control wires of the SUM. The transfer program
has no parameter for the external value.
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

local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

theorem transfer_repetition (a : κ) :
    Matrix.piKron (fun _ : I => forwardMatrix (writeSum p)) *
      besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC) =
    besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a)) := by
  ext x j
  rw [perm_pull]
  let u : Wd := fun i => (x i).1
  let v : Wd := fun i => (x i).2
  let g : Wd := fun _ => a
  change freshState g v j * uniformColumn ZeroC (u - v) () =
    (f.encodeWord * freshState a) u j * freshState g v ()
  rw [fresh_column]
  by_cases hv : v = g
  · rw [hv]
    simp only [freshState, Matrix.of_apply, ↓reduceIte, one_mul, mul_one]
    rfl
  simp [freshState, hv]

variable [Nonempty I]

def writeWord : LevelReduction.Program G₁ Letters Letters :=
  ((attachFresh C₁ (verified ZeroC)).seq (writeBatch I p).program).seq
    (eraseRight C₁ C₁ I)

theorem write_moves (a : κ) :
    Moves f.writeWord 1 (freshState (fun _ : I => a)) (f.encodeWord * freshState a) := by
  have h : Moves (writeBatch I p).program 1
      (besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC))
      (besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a))) := by
    rw [← f.transfer_repetition]
    exact writeBatch_moves _
  intro n A hn ha
  exact Moves.seq (Moves.seq (Source.live C₁ (verified_source ZeroC) _) h) erase_moves hn ha

def physicalLoader : LevelReduction.Program G₁ (Wₚ I) (Wₚ I) :=
  f.writeWord.route (Wiring.flatten Σp I) (Wiring.flatten Σp I)

theorem physicalLoader_window {T : Matrix Wd Wd ℂ} {n : ℕ} {s : Finset I}
    (h : f.physicalLoader.act n T) (hn : s.card + n ≤ 1) {x : Wd} {a : κ}
    (hx : ∀ i ∉ s, x i = a) :
    ∃ t : Finset I, t.card ≤ s.card + n ∧
      T * freshState x ∈ Window t (f.encodeWord * freshState a) := by
  obtain ⟨U, hu, rfl⟩ := LevelReduction.Program.route_act h
  obtain ⟨d, hd, he⟩ := f.write_moves a (by omega) hu
  exact ⟨d ∪ s, (card_union_le _ _).trans (by omega), he _ hn (fresh_agrees _ hx)⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
