/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryBoundary

/-!
# Regression tests for retaining both incoming recovery records
-/

open Matrix Finset
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def a : Fin 2 → ZMod 5 := ![1, 0]
private def b : Fin 2 → ZMod 5 := ![2, 0]
private def z : Fin 2 → ZMod 5 := ![3, 0]
private def t : Fin 2 → ZMod 5 := ![4, 0]

-- Both shifted words use the same physical column, but different wires.
example : (pairWeyl a z b t).x (none, 0) = 1 ∧
    (pairWeyl a z b t).x (some (), 0) = 2 := by decide +kernel

example : (pairWeyl a z b t).support =
    ({(none, 0), (some (), 0)} : Finset (Wire (Fin 2))) := by decide +kernel

example : wireWords z t ⬝ᵥ (wireWords (fun _ => 0) (fun _ => 0) - wireWords a b) = 4 := by
  decide +kernel

-- Erasing either workspace at the ket level would lose these relative signs.
example (ψ : Unit × WordPair (Fin 2) 5 → ℂ) (w : WordPair (Fin 2) 5) :
    attachRecords ψ (fun s : Bool => if s then -1 else 1)
      (fun k : Bool => if k then -1 else 1) (((), (true, false)), w) =
        -(attachRecords ψ (fun s : Bool => if s then -1 else 1)
          (fun k : Bool => if k then -1 else 1) (((), (true, true)), w)) := by
  simp [attachRecords]

private def testControl : Matrix (Bool × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5) ℂ :=
  fun i j => (if i.1 then -1 else 1) * (1 : Matrix _ _ ℂ) i.2 j

private def testTarget : Matrix (Unit × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5) ℂ :=
  fun i j => (1 : Matrix _ _ ℂ) i.2 j

-- On an arbitrary pair ket, two eligible control records can differ
-- by a sign while the entire target and reference state are retained.
example (ψ : Unit × WordPair (Fin 2) 5 → ℂ) :
    applyLocalPair testControl testTarget ψ (((), (true, ())), wireWords a b) =
      -ψ ((), wireWords a b) := by
  rw [applyLocalPair_targetAfterControl]
  have ht (w : (Fin 2 → ZMod 5) → ℂ) :
      testTarget.mulVec w ((), b) = w b := by
    exact congrFun (one_mulVec w) b
  rw [ht]
  simp only [Matrix.mulVec, dotProduct, testControl, ite_true, neg_mul, one_mul, sum_neg_distrib]
  rw [show (∑ j, (1 : Matrix (Fin 2 → ZMod 5) (Fin 2 → ZMod 5) ℂ) a j *
    ψ ((), wireWords j b)) = ψ ((), wireWords a b) from
    congrFun (one_mulVec (fun j => ψ ((), wireWords j b))) a]

end FTQCLean.AharonovBenOr
