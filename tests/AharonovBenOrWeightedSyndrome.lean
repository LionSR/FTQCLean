/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialSyndromeCircuit

/-! Regression for the addressed weighted syndrome row: the zero leg is
not an invalid scaling, and branch entries retain the joint basis. -/

open scoped Matrix
open Matrix BigOperators FTQCLean.AharonovBenOr FTQCLean.ReversibleArithmetic QuantumCircuit

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def weights : Fin 2 → ZMod 5 := ![0, 2]
private def word : Fin 2 → ZMod 5 := ![3, 4]
private def fresh : Fin 2 → ZMod 5 := ![1, 4]
private def recorded : Fin 2 → ZMod 5 := ![1, 2]

example : weightedSyndromeWord 5 weights word = (![0, 3] : Fin 2 → ZMod 5) := by
  funext i
  fin_cases i <;> decide

example : recorded - weightedSyndromeWord 5 weights word = fresh := by
  funext i
  fin_cases i <;> decide

example :
    (weightedSyndromeSumCircuit (I := Fin 2) 5 weights).gateCount = 2 := by
  simpa using weightedSyndromeSumCircuit_gateCount 5 weights

example (C : AddSubgroup (Fin 2 → ZMod 5)) :
    ((KrausFamily.traceRight (Bool × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5)).op recorded *
      (weightedSyndromeSumWithReference 5 weights Bool *
        (KrausFamily.attach (Bool × (Fin 2 → ZMod 5))
          (fun _ : Unit => syndromeTarget C)).op ()))
      (true, word) (true, word) =
        syndromeTarget C fresh := by
  rw [weightedSyndromeCircuit_rawLeaf]
  have hr : recorded - weightedSyndromeWord 5 weights word = fresh := by
    funext i
    fin_cases i <;> decide
  simp [hr]

example (C : AddSubgroup (Fin 2 → ZMod 5)) :
    ((KrausFamily.traceRight (Bool × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5)).op recorded *
      (weightedSyndromeSumWithReference 5 weights Bool *
        (KrausFamily.attach (Bool × (Fin 2 → ZMod 5))
          (fun _ : Unit => syndromeTarget C)).op ())) (true, word) (false, word) = 0 := by
  rw [weightedSyndromeCircuit_rawLeaf]
  simp

example :
    ((KrausFamily.traceRight (Bool × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5)).op recorded *
      (weightedSyndromeSumWithReference 5 weights Bool *
        (KrausFamily.attach (Bool × (Fin 2 → ZMod 5))
          (fun _ : Unit => syndromeTarget (zeroSumSyndromeTarget (I := Fin 2) 5))).op ()))
      (true, word) (true, word) =
        syndromeAmplitude (zeroSumSyndromeTarget (I := Fin 2) 5) := by
  rw [weightedSyndromeCircuit_zeroSumLeaf]
  have hs : (∑ j : Fin 2, recorded j) = ∑ j : Fin 2, weights j * word j := by
    decide
  simp [hs]

example :
    ((KrausFamily.traceRight (Bool × (Fin 2 → ZMod 5)) (Fin 2 → ZMod 5)).op fresh *
      (weightedSyndromeSumWithReference 5 weights Bool *
        (KrausFamily.attach (Bool × (Fin 2 → ZMod 5))
          (fun _ : Unit => syndromeTarget (zeroSumSyndromeTarget (I := Fin 2) 5))).op ()))
      (true, word) (true, word) =
        0 := by
  rw [weightedSyndromeCircuit_zeroSumLeaf]
  have hs : (∑ j : Fin 2, fresh j) ≠ ∑ j : Fin 2, weights j * word j := by
    decide
  exact ite_eq_right (fun hc => hs hc.2)
