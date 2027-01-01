/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.SignedDecodedBound
import FTQCLean.FT.Noise.Location.RecordColumnNorm

/-! Regressions for decoded cancellation and routing all recorded outcomes. -/

open Finset
open FTQCLean.SignedExpansion FTQCLean.RecordColumnNorm

private def onlyFirst : List (Finset (Fin 2)) := [{0}]
private def ideal : Fin 2 → ℤ := fun _ => 1
private def actual : Fin 2 → ℤ := fun i => if i = 0 then 3 else 1
private abbrev circuit := MultilinearMap.mkPiAlgebraFin ℤ 2 ℤ

private theorem hybrid (F : Finset (Fin 2)) (hF : F ∈ witnessFree onlyFirst) :
    circuit (F.piecewise actual ideal) = circuit ideal := by
  have h0 : (0 : Fin 2) ∉ F := by
    simpa [onlyFirst] using (mem_witnessFree onlyFirst F).mp hF
  have he : F.piecewise actual ideal = ideal := by
    funext i
    by_cases hi : i ∈ F
    · have hne : i ≠ 0 := fun h => h0 (h ▸ hi)
      simp [hi, hne, actual, ideal]
    · simp [hi]
  rw [he]

example :
    circuit actual - circuit ideal =
      badOperator (fun F => circuit (markedInput (fun _ => (1 : ℤ)) ideal actual F)) onlyFirst :=
  observe_sub_ideal_eq_bad circuit (LinearMap.id : ℤ →ₗ[ℤ] ℤ) ideal actual onlyFirst
    (by decide) hybrid

example :
    badOperator (fun F => circuit (markedInput (fun _ => (1 : ℤ)) ideal actual F))
      onlyFirst = 2 := by
  simp only [badOperator, MultilinearMap.mkPiAlgebraFin_apply]
  decide

private abbrev H (_ : Bool) := ℤ
private abbrev D (_ : Unit) := ℤ

-- A changed Bernoulli outcome transfers the same amount between labels.
private def flipDeviation (j : Bool) (_ : Unit) : D () →+ H j :=
  if j then AddMonoidHom.id ℤ else -AddMonoidHom.id ℤ

example : (∑ j : Bool, ‖flipDeviation j () 1‖) = 2 := by
  rw [Fintype.sum_bool]
  norm_num [flipDeviation, Int.norm_eq_abs]

example : ¬ ColumnBound flipDeviation 1 := by
  intro h
  have h' := h () 1
  rw [Fintype.sum_bool] at h'
  norm_num [flipDeviation, Int.norm_eq_abs] at h'

private def retainTrue (k : Unit) (j : Bool) : H j →+ D k :=
  if j then AddMonoidHom.id ℤ else 0

-- A later controlled step can observe the recorded difference; summing
-- the labels before the controlled step would have erased it.
example : run (FTQCLean.RecordColumnNorm.compose retainTrue flipDeviation) (fun _ => 1) () = 1 := by
  rw [run_compose]
  simp [run, retainTrue, flipDeviation]

-- Actual slots independently flip with probability 1/10; the integer
-- evaluation measures the hybrid majority error in thousandths.
private def majorityHybrid (F : Finset (Fin 3)) : ℤ :=
  if F.card = 3 then 28 else if F.card = 2 then 10 else 0

private def majoritySigned (T : Finset (Fin 3)) : ℤ :=
  ∑ U ∈ T.powerset, (-1) ^ (T.card - U.card) * majorityHybrid U

example : ∀ F : Finset (Fin 3), F.card ≤ 1 → majoritySigned F = 0 := by decide

example : majoritySigned univ = -2 ∧
    (∑ T : Finset (Fin 3), majoritySigned T) = 28 := by decide
