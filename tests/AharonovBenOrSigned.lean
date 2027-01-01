import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedReadout
import FTQCLean.FT.Threshold.Reduction.ReplacementBudget

/-! # Regression checks for coherent readout and replacement budgets -/

open Finset Matrix
open scoped BigOperators
open FTQCLean.SignedExpansion FTQCLean.Readout FTQCLean.ReplacementBudget

/-- With both positions marked, the physical subhistory with no faults
gets positive amplitude, and each singleton subhistory gets negative
amplitude. The signed total is nevertheless one quarter. -/
example : (∑ S ∈ (univ : Finset (Fin 2)).powerset, coefficient (fun _ => (1 / 2 : ℝ)) univ S) =
    1 / 4 := by
  rw [sum_coefficient, Fin.prod_univ_two]
  norm_num

example : coefficient (fun _ : Fin 2 => (1 / 2 : ℝ)) univ {0} = -(1 / 2) := by
  norm_num [coefficient, Fin.prod_univ_two, Fin.isValue]

/-- Opposite diagonal entries cancel if both decode to the same output. -/
example :
    decodedDiagonal (fun _ : Fin 2 => ()) (Matrix.diagonal ![(1 : ℂ), -1]) () = 0 := by
  norm_num [Fin.sum_univ_two]

/-- A zero-length replacement still pays its nominal approximation
cost and has no physical locations. -/
example :
    |(List.prod ([] : List ℝ)) - 0| ≤ 1 + ([] : List ℝ).length * 7 := by
  norm_num

/-- Padding with a separate identity is counted as a primitive step. -/
example :
    (concatenate [[(1 : ℝ), 1], [1]]).length = 3 := by decide
