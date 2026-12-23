import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.CoherentDegreeReduction
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.OpeningFaults
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialToffoli

open FTQCLean.AharonovBenOr
open FTQCLean.ReversibleArithmetic
open Polynomial
open scoped Polynomial

-- The two controls differ, and the forward and inverse actions are distinct.
example :
    (controlledAddWithRest (fun x : ℤ × ℤ => x.1 * x.2)
      ((2, 3), 4, true) : (ℤ × ℤ) × ℤ × Bool) = ((2, 3), 10, true) := by decide

example :
    ((controlledAddWithRest (fun x : ℤ × ℤ => x.1 * x.2)).symm
      ((2, 3), 10, true) : (ℤ × ℤ) × ℤ × Bool) = ((2, 3), 4, true) := by decide

-- Polynomial scratch with nonzero degree and zero label does not shift Toffoli.
example (α : Fin 3 → ℚ) (x y z : ℚ[X]) :
    (reducedTarget α (X + x * y) z (fun _ => 0)).eval 0 = z.eval 0 + x.eval 0 * y.eval 0 :=
  polynomialToffoli_target_label α x y X z _ (by simp) (fun _ => by simp)
