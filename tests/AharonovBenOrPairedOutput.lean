import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Output

/-! Exact regressions for summing native records without destroying coherence. -/

open Matrix Finset
open scoped Matrix BigOperators
open FTQCLean.AharonovBenOr
open FTQCLean.AharonovBenOr.TwoBlockSumBoundary

private def ket (_ : Bool) : ℂ := 1
private def env (e : Bool) : ℂ := if e then 0 else 1

/-- Tracing the spectator retains the physical off-diagonal entry. -/
example : recoveryReduced (fun x e => ket x * env e) false true = 1 := by
  rw [recoveryReduced_factor]
  simp [ket, env, idealOutput, vecMulVec]

/-- Opposite phases cancel if they are summed before forming the
density; independent classical outcomes instead add both densities. -/
example :
    (∑ e : Bool, recoveryReduced (fun (_ : Unit) (_ : Unit) =>
      if e then (-1 : ℂ) else 1)) () () = 2 := by
  norm_num [Matrix.sum_apply]

example :
    recoveryReduced (fun (_ : Unit) (_ : Unit) => ∑ e : Bool,
      if e then (-1 : ℂ) else 1) () () = 0 := by
  simp
