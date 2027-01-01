/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Draw

/-!
# Summing the private records of reserved factories

At a fixed physical fault draw, the disjoint factories have a product
law for their private measurements. Split off the current row of
records and integrate all the sites except the one chosen by the
controller. These identities do not impose any independence on the
physical faults or condition the noise model on a visible result.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Draw

variable {A I : Type} {n k m : ℕ}

noncomputable def expect (S : Draw A) (f : A → ℝ) : ℝ :=
  ∑ t, S.weight t * f (S.value t)

theorem expect_const (S : Draw A) (x : ℝ) : S.expect (fun _ => x) = x := by
  rw [expect, ← Finset.sum_mul, S.total, one_mul]

theorem expect_instrument (S : Draw A) (K : Instrument n m)
    (C : A → F2 → (SurfReg n m → ℂ) → ℝ) (ψ : SurfReg n m → ℂ) :
    S.expect (fun x => K.eval (C x) ψ) = K.eval (fun b φ => S.expect (fun x => C x b φ)) ψ := by
  simp only [expect, Instrument.eval, Finset.mul_sum]
  exact sum_comm

theorem expect_at [Fintype I] [DecidableEq I] (S : I → Draw A) (c : I) (f : A → ℝ) :
    (all S).expect (fun x => f (x c)) = (S c).expect f := by
  let g := fun i t => (S i).weight t * if i = c then f ((S i).value t) else 1
  calc
    _ = ∑ t : (all S).Tape, ∏ i, g i (t i) := by
      unfold expect
      refine sum_congr rfl fun t _ => ?_
      change (∏ i, (S i).weight (t i)) * f ((S c).value (t c)) = _
      simp only [g, Finset.prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte]
    _ = ∏ i, ∑ t, g i t := (Fintype.prod_sum (κ := fun i => (S i).Tape) g).symm
    _ = _ := by
      rw [prod_eq_single c]
      · simp [g, expect]
      · intro i _ ne
        simp [g, ne, (S i).total]
      · simp

theorem expect_cons (S : Fin (k + 1) → Draw A) (f : (Fin (k + 1) → A) → ℝ) :
    (all S).expect f = (S 0).expect (fun x =>
      (all fun i : Fin k => S i.succ).expect fun xs => f (Fin.cons x xs)) := by
  change (∑ t : (i : Fin (k + 1)) → (S i).Tape,
    (∏ i, (S i).weight (t i)) * f (fun i => (S i).value (t i))) = _
  rw [← (Fin.consEquiv (fun i => (S i).Tape)).sum_comp, Fintype.sum_prod_type, expect]
  refine sum_congr rfl fun t _ => ?_
  rw [expect, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  congr 2
  apply congrArg f
  funext i
  cases i using Fin.cases <;> simp [all]

end Draw

end LatticeSurgery.Seam.Parallel.Register.Factory
