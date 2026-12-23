/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.DegreeReduction
import FTQCLean.Circuit.ReversibleArithmetic

/-!
# Ideal multiplication, degree reduction, and uncomputation

The polynomial-code Toffoli procedure uses a high-degree scratch word
for transversal multiplication before applying the degree-reduction
permutation. This is the exact reversible basis calculation. It does
not verify the noisy scratch and correction schedule.
-/

open Finset Polynomial
open scoped BigOperators Polynomial

namespace FTQCLean.AharonovBenOr

variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I]

/-- Two control words, followed by scratch, opening columns and target. -/
abbrev ToffoliBasis (K I J : Type) :=
  ((I → K) × (I → K)) × ReductionBasis K I J

/-- Transversal multiplication-add into the scratch word. -/
def multiplyIntoScratch : ToffoliBasis K I J ≃ ToffoliBasis K I J :=
  ReversibleArithmetic.controlledAddWithRest (fun xy i => xy.1 i * xy.2 i)

/-- Compute the product, add its degree-reduced word into the target,
and uncompute the multiplication. -/
noncomputable def polynomialToffoliPerm (c : I → K) :
    ToffoliBasis K I J ≃ ToffoliBasis K I J :=
  multiplyIntoScratch.trans
    ((Equiv.prodCongr (Equiv.refl _) (degreeReductionPerm c)).trans multiplyIntoScratch.symm)

/-- Build a physical basis label from a polynomial for each register
and each opening column. The scratch polynomial can have higher degree
than the outgoing target. -/
def toffoliWord (α : I → K) (β : J → K) (x y w : K[X])
    (a : I → K[X]) (z : K[X]) : ToffoliBasis K I J :=
  ((fun i => x.eval (α i), fun i => y.eval (α i)), fun i => w.eval (α i),
    fun i j => (a j).eval (β i), fun i => z.eval (β i))

/-- The controls, the initial scratch and the initial opening columns are
returned exactly. Only the target is changed. -/
theorem polynomialToffoliPerm_word (α : I → K) (hα : Function.Injective α)
    (β : J → K) (x y w : K[X]) (a : I → K[X]) (z : K[X])
    (hdeg : (w + x * y).degree < Fintype.card I) :
    polynomialToffoliPerm (zeroWeight α) (toffoliWord α β x y w a z) =
      toffoliWord α β x y w a (reducedTarget α (w + x * y) z a) := by
  have he := degreeReductionPerm_eval α hα β (w + x * y) z a hdeg
  rw [polynomialToffoliPerm]
  simp only [Equiv.trans_apply, toffoliWord]
  change multiplyIntoScratch.symm
    (((fun i => x.eval (α i)), (fun i => y.eval (α i))),
      degreeReductionPerm (zeroWeight α)
        (fun i => w.eval (α i) + x.eval (α i) * y.eval (α i),
          fun i j => (a j).eval (β i), fun i => z.eval (β i))) = _
  rw [← show (fun i => (w + x * y).eval (α i)) =
    (fun i => w.eval (α i) + x.eval (α i) * y.eval (α i)) from by simp, he]
  simp [multiplyIntoScratch, ← Pi.add_def]

/-- The logical target undergoes Toffoli when the scratch and opening
columns initially have label zero. -/
theorem polynomialToffoli_target_label (α : I → K)
    (x y w z : K[X]) (a : I → K[X])
    (hw : w.eval 0 = 0) (ha : ∀ j, (a j).eval 0 = 0) :
    (reducedTarget α (w + x * y) z a).eval 0 = z.eval 0 + x.eval 0 * y.eval 0 := by
  rw [reducedTarget_eval_zero α _ _ a ha]
  simp [hw]

omit [DecidableEq I] in
/-- The exact degree requirement before reconstruction: using bounded
control degrees and bounded scratch degree is enough, including zero
polynomials. -/
theorem polynomialToffoli_scratch_in_range (x y w : K[X]) {d e : Nat}
    (hx : x.natDegree ≤ d) (hy : y.natDegree ≤ d)
    (hw : w.natDegree ≤ e) (hprod : d + d < Fintype.card I)
    (hscratch : e < Fintype.card I) :
    (w + x * y).degree < Fintype.card I := by
  have h₁ : w.degree < Fintype.card I :=
    (degree_le_of_natDegree_le hw).trans_lt (by exact_mod_cast hscratch)
  have h₂ := poly_mul_in_range (I := I) hx hy hprod
  exact (degree_add_le w (x * y)).trans_lt (max_lt h₁ h₂)

end FTQCLean.AharonovBenOr
