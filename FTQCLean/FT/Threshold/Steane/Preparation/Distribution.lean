/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Attempts

/-! # Unconditional first-success distribution of the native reset paths

The squared norms of the two resident candidate kets contribute exactly one.
Summing the hidden reset indices traces out the old input. An arbitrary
classical payoff includes both success ports and the exhaustion outcome. -/

open Finset Matrix QuantumCircuit Steane713.Ancilla.QIC Steane713.Syndrome
open Steane713.Syndrome.PauliHistory
open scoped Kronecker

namespace Steane713.Ancilla.Preparation

private theorem candidate_mass (a : Axis) (v : Seed) : vecNormSq (act (frame a v) (ideal a)) = 1 :=
    by
  rw [act,vecNormSq_mulVec_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)]
  cases a
  · exact zeroKet_mass
  · exact (vecNormSq_mulVec_of_mem_unitaryGroup Clifford.transversalH_mem_unitaryGroup
      zeroKet).trans zeroKet_mass

noncomputable def residentRows (a : Axis) (v : Attempts) (x : Joint × Joint) (m : Raw) :=
  ((instrument a (v false)).kraus KrausGate.ev ((records a (v false)).symm (x.1,m.1))) ⊗ₖ
  ((instrument a (v true)).kraus KrausGate.ev ((records a (v true)).symm (x.2,m.2)))

theorem resident_mass (a : Axis) (v : Attempts) (x : Joint × Joint) (m : Raw)
    (d : Joint × Joint → ℂ) : vecNormSq (residentRows a v x m *ᵥ d) =
      Complex.normSq (d x) * Complex.normSq (amp v m) := by
  have coord (y : Word × Word) := resident_branch a v
    ((records a (v false)).symm (x.1,m.1)) ((records a (v true)).symm (x.2,m.2)) d y
  simp only [Equiv.apply_symm_apply,Prod.mk.eta] at coord
  have total := product_mass _ _ (candidate_mass a (v false)) (candidate_mass a (v true))
  simp only [Complex.normSq_mul] at total
  unfold vecNormSq residentRows
  simp only [coord,Complex.normSq_mul,← mul_sum,total,mul_one]

/-- The unnormalized input may be entangled with an arbitrary finite
reference. The instrument overwrites both old blocks under either flag. -/
theorem distribution {R : Type*} [Fintype R] (a : Axis) (v : Attempts)
    (d : R → Joint × Joint → ℂ) (f : Option Bool → ℝ) :
    (∑ t, ∑ x, ∑ m : Raw, vecNormSq (residentRows a v x m *ᵥ d t) * f (firstAccepted m.1 m.2)) =
      (∑ t, vecNormSq (d t)) * f (port v) := by
  simp only [resident_mass,mul_assoc,← mul_sum,port_law]
  simp only [vecNormSq,sum_mul]

end Steane713.Ancilla.Preparation
