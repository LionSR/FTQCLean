/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialGates

/-!
# Semitransversal phases of §4.4

The physical angle at site i uses the interpolation coefficient at
the actual node i. The logical two-letter phase follows from the
strict product-degree inequality.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open FieldGate

omit [DecidableEq I] in
theorem fiber_of_nonzero {x : W} {a : Q} (h : f.encodeWord x a ≠ 0) :
    ∃ g : PolyFiber Q f.degree a, ∀ i, g.poly.eval (f.points i) = x i := by
  apply (mem_polynomialLabelFiber_iff f.points f.nz _ _ _).mp
  exact of_not_not fun hn => h (ite_eq_right hn)

theorem linear_fiber (c : Q) {x : W} {a : Q} (h : f.encodeWord x a ≠ 0) :
    (∏ i, QuditPauli.phaseChar p (c * (f.weights i : Q) * x i)) =
      QuditPauli.phaseChar p (c * a) := by
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero h
  have hd : g.poly.degree < Fintype.card I :=
    (Polynomial.degree_le_of_natDegree_le g.natDegree_le).trans_lt
      (by exact_mod_cast (show f.degree < Fintype.card I by rw [f.length]; omega))
  have he : (∑ i, (f.weights i : Q) * x i) = a := by
    have hh := sum_zeroWeight_eval f.points f.inj _ hd
    simp only [hg, PolyFiber.eval_zero] at hh
    exact hh
  rw [← AddChar.map_sum_eq_prod]
  simp only [mul_assoc, ← Finset.mul_sum, he]

theorem quadratic_fiber (c : Q) {x y : W} {a b : Q}
    (h : f.encodeWord x a ≠ 0) (k : f.encodeWord y b ≠ 0) :
    (∏ i, QuditPauli.phaseChar p (c * (f.weights i : Q) * (x i * y i))) =
      QuditPauli.phaseChar p (c * (a * b)) := by
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero h
  obtain ⟨r, hr⟩ := f.fiber_of_nonzero k
  have hd := poly_mul_in_range (I := I) g.natDegree_le r.natDegree_le
    (by rw [f.length]; omega)
  have he : (∑ i, (f.weights i : Q) * (x i * y i)) = a * b := by
    have hh := polynomialFourierWeights_pairing p f.points f.inj f.nz _ _ hd
    simp only [hg, hr, PolyFiber.eval_zero] at hh
    exact hh
  rw [← AddChar.map_sum_eq_prod]
  simp only [mul_assoc, ← Finset.mul_sum, he]

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)

theorem encodes_phase (a : Q) :
    Encodes (f.polynomialCoding hp hk) (fun i => Matrix.diagonal (linear (a * f.weights i)))
      (Matrix.diagonal (linear a)) := by
  apply encodes_diagonal _ _ _ (fun _ _ => phase_norm _)
  intro x y h
  exact f.linear_fiber a (h ())

theorem encodes_coupled (a : Q) :
    Encodes (f.polynomialCoding hp hk) (fun i => Matrix.diagonal (quadratic (a * f.weights i)))
      (Matrix.diagonal (quadratic a)) := by
  apply encodes_diagonal _ _ _ (fun _ _ => phase_norm _)
  intro x y h
  exact f.quadratic_fiber a (h none) (h (some ()))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
