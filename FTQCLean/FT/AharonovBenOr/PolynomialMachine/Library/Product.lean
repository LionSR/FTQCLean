/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Spectators
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Raise
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialPhases

/-!
# The middle multiplication in the published Toffoli recipe

The two control words have degree d. Their coordinatewise product
has degree at most 2d, so addition to the raised target carries
whole normalized fibres to whole normalized fibres.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

theorem product_word {x y : Wd} {a b : κ}
    (hx : f.encodeWord x a ≠ 0) (hy : f.encodeWord y b ≠ 0) :
    x * y ∈ High ∧ f.evalWord (x * y) = a * b := by
  obtain ⟨g, hg⟩ := f.fiber_of_nonzero hx
  obtain ⟨r, hr⟩ := f.fiber_of_nonzero hy
  have hd := poly_mul_in_range (I := I) g.natDegree_le r.natDegree_le
    (by rw [f.length]; omega)
  constructor
  · refine mem_reedSolomon.mpr ⟨g.poly * r.poly, ?_, ?_⟩
    · have hdeg := Polynomial.degree_le_of_natDegree_le
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add g.natDegree_le r.natDegree_le))
      exact hdeg.trans_lt (by exact_mod_cast (show f.degree + f.degree < 2 * f.degree + 1 by omega))
    intro i
    rw [Polynomial.eval_mul, hg, hr]
    rfl
  simpa only [evalWord, Pi.mul_apply, hg, hr, PolyFiber.eval_zero] using
    sum_zeroWeight_eval_mul f.points f.inj _ _ hd

omit [DecidableEq I] in
theorem product_amplitude {x y : Wd} {a b : κ}
    (hx : f.encodeWord x a ≠ 0) (hy : f.encodeWord y b ≠ 0) (z : Wd) (c : κ) :
    f.highEncoding (z - x * y) c = f.highEncoding z (c + a * b) := by
  classical
  have hd : 2 * f.degree < Fintype.card I := by rw [f.length]; omega
  obtain ⟨hm, he⟩ := f.product_word hx hy
  rw [highEncoding, Matrix.of_apply, Matrix.of_apply, f.label_entry hd, f.label_entry hd,
    f.eval_sub, he]
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  refine propext (and_congr ?_ sub_eq_iff_eq_add)
  exact ⟨fun h => by simpa using (High).add_mem h hm, fun h => (High).sub_mem h hm⟩

def controls := paired f.encodeWord f.encodeWord
def raised := paired f.controls f.highEncoding
def tripleCode := paired f.controls f.encodeWord

def tripleAdd (p : ℕ) :
    Equiv.Perm ((ZMod p × ZMod p) × ZMod p) := controlledAdd (fun x => x.1 * x.2)

theorem raised_product :
    Matrix.piKron (fun _ : I => forwardMatrix (tripleAdd p)) * f.raised =
      f.raised * forwardMatrix (tripleAdd p) := by
  ext u j
  rw [perm_pull, post_perm]
  let x := fun i => (u i).1.1
  let y := fun i => (u i).1.2
  let z := fun i => (u i).2
  rcases j with ⟨⟨a, b⟩, c⟩
  change f.encodeWord x a * f.encodeWord y b * f.highEncoding (z - x * y) c =
    f.encodeWord x a * f.encodeWord y b * f.highEncoding z (c + a * b)
  by_cases hx : f.encodeWord x a = 0
  · rw [hx, zero_mul, zero_mul, zero_mul]
  by_cases hy : f.encodeWord y b = 0
  · rw [hy, mul_zero, zero_mul, zero_mul]
  rw [f.product_amplitude hx hy]

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
