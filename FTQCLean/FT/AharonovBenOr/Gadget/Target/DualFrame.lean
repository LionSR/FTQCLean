/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Target.FactoryPorts
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.PolynomialFourierDual

/-!
# Complementary factory dimensions for the two syndrome extractions

The first target requires a zero-label degree-2d word, the rotated
target a degree-d word. Both are changed into the appropriate
syndrome superposition by the same physical Fourier layer.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open PreparedFactory RecoveryFaultSets NativeSource RecoveryVerifiedTarget RecoveryFaultLocations

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

def sourceDegree (b : Bool) : ℕ := if b then f.degree else 2 * f.degree

omit [DecidableEq I] in
theorem sourceDegree_lt (b : Bool) : f.sourceDegree b < Fintype.card I := by
  rw [sourceDegree, f.length]
  split <;> omega

omit [DecidableEq I] in
theorem sourceDegree_pos (hp : 0 < f.degree) (b : Bool) : 1 ≤ f.sourceDegree b := by
  unfold sourceDegree
  split <;> omega

/-- Each complementary factory is born at the actual coefficient ports. -/
def seeds (b : Bool) : Fin (f.sourceDegree b) ↪ I :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]; exact (f.sourceDegree_lt b).le))

def precursor (b : Bool) : (I → ZMod p) → ℂ :=
  syndromeTarget (zeroLabelCode f.points f.nz (f.sourceDegree b)).toAddSubgroup

theorem rotate_precursor (b : Bool) :
    (weightedFourierCircuit p f.weights).op *ᵥ f.precursor b =
      syndromeTarget (f.targetCode b).toAddSubgroup := by
  rw [precursor, ← FactoryProbes.labelZero_eq]
  cases b
  · exact polynomialFourier_zeroLabel_twiceDegree_eq_target f.points f.inj f.nz f.length
  · exact polynomialFourier_zeroLabel_eq_twiceDegree_target f.points f.inj f.nz f.length

theorem source_clean (b : Bool) (s : Source I p)
    (h : ∀ a, ∃ t : ℂ, s.ket a = t • f.precursor b) :
    ∀ a, ∃ t : ℂ, (rotate f.weights s).ket a =
      t • syndromeTarget (f.targetCode b).toAddSubgroup := by
  intro a
  obtain ⟨t, ht⟩ := h a
  change ∃ _, (weightedFourierCircuit p f.weights).op *ᵥ s.ket a = _
  rw [ht, Matrix.mulVec_smul, f.rotate_precursor]
  exact ⟨t, rfl⟩

theorem source_local (b : Bool) (s : Source I p)
    (h : ∀ a, SelectedSupport p (f.precursor b) (s.ket a)) :
    ∀ a, SelectedSupport p (syndromeTarget (f.targetCode b).toAddSubgroup)
      ((rotate f.weights s).ket a) := by
  intro a
  have hh := rotate_support p .forward f.weights (h a)
  rw [fourierLayer_forward, f.rotate_precursor] at hh
  exact hh

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
