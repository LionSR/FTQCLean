/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BasisPartition
import QICLean.Algebra.PartialTrace
import Mathlib.Basic.Complex.BigOperators

/-!
# Quantum marginal step of the published Aharonov–Ben-Or Lemma 10

For computational-basis measurement, the marginal of measured outcomes
on arbitrary retained wires is exactly the diagonal of QICLean's
physical partial trace over the complementary wires. Together with the
classical theorem this yields the output distribution; it does not claim
that the quantum state is restored after terminal measurement.
-/

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace FTQCLean.AharonovBenOr

private theorem eventMass_fst {C D : Type} [Fintype C] [Fintype D]
    (ρ : Matrix (C × D) (C × D) ℂ) (c : C) :
    eventMass (fun a : C × D => (ρ a a).re) (fun a => a.1 = c) =
      (ρ.partialTraceRight c c).re := by
  classical
  rw [eventMass, Finset.sum_filter, Fintype.sum_prod_type, Matrix.partialTraceRight_apply,
    Complex.re_sum]
  have h (c' : C) : (∑ d : D, if c' = c then (ρ (c', d) (c', d)).re else 0) =
      if c' = c then ∑ d : D, (ρ (c', d) (c', d)).re else 0 := by
    by_cases hc : c' = c <;> simp [hc]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem eventMass_fiberwise {X Y : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (f : X → Y) (P : Y → Prop) :
    eventMass (fun y => eventMass w (fun x => f x = y)) P =
      eventMass w (fun x => P (f x)) := by
  classical
  simpa [eventMass] using
    (Finset.sum_fiberwise_eq_sum_filter univ (univ.filter P) f w)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m r k : Nat}

abbrev OutputBasis (mask : ι → Labels m r) :=
  (CleanAddress mask → Bool) × (DirtyAddress mask → Bool)

/-- Logical outputs obtained by raw computational-basis readout and
recursive majority. The mask only selects a coordinate system in the matrix
and is not an input to majority. -/
noncomputable def decodedBorn (mask : ι → Labels m r)
    (ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ) (b : ι → Bool) : ℝ :=
  eventMass (fun a : OutputBasis mask => (ρ a a).re)
    (fun a => (fun i => Labels.majority ((basisPartition mask).symm a i)) = b)

/-- Once the retained marginal is the one induced by the ideal repetition law,
the quantum and classical parts of the readout proof compose. For a normalized
density matrix the value is its actual decoded Born probability. -/
theorem decodedBorn_eq_of_partialTrace_diagonal (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ} (hρ : ρ.PosSemidef)
    {p : (ι → Bool) → ℝ}
    (hclean : ∀ c, (ρ.partialTraceRight c c).re =
      eventMass p (fun b => (basisPartition mask (repeated r b)).1 = c))
    (b : ι → Bool) : decodedBorn mask ρ b = p b := by
  unfold decodedBorn
  apply decodedLaw_eq_of_clean_marginal hradius hs
  · intro a
    exact hρ.diag_nonneg.1
  · intro y
    simp_rw [← basisPartition_clean_eq_iff]
    simp only [Equiv.apply_symm_apply]
    rw [eventMass_fst, hclean]

/-- The diagonal of the ideal state is the pushforward of its logical
Born law through the terminal repetition basis. No assumption is made
about its off-diagonal entries. -/
def IdealDiagonal (mask : ι → Labels m r)
    (ρ₀ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ) (p : (ι → Bool) → ℝ) : Prop :=
  ∀ a, (ρ₀ a a).re = eventMass p (fun b => basisPartition mask (repeated r b) = a)

/-- Equal reduced density matrices on the clean wires give equal
decoded output laws. This applies to coherent states; only the ideal
terminal repetition diagonal is prescribed. -/
theorem decodedBorn_eq_of_partialTrace_eq (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {ρ ρ₀ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ} (hρ : ρ.PosSemidef)
    {p : (ι → Bool) → ℝ} (hdiag : IdealDiagonal mask ρ₀ p)
    (htrace : ρ.partialTraceRight = ρ₀.partialTraceRight) (b : ι → Bool) :
    decodedBorn mask ρ b = p b := by
  apply decodedBorn_eq_of_partialTrace_diagonal hradius hs hρ _ b
  intro c
  rw [htrace, ← eventMass_fst]
  have hw : (fun a : OutputBasis mask => (ρ₀ a a).re) =
      fun a => eventMass p (fun b => basisPartition mask (repeated r b) = a) :=
    funext hdiag
  rw [hw]
  exact eventMass_fiberwise p (fun b => basisPartition mask (repeated r b)) (fun a => a.1 = c)

end FTQCLean.AharonovBenOr
