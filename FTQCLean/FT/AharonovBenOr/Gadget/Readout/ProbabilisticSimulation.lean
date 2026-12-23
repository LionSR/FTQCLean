/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Overhead
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.QuantumReadout
import FTQCLean.ForMathlib.Probability.StatDist

/-!
# Probabilistic accuracy conditional on the physical good-path invariant

This composes the bad-path counting and the actual terminal quantum
readout. The missing simulation obligation is explicit: for every good
physical path, produce a sparse support and prove equality of the
retained reduced density matrix with that of the ideal encoded output.
-/

open Matrix Finset
open scoped BigOperators ComplexOrder

namespace FTQCLean.AharonovBenOr

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m r : Nat}

/-- Every normalized positive state gives a normalized logical outcome
law by computational-basis readout followed by recursive majority. -/
theorem decodedBorn_isProbDist (mask : ι → Labels m r)
    {ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace.re = 1) :
    IsProbDist (decodedBorn mask ρ) := by
  classical
  constructor
  · intro b
    exact Finset.sum_nonneg (fun a _ => hρ.diag_nonneg.1)
  · unfold decodedBorn eventMass
    let f (a : OutputBasis mask) : ι → Bool :=
      fun i => Labels.majority ((basisPartition mask).symm a i)
    have hm : (∑ b, ∑ a with f a = b, (ρ a a).re) = ∑ a, (ρ a a).re :=
      Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => mem_univ _) _
    have ht' : ∑ a, (ρ a a).re = 1 := by
      simpa only [Matrix.trace, Matrix.diag, Complex.re_sum] using ht
    simpa only [f] using hm.trans ht'

/-- A terminal density matrix together with the coordinate split chosen
by the proof. The actual decoded law is independent of whether the proof
restricts the chosen mask. -/
structure TerminalState (ι : Type) [Fintype ι] [DecidableEq ι] (m r : Nat) where
  mask : ι → Labels m r
  ρ : Matrix (OutputBasis mask) (OutputBasis mask) ℂ
  positive : ρ.PosSemidef
  trace_one : ρ.trace.re = 1

noncomputable def TerminalState.out (s : TerminalState ι m r) : (ι → Bool) → ℝ :=
  decodedBorn s.mask s.ρ

theorem TerminalState.out_isProbDist (s : TerminalState ι m r) : IsProbDist s.out :=
  decodedBorn_isProbDist s.mask s.positive s.trace_one

variable {L ν : Type} [Fintype L] [DecidableEq L] [Fintype ν]

/-- At each realization of the physical fault set, select its actual
terminal state. The proof of goodness is per path; the input noise need
not be independent, nor are any accepted branches renormalized. -/
theorem probabilistic_accuracy_of_goodPath {width k d : Nat} (hradius : 2 * d < m)
    (loc : ν → Address width r ↪ L) {w : Finset L → ℝ} {η : ℝ}
    (hnoise : IsLocalStochastic w (fun _ => η))
    (terminal : Finset L → TerminalState ι m r)
    {ideal : (ι → Bool) → ℝ} (hideal : IsProbDist ideal)
    (hgood : ∀ φ, (∀ j, Labels.Sparse k (Address.faultLabels (loc j) φ)) →
      (∀ i, Labels.Sparse d ((terminal φ).mask i)) ∧
      ∃ (ρ₀ : Matrix (OutputBasis (terminal φ).mask) (OutputBasis (terminal φ).mask) ℂ),
        IdealDiagonal (terminal φ).mask ρ₀ ideal ∧
          (terminal φ).ρ.partialTraceRight = ρ₀.partialTraceRight) :
    statDist (fun b => ∑ φ, w φ * (terminal φ).out b) ideal ≤
      Fintype.card ν * bound width k η r := by
  classical
  let bad (φ : Finset L) := ∃ j, Labels.bad k (Address.faultLabels (loc j) φ) = true
  calc
    _ ≤ eventMass w bad := by
      let _ : DecidablePred bad := Classical.decPred bad
      unfold eventMass
      apply statDist_mixture_le hnoise.nonneg hnoise.sum_eq_one
        (fun φ => (terminal φ).out_isProbDist) hideal bad
      intro φ hφ
      have hgood' : ∀ j, Labels.Sparse k (Address.faultLabels (loc j) φ) := by
        intro j
        unfold Labels.Sparse
        cases hh : Labels.bad k (Address.faultLabels (loc j) φ)
        · rfl
        · exact (hφ ⟨j, hh⟩).elim
      obtain ⟨hs, ρ₀, hi, ht⟩ := hgood φ hgood'
      funext b
      exact decodedBorn_eq_of_partialTrace_eq hradius hs (terminal φ).positive hi ht b
    _ ≤ _ := badMass_of_stochastic loc hnoise

end FTQCLean.AharonovBenOr
