/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ThermalSyndromes
import FTQCLean.Quantum.Code.MixedPreparation

/-!
# A syndrome event as a mixed-state preparation test

A single set of syndromes can separate a target state from the closed
convex hull of all low-spread preparations. The witness need not be a
shallow measurement.
-/

open Matrix Finset
open scoped MatrixOrder ComplexOrder

namespace Pauli

variable {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype η] [DecidableEq η] {G : κ → Pauli ι}
    {ρ σ : Matrix (ι → F2) (ι → F2) ℂ}

/-- The syndrome distribution of a density matrix on the data. -/
noncomputable def syndromeProb (G : κ → Pauli ι) (ρ : Matrix (ι → F2) (ι → F2) ℂ)
    (y : κ → F2) : ℝ := ((syndromeSpace G y).projMatrix * ρ).trace.re

omit [Fintype κ] [DecidableEq κ] in
theorem syndromeProb_nonneg (G : κ → Pauli ι) (hρ : ρ.PosSemidef) (y : κ → F2) :
    0 ≤ syndromeProb G ρ y := by
  let Q := syndromeSpace G y
  have hp : IsStarProjection Q.projMatrix :=
    ⟨Q.projMatrix_mul_self, Q.conjTranspose_projMatrix⟩
  exact hp.nonneg.posSemidef.re_trace_mul_nonneg hρ

theorem sum_syndromeProb (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (ht : ρ.trace = 1) : ∑ y, syndromeProb G ρ y = 1 := by
  simp only [syndromeProb, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul]
  rw [(syndromeResolution hH hc).sum_eq, one_mul, ht, Complex.one_re]

/-- **Trace-distance witness.** It suffices to bound rejection on the
target and acceptance separately on each individual pure preparation. -/
theorem traceDistance_of_syndromeTest {s t : ℕ} {ε ζ : ℝ}
    (hH : ∀ i, (G i).IsHermitian) (hc : ∀ i j, Commute (G i) (G j))
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hσ : σ ∈ QCode.spreadStates ι η F2 s t)
    (P : (κ → F2) → Prop) [DecidablePred P]
    (hr : ∑ y with ¬P y, syndromeProb G ρ y ≤ ε)
    (ha : ∀ U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ, QCode.Spread U s t →
      ∀ x, ∑ y with P y,
        syndromeMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x) y ≤ ζ) :
    1 - ε - ζ ≤ traceDistance ρ σ := by
  let Q := syndromeBand G (univ.filter P)
  have hp : IsStarProjection Q.projMatrix :=
    ⟨Q.projMatrix_mul_self, Q.conjTranspose_projMatrix⟩
  have h₁ : 1 - ε ≤ (Q.projMatrix * ρ).trace.re := by
    have he := sum_filter_add_sum_filter_not univ P (syndromeProb G ρ)
    rw [sum_syndromeProb hH hc ht] at he
    change 1 - ε ≤ ((syndromeBand G _).projMatrix * ρ).trace.re
    rw [projMatrix_syndromeBand hH, Matrix.sum_mul, trace_sum, Complex.re_sum]
    exact sub_le_iff_le_add.2 (he.symm.trans_le (add_le_add_right hr _))
  have h₂ (U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ) (hu : QCode.Spread U s t)
      (x : ι ⊕ η → F2) : (Q.projMatrix * dataState (QCode.prepared U x)).trace.re ≤ ζ := by
    rw [re_trace_projMatrix_mul_dataState, ← sum_syndromeMass_inl_eq hH]
    exact ha U hu x
  obtain ⟨hs, ht', he⟩ := QCode.trace_test_spreadStates hσ h₂
  exact (sub_le_sub h₁ he).trans (re_trace_mul_sub_le_traceDistance hρ.isHermitian
    hs.isHermitian (ht.trans ht'.symm) hp.nonneg hp.le_one)

end Pauli
