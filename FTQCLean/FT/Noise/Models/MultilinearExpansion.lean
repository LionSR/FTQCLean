/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.MagicAmplitude
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Noise close to an ideal circuit, expanded in fault paths (Section 15.8.3)

Gottesman, Section 15.8.3: the evolution of a noisy circuit is multilinear in the operations at the
locations. If the operation `T i` at every location is written as `G i + (T i - G i)`, with an
operation `G i` without fault, the evolution is a sum over fault paths, and the sum of the terms
with faults at all locations of `Υ` is the evolution with `T i - G i` on `Υ` and `T i` elsewhere. If
the fault paths that change the result have a small cost, the result of the noisy circuit is close
to the ideal one.

## Main statements

* `MultilinearMap.sum_superset_piecewise`, `MultilinearMap.sum_subset_piecewise`: the sums over
  fault paths.
* `AmplitudeRep.norm_sub_le_of_multilinear`: **the distance of the noisy result from the ideal
  one**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.8.3 (Lemma 15.6, Lemma 15.7, eqs. (15.59)–(15.96)).
-/

open Finset

namespace MultilinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℝ (M i)] {E : Type*} [AddCommGroup E] [Module ℝ E] (Λ : (Π i, M i) →ₘₗ[ℝ] E)
  (D G : ∀ i, M i)

/-- **The sum over the fault paths that contain `Υ`** is the evolution with a fault at every
location of `Υ` and the noisy operation elsewhere. -/
theorem sum_superset_piecewise (Υ : Finset ι) :
    ∑ Φ with Υ ⊆ Φ, Λ (Φ.piecewise D G) = Λ (Υ.piecewise D (D + G)) := by
  have h : Υ.piecewise D (D + G) = D + Υ.piecewise (0 : ∀ i, M i) G := by
    ext i
    by_cases hi : i ∈ Υ <;> simp [hi]
  rw [h, Λ.map_add_univ, sum_filter]
  refine sum_congr rfl fun Φ _ => ?_
  split_ifs with hΦ
  · congr 1
    ext i
    by_cases hi : i ∈ Φ
    · simp [hi]
    · simp [hi, show i ∉ Υ from fun h => hi (hΦ h)]
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 hΦ
    exact (Λ.map_coord_zero i (by simp [hi, hi'])).symm

omit [Fintype ι] in
/-- **The sum over the fault paths in `Ψ`** is the evolution with the noisy operation on `Ψ` and the
operation without fault elsewhere. -/
theorem sum_subset_piecewise [Finite ι] (Ψ : Finset ι) :
    ∑ Φ ∈ Ψ.powerset, Λ (Φ.piecewise D G) = Λ (Ψ.piecewise (D + G) G) := by
  cases nonempty_fintype ι
  have h : Ψ.piecewise (D + G) G = Ψ.piecewise D (0 : ∀ i, M i) + G := by
    ext i
    by_cases hi : i ∈ Ψ <;> simp [hi]
  rw [h, Λ.map_add_univ, ← sum_subset (subset_univ Ψ.powerset) fun Φ _ hΦ => ?_]
  · refine sum_congr rfl fun Φ hΦ => ?_
    congr 1
    ext i
    by_cases hi : i ∈ Φ
    · simp [hi, mem_powerset.1 hΦ hi]
    · simp [hi]
  · rw [mem_powerset] at hΦ
    obtain ⟨i, hi, hi'⟩ := not_subset.1 hΦ
    exact Λ.map_coord_zero i (by simp [hi, hi'])

end MultilinearMap

namespace AmplitudeRep

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℝ (M i)] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The distance of the result of a noisy circuit from the ideal result** (Gottesman, Section
15.8.3): let `T i` be the noisy and `G i` the ideal operation at the location `i`, and let the
result `Λ` be multilinear in the operations. If the fault paths with `I Φ = 0` have the ideal result
`τ`, the results with `T i - G i` on `Υ` are bounded by `∏_Υ ρ`, and `I` has a representation of
cost `κ`, then the noisy result differs from `τ` by at most `κ`. -/
theorem norm_sub_le_of_multilinear (Λ : (Π i, M i) →ₘₗ[ℝ] E) (T G : ∀ i, M i) {ρ : ι → ℝ} {τ : E}
    {I : Finset ι → ℝ} (hI : ∀ Φ, I Φ = 0 ∨ I Φ = 1) (h0 : I ∅ = 0)
    (hτ : ∀ Φ, I Φ = 0 → ∀ Ψ ⊆ Φ, Λ (Ψ.piecewise T G) = τ)
    (hb : ∀ Υ : Finset ι, ‖Λ (Υ.piecewise (T - G) T)‖ ≤ ∏ i ∈ Υ, ρ i) {κ : ℝ}
    (h : HasRepW ρ univ I κ) : ‖Λ T - τ‖ ≤ κ := by
  set W : Finset ι → E := fun Φ => Λ (Φ.piecewise (T - G) G) with hW
  have hTG : T - G + G = T := sub_add_cancel T G
  have hloc : IsLocallyBounded W ρ := fun Υ => by
    rw [hW, Λ.sum_superset_piecewise, hTG]
    exact hb Υ
  -- the terms of the fault paths inside a fault path with the ideal result
  have hz' : ∀ Φ, I Φ = 0 → ∀ Ψ ⊆ Φ, W Ψ = if Ψ = ∅ then τ else 0 := by
    intro Φ hΦ Ψ
    induction Ψ using Finset.strongInduction with
    | H Ψ ih =>
      intro hΨ
      have h1 := Λ.sum_subset_piecewise (T - G) G Ψ
      rw [hTG, hτ Φ hΦ Ψ hΨ, ← insert_erase (mem_powerset_self Ψ),
        sum_insert (notMem_erase _ _)] at h1
      have h2 : ∑ Ξ ∈ Ψ.powerset.erase Ψ, Λ (Ξ.piecewise (T - G) G) =
          ∑ Ξ ∈ Ψ.powerset.erase Ψ, if Ξ = ∅ then τ else 0 := by
        refine sum_congr rfl fun Ξ hΞ => ?_
        obtain ⟨h3, h4⟩ := mem_erase.1 hΞ
        have h5 := mem_powerset.1 h4
        exact ih Ξ (h5.ssubset_of_ne h3) (h5.trans hΨ)
      rw [h2, sum_ite_eq'] at h1
      by_cases hE : Ψ = ∅
      · subst hE
        simpa [hW] using h1
      · rw [ite_eq_left (mem_erase.2 ⟨fun h => hE h.symm, mem_powerset.2 (empty_subset _)⟩)] at h1
        rw [ite_eq_right hE]
        exact add_eq_right.1 h1
  have hz : ∀ Φ, I Φ = 0 → W Φ = if Φ = ∅ then τ else 0 := fun Φ hΦ => hz' Φ hΦ Φ subset_rfl
  have hsum : Λ T = ∑ Φ, W Φ := by
    have h1 := Λ.sum_superset_piecewise (T - G) G ∅
    rw [hTG, piecewise_empty] at h1
    rw [← h1]
    simp [hW]
  have hsub : Λ T - τ = ∑ Φ, I Φ • W Φ := by
    have h1 : ∀ Φ, W Φ - I Φ • W Φ = if Φ = ∅ then τ else 0 := by
      intro Φ
      rcases hI Φ with h1 | h1
      · rw [h1, zero_smul, sub_zero, hz Φ h1]
      · rw [h1, one_smul, sub_self, ite_eq_right]
        rintro rfl
        exact zero_ne_one (h0.symm.trans h1)
    rw [hsum, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_congr rfl
      fun Φ _ => h1 Φ]
    simp
  rw [hsub]
  exact norm_sum_smul_le_of_hasRepW hloc h

end AmplitudeRep
