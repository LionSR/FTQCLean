/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The VC dimension of halfspaces

A *halfspace* in a real vector space `E` is a set `{x | b ≤ φ x}` with `φ` linear. Halfspaces
*shatter* a family of points `f : ι → E` if every subset of the points is cut out by some
halfspace.

* `Halfspace.not_shattered` (upper bound, via **Radon's theorem**): in a space of dimension `d`,
  no `d + 2` points are shattered. Radon gives a partition `I ⊔ Iᶜ` of the points with
  intersecting convex hulls. A halfspace containing exactly the points of `I` would contain the
  first hull, while its complement (an open halfspace, also convex) contains the second.
* `Halfspace.shattered_pts` (lower bound): the `d + 1` points `0, e₁, …, e_d` of `ℝ^d` are
  shattered.
* `Halfspace.vcDim_le` and `Halfspace.vcDim_pts`: for any finite point configuration
  `v : α → E`, the trace of the halfspaces has VC dimension at most `d + 1`
  (`Finset.vcDim`), with equality for the standard simplex. Together with the repository's
  VC theorems (`FTQCLean.ForMathlib.Combinatorics.EpsilonNet`,
  `FTQCLean.ForMathlib.Combinatorics.AgnosticPAC`) this makes linear classifiers PAC learnable
  with `O(d/ε · log(1/ε))` samples.

## References

* J. Radon, *Mengen konvexer Körper, die einen gemeinsamen Punkt enthalten*, Math. Ann. 83
  (1921).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Cambridge (2014), §9.1.3.
-/

open Finset Module

namespace Halfspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The closed halfspace `{x | b ≤ φ x}`. -/
def H (φ : E →ₗ[ℝ] ℝ) (b : ℝ) : Set E := {x | b ≤ φ x}

/-- Halfspaces shatter the points `f`: every subset is cut out by a halfspace. -/
def Shattered {ι : Type*} (f : ι → E) : Prop :=
  ∀ I : Set ι, ∃ φ : E →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ i, f i ∈ H φ b ↔ i ∈ I

theorem convex_H (φ : E →ₗ[ℝ] ℝ) (b : ℝ) : Convex ℝ (H φ b) :=
  convex_halfSpace_ge φ.isLinear b

theorem convex_compl_H (φ : E →ₗ[ℝ] ℝ) (b : ℝ) : Convex ℝ (H φ b)ᶜ := by
  have : (H φ b)ᶜ = {x | φ x < b} := by ext x; simp [H]
  rw [this]
  exact convex_halfSpace_lt φ.isLinear b

/-- **Radon's theorem rules out shattering `d + 2` points.** -/
theorem not_shattered [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (f : ι → E)
    (hcard : finrank ℝ E + 2 ≤ Fintype.card ι) : ¬ Shattered f := by
  intro hsh
  have hdep : ¬ AffineIndependent ℝ f := fun h => by
    have h1 := h.card_le_finrank_succ
    have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
    omega
  obtain ⟨I, x, hx1, hx2⟩ := Convex.radon_partition hdep
  obtain ⟨φ, b, hφ⟩ := hsh I
  have h1 : convexHull ℝ (f '' I) ⊆ H φ b :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact (hφ i).2 hi) (convex_H φ b)
  have h2 : convexHull ℝ (f '' Iᶜ) ⊆ (H φ b)ᶜ :=
    convexHull_min (by rintro _ ⟨i, hi, rfl⟩; exact fun h => hi ((hφ i).1 h))
      (convex_compl_H φ b)
  exact h2 hx2 (h1 hx1)

/-- The `d + 1` vertices `0, e₁, …, e_d` of the standard simplex in `ℝ^d`. -/
def pts (d : ℕ) : Option (Fin d) → (Fin d → ℝ)
  | none => 0
  | some i => Pi.single i 1

/-- **The standard simplex is shattered by halfspaces.** -/
theorem shattered_pts (d : ℕ) : Shattered (pts d) := by
  classical
  intro I
  set c : Fin d → ℝ := fun i => if some i ∈ I then 1 else -1
  refine ⟨∑ i, c i • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ),
    if none ∈ I then -1 / 2 else 1 / 2, fun j => ?_⟩
  have happ : ∀ x : Fin d → ℝ,
      (∑ i, c i • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)) x = ∑ i, c i * x i := fun x => by
    simp [LinearMap.sum_apply]
  cases j with
  | none =>
    simp only [H, Set.mem_ofPred_eq, happ, pts, Pi.zero_apply, mul_zero, sum_const_zero]
    split_ifs with h <;> norm_num [h]
  | some j =>
    simp only [H, Set.mem_ofPred_eq, happ, pts]
    have : ∑ i, c i * (Pi.single j (1 : ℝ) : Fin d → ℝ) i = c j := by
      simp [Pi.single_apply]
    rw [this]
    simp only [c]
    split_ifs with h1 h2 h2 <;> simp_all <;> norm_num

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The trace of all halfspaces on the finite configuration `v : α → E`. -/
noncomputable def trace (v : α → E) : Finset (Finset α) := by
  classical
  exact univ.powerset.filter fun S => ∃ φ : E →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ a, a ∈ S ↔ v a ∈ H φ b

omit [DecidableEq α] in
theorem mem_trace {v : α → E} {S : Finset α} :
    S ∈ trace v ↔ ∃ φ : E →ₗ[ℝ] ℝ, ∃ b : ℝ, ∀ a, a ∈ S ↔ v a ∈ H φ b := by
  classical
  simp [trace]

/-- **Halfspaces in dimension `d` have VC dimension at most `d + 1`** on every finite point
configuration. -/
theorem vcDim_le [FiniteDimensional ℝ E] (v : α → E) : (trace v).vcDim ≤ finrank ℝ E + 1 := by
  classical
  refine Finset.sup_le fun s hs => ?_
  by_contra hlt
  push Not at hlt
  have hsh := mem_shatterer.1 hs
  refine not_shattered (fun i : s => v i) (by rw [Fintype.card_coe]; omega) fun I => ?_
  obtain ⟨u, hu, hsu⟩ := hsh (t := s.filter fun a => ∃ h : a ∈ s, (⟨a, h⟩ : s) ∈ I)
    (filter_subset _ _)
  obtain ⟨φ, b, hφ⟩ := mem_trace.1 hu
  refine ⟨φ, b, fun i => ?_⟩
  rw [← hφ]
  have : i.val ∈ s ∩ u ↔ i.val ∈ s.filter fun a => ∃ h : a ∈ s, (⟨a, h⟩ : s) ∈ I := by rw [hsu]
  simp only [mem_inter, mem_filter, i.property, true_and, Subtype.coe_eta, exists_prop] at this
  exact this

/-- **The bound is attained**: on the standard simplex of `ℝ^d` the trace of the halfspaces has
VC dimension exactly `d + 1`. -/
theorem vcDim_pts (d : ℕ) : (trace (pts d)).vcDim = d + 1 := by
  classical
  refine le_antisymm ((vcDim_le (pts d)).trans (by simp)) ?_
  have hsh : (trace (pts d)).Shatters univ := fun t _ => by
    obtain ⟨φ, b, hφ⟩ := shattered_pts d {i | i ∈ t}
    exact ⟨t, mem_trace.2 ⟨φ, b, fun a => (hφ a).symm⟩, univ_inter t⟩
  simpa using hsh.card_le_vcDim

end Halfspace
