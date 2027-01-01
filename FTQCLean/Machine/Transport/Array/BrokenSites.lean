/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Operations

/-!
# Relocating a qubit after a rank-one operation

A pure trajectory may include arbitrary local instruments. At the sites
marked in a layer, a rank-one Kraus operator breaks entanglement. Across
a spatial cut those outputs may freely switch sides. This is a statement
about individual Kraus vectors, so the probabilities of their outcomes
and any subsequent classical control are irrelevant here.
-/

open Finset Matrix ManyBody
open scoped ComplexOrder

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {i : A}
  {j : A → F2} {ψ φ χ : (A → F2) → ℂ}

omit [Fintype A] in
private theorem cutRank_free_union [Finite A] (S D : Finset A) (hd : Disjoint S D)
    (h : ∀ i ∈ S, cutRank {i} ψ ≤ 1) : cutRank (S ∪ D) ψ ≤ cutRank D ψ := by
  let := Fintype.ofFinite A
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at hd
    have hd' : Disjoint {i} (S ∪ D) := by simp [hi, hd.1]
    have hle : cutRank ({i} ∪ (S ∪ D)) ψ ≤ cutRank {i} ψ * cutRank (S ∪ D) ψ := by
      let v : EuclideanSpace ℂ (A → F2) := WithLp.toLp 2 ψ
      have he (U : Finset A) :
          (regionMatrix (vecMulVec ψ (star ψ)) U).rank = cutRank U ψ :=
        rank_regionState_eq_cutRank (X := fun _ => F2) v U
      rw [← he, ← he, ← he]
      exact rank_regionMatrix_union_le _ (posSemidef_vecMulVec_self_star _) _ _ hd'
    rw [insert_union, ← singleton_union]
    exact hle.trans ((Nat.mul_le_mul (h i (mem_insert_self ..))
      (ih hd.2 fun a ha => h a (mem_insert_of_mem ha))).trans_eq (one_mul _))

/-- A local intervention with entanglement-breaking outcomes on at
least the flagged sites. Only Schmidt ranks along the actual trajectory
enter the definition. The zero vector is allowed. -/
structure SiteStep (j : A → F2) (ψ φ : (A → F2) → ℂ) : Prop where
  contracts : ∀ D, cutRank D φ ≤ cutRank D ψ
  breaks : ∀ i, j i ≠ 0 → cutRank {i} φ ≤ 1

namespace SiteStep

omit [Fintype A] in
theorem refl (ψ : (A → F2) → ℂ) : SiteStep 0 ψ ψ :=
  ⟨fun _ => le_rfl, fun _ hi => False.elim (hi rfl)⟩

omit [Fintype A] in
theorem trans {k : A → F2} (h : SiteStep j ψ φ) (h' : SiteStep k φ χ)
    {l : A → F2} (hl : ∀ i, l i ≠ 0 → j i ≠ 0 ∨ k i ≠ 0) :
    SiteStep l ψ χ := by
  refine ⟨fun D => (h'.contracts D).trans (h.contracts D), fun i hi => ?_⟩
  rcases hl i hi with hj | hk
  · exact (h'.contracts _).trans (h.breaks i hj)
  exact h'.breaks i hk

/-- An arbitrary one-site branch operation, including normalization
by a scalar chosen after observing the outcome. -/
theorem single {K : Matrix (A → F2) (A → F2) ℂ} (hK : K.IsSupportedOn {i})
    (ψ : (A → F2) → ℂ) : SiteStep 0 ψ (K *ᵥ ψ) := by
  refine ⟨fun D => cutRank_mulVec_le_of_mem_supportedOperators (S := {i}) hK ?_ ψ,
    fun _ hi => False.elim (hi rfl)⟩
  by_cases hi : i ∈ D <;> simp [hi]

/-- A local measure-and-prepare trajectory. Use one rank-one matrix
per outcome of any entanglement-breaking qubit channel and iterate
`trans` to flag several sites. -/
theorem refresh (i : A)
    {M : Matrix (RegionConfig (fun _ : A => F2) {i}) (RegionConfig (fun _ : A => F2) {i}) ℂ}
    (hM : M.rank ≤ 1) (ψ : (A → F2) → ℂ) :
    SiteStep (Pi.single i 1) ψ (place {i} M *ᵥ ψ) := by
  refine ⟨(single (i := i) (place_mem_supportedOperators M) ψ).contracts, ?_⟩
  intro a ha
  obtain rfl : a = i := by by_contra h; exact ha (Pi.single_eq_of_ne h _)
  rw [cutRank, cutMatrix_mulVec_of_cutOperator_eq_kronecker (cutOperator_place M)]
  exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans hM)

/-- No communication cost for arbitrary changes in the placement of
the broken wires. -/
theorem relocate (h : SiteStep j ψ φ) {p q : A → Point}
    (hpq : ∀ i, j i = 0 → p i = q i) (U : Finset Point) :
    cutRank (sites q U) φ ≤ cutRank (sites p U) ψ := by
  let S := sites p U
  let T := sites q U
  have h₁ : ∀ i ∈ T \ S, cutRank {i} φ ≤ 1 := by
    intro i hi
    apply h.breaks
    intro hz
    simp [S, T, hpq i hz] at hi
  have h₂ : ∀ i ∈ S \ T, cutRank {i} φ ≤ 1 := by
    intro i hi
    apply h.breaks
    intro hz
    simp [S, T, hpq i hz] at hi
  have hu := cutRank_free_union _ _ (disjoint_sdiff_inter T S) h₁
  rw [sdiff_union_inter] at hu
  have hd : Disjoint (S \ T) Sᶜ :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp hj) (mem_sdiff.mp hi).1
  have he : S \ T ∪ Sᶜ = (T ∩ S)ᶜ := by ext; simp; tauto
  have hv := cutRank_free_union _ _ hd h₂
  rw [he, cutRank_compl, cutRank_compl] at hv
  exact hu.trans (hv.trans (h.contracts _))

end SiteStep

end AtomArray.Transport
