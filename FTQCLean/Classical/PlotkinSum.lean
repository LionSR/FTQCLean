/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual

/-!
# The Plotkin `(u | u + v)` construction

For linear codes `C₁, C₂ ⊆ K^n`, the code
`C₁ ⊕_P C₂ = {(u | u + v) : u ∈ C₁, v ∈ C₂} ⊆ K^{2n}`
has dimension `k₁ + k₂` and minimum distance at least `min(2 d₁, d₂)`. The Reed–Muller codes are
built this way: `R(r + 1, m + 1) = R(r + 1, m) ⊕_P R(r, m)`.

Its dual is again a Plotkin-type code:
`(C₁ ⊕_P C₂)^⊥ = {(x | y) : x + y ∈ C₁^⊥, y ∈ C₂^⊥}`.

## Main results

* `LinearCode.plotkin`, `LinearCode.mem_plotkin`.
* `LinearCode.finrank_plotkin`: `dim = k₁ + k₂`.
* `LinearCode.le_hammingNorm_plotkin`: nonzero words have weight `≥ min(2 d₁, d₂)`.
* `LinearCode.mem_dual_plotkin`: the description of the dual.
-/

open Finset Module

namespace LinearCode

variable {K ι : Type*} [Field K]

/-- The encoding map `(u, v) ↦ (u | u + v)`. -/
def plotkinMap : (ι → K) × (ι → K) →ₗ[K] (ι ⊕ ι → K) where
  toFun p := Sum.elim p.1 (p.1 + p.2)
  map_add' p q := by
    funext j
    cases j
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Sum.elim_inr, Pi.add_apply]
      ring
  map_smul' c p := by
    funext j
    cases j
    · simp
    · simp [mul_add]

@[simp] theorem plotkinMap_inl (p : (ι → K) × (ι → K)) (i : ι) :
    plotkinMap p (Sum.inl i) = p.1 i := rfl

@[simp] theorem plotkinMap_inr (p : (ι → K) × (ι → K)) (i : ι) :
    plotkinMap p (Sum.inr i) = p.1 i + p.2 i := rfl

theorem plotkinMap_injective : Function.Injective (plotkinMap : (ι → K) × (ι → K) →ₗ[K] _) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hu : u = u' := funext fun i => by simpa using congrFun h (Sum.inl i)
  subst hu
  have hv : v = v' := funext fun i => by simpa using congrFun h (Sum.inr i)
  rw [hv]

/-- The Plotkin sum `C₁ ⊕_P C₂ = {(u | u + v) : u ∈ C₁, v ∈ C₂}`. -/
def plotkin (C₁ C₂ : LinearCode K ι) : LinearCode K (ι ⊕ ι) :=
  (C₁.prod C₂).map plotkinMap

theorem mem_plotkin {C₁ C₂ : LinearCode K ι} {x : ι ⊕ ι → K} :
    x ∈ plotkin C₁ C₂ ↔
      ∃ u ∈ C₁, ∃ v ∈ C₂, ∀ i, x (Sum.inl i) = u i ∧ x (Sum.inr i) = u i + v i := by
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨u, hu, v, hv, fun i => ⟨rfl, rfl⟩⟩
  · rintro ⟨u, hu, v, hv, h⟩
    refine ⟨(u, v), ⟨hu, hv⟩, funext fun j => ?_⟩
    cases j with
    | inl i => exact (h i).1.symm
    | inr i => exact (h i).2.symm

/-- **Dimension of the Plotkin sum.** `dim (C₁ ⊕_P C₂) = dim C₁ + dim C₂`. -/
theorem finrank_plotkin [Finite ι] (C₁ C₂ : LinearCode K ι) :
    finrank K (plotkin C₁ C₂) = finrank K C₁ + finrank K C₂ := by
  rw [plotkin, ← (Submodule.equivMapOfInjective _ plotkinMap_injective _).finrank_eq,
    (Submodule.prodEquiv C₁ C₂).finrank_eq, Module.finrank_prod]

variable [Fintype ι] [DecidableEq K]

theorem hammingNorm_plotkinMap (u v : ι → K) :
    hammingNorm (plotkinMap (u, v)) = hammingNorm u + hammingNorm (u + v) := by
  classical
  simp only [hammingNorm]
  rw [← Finset.card_disjSum]
  congr 1
  ext j
  cases j <;> simp

/-- **Distance of the Plotkin sum.** If every nonzero word of `C₁` has weight at least `d₁` and
every nonzero word of `C₂` has weight at least `d₂`, then every nonzero word of `C₁ ⊕_P C₂` has
weight at least `min(2 d₁, d₂)`. -/
theorem le_hammingNorm_plotkin {C₁ C₂ : LinearCode K ι} {d₁ d₂ : ℕ}
    (h₁ : ∀ u ∈ C₁, u ≠ 0 → d₁ ≤ hammingNorm u) (h₂ : ∀ v ∈ C₂, v ≠ 0 → d₂ ≤ hammingNorm v)
    {x : ι ⊕ ι → K} (hx : x ∈ plotkin C₁ C₂) (hx0 : x ≠ 0) :
    min (2 * d₁) d₂ ≤ hammingNorm x := by
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ := hx
  rw [hammingNorm_plotkinMap]
  by_cases hv0 : v = 0
  · subst hv0
    have hu0 : u ≠ 0 := fun h => hx0 (by subst h; exact map_zero _)
    have := h₁ u hu hu0
    rw [add_zero]
    omega
  · have h := h₂ v hv hv0
    have htri : hammingNorm v ≤ hammingNorm u + hammingNorm (u + v) := by
      have := hammingNorm_add_le (-u) (u + v)
      rwa [neg_add_cancel_left, hammingNorm_neg] at this
    omega

omit [DecidableEq K] in
/-- **The dual of the Plotkin sum.** `(x | y) ∈ (C₁ ⊕_P C₂)^⊥` if and only if `x + y ∈ C₁^⊥` and
`y ∈ C₂^⊥`. -/
theorem mem_dual_plotkin {C₁ C₂ : LinearCode K ι} {z : ι ⊕ ι → K} :
    z ∈ (plotkin C₁ C₂).dual ↔
      (fun i => z (Sum.inl i) + z (Sum.inr i)) ∈ C₁.dual ∧ (fun i => z (Sum.inr i)) ∈ C₂.dual := by
  have key : ∀ u v : ι → K, plotkinMap (u, v) ⬝ᵥ z =
      u ⬝ᵥ (fun i => z (Sum.inl i) + z (Sum.inr i)) + v ⬝ᵥ (fun i => z (Sum.inr i)) := by
    intro u v
    simp only [dotProduct, Fintype.sum_sum_type, plotkinMap_inl, plotkinMap_inr,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [mem_dual]
  constructor
  · intro h
    refine ⟨fun u hu => ?_, fun v hv => ?_⟩
    · have := h _ ⟨(u, 0), ⟨hu, C₂.zero_mem⟩, rfl⟩
      rwa [key, zero_dotProduct, add_zero] at this
    · have := h _ ⟨(0, v), ⟨C₁.zero_mem, hv⟩, rfl⟩
      rwa [key, zero_dotProduct, zero_add] at this
  · rintro ⟨h1, h2⟩ x ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    rw [key, h1 u hu, h2 v hv, add_zero]

end LinearCode
