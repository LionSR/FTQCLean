/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace
import FTQCLean.Binary.F2

/-!
# Two classical code constructions: parity extension and Construction X

* **Parity extension.** Appending the coordinate `-∑ x_i` to every word of `C` gives a code of the
  same dimension whose words have coordinate sum zero. Over `𝔽₂`, a code with odd minimum
  distance `d` extends to one with minimum distance at least `d + 1` and only even weights (for
  example, Hamming `[7, 4, 3]` becomes `[8, 4, 4]`).
* **Construction X** (Sloane–Reddy–Chen). If `C₂ ⊆ C₁` have distances `d₂ > d₁`, and an auxiliary
  code `C_a` of dimension `k₁ - k₂` has distance `d_a`, then appending to `x ∈ C₁` the image of
  its class in `C₁ / C₂` under an isomorphism with `C_a` gives a code of dimension `k₁` and
  distance at least `min(d₂, d₁ + d_a)`.

## Main results

* `LinearCode.parityExtend`, `LinearCode.finrank_parityExtend`,
  `LinearCode.sum_eq_zero_of_mem_parityExtend`, `LinearCode.hammingNorm_parityMap`,
  `LinearCode.le_hammingNorm_parityExtend_binary`, `LinearCode.even_hammingNorm_parityExtend`.
* `LinearCode.constructionX`, `LinearCode.finrank_constructionX`,
  `LinearCode.le_hammingNorm_constructionX`, `LinearCode.exists_constructionX_map`.
-/

open Finset Module

namespace LinearCode

variable {K ι κ : Type*} [Field K]

/-! ### Parity extension -/

section Parity

variable [Fintype ι]

/-- Appending the coordinate `-∑ x_i`. -/
def parityMap : (ι → K) →ₗ[K] (Option ι → K) where
  toFun x o := Option.elim o (-∑ i, x i) x
  map_add' x y := by
    funext o
    cases o
    · simp [Finset.sum_add_distrib, add_comm]
    · simp
  map_smul' c x := by
    funext o
    cases o
    · simp [Finset.mul_sum]
    · simp

@[simp] theorem parityMap_none (x : ι → K) : parityMap x none = -∑ i, x i := rfl

@[simp] theorem parityMap_some (x : ι → K) (i : ι) : parityMap x (some i) = x i := rfl

theorem parityMap_injective : Function.Injective (parityMap : (ι → K) →ₗ[K] _) :=
  fun x y h => funext fun i => by simpa using congrFun h (some i)

/-- The parity-extended code. -/
def parityExtend (C : LinearCode K ι) : LinearCode K (Option ι) := C.map parityMap

theorem finrank_parityExtend (C : LinearCode K ι) :
    finrank K (parityExtend C) = finrank K C :=
  (Submodule.equivMapOfInjective _ parityMap_injective _).finrank_eq.symm

/-- Every word of the parity-extended code has coordinate sum zero. -/
theorem sum_eq_zero_of_mem_parityExtend {C : LinearCode K ι} {y : Option ι → K}
    (hy : y ∈ parityExtend C) : ∑ o, y o = 0 := by
  obtain ⟨x, -, rfl⟩ := hy
  rw [Fintype.sum_option, parityMap_none]
  simp

variable [DecidableEq K]

theorem hammingNorm_parityMap (x : ι → K) :
    hammingNorm (parityMap x) = hammingNorm x + if ∑ i, x i = 0 then 0 else 1 := by
  classical
  have h1 : hammingNorm (parityMap x) = (if -∑ i, x i ≠ 0 then 1 else 0) + hammingNorm x := by
    simp only [hammingNorm, Finset.card_filter, Fintype.sum_option, parityMap_none,
      parityMap_some]
    congr
  rw [h1, add_comm]
  by_cases h : ∑ i, x i = 0 <;> simp [h]

/-- Over `𝔽₂` the coordinate sum is the parity of the weight. -/
theorem sum_eq_hammingNorm (x : ι → ZMod 2) : ∑ i, x i = (hammingNorm x : ZMod 2) := by
  classical
  rw [← Finset.sum_filter_ne_zero, hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := (Finset.mem_filter.1 hi).2
  revert h
  generalize x i = a
  revert a
  decide

theorem sum_ne_zero_iff_odd (x : ι → ZMod 2) : ∑ i, x i ≠ 0 ↔ Odd (hammingNorm x) := by
  rw [sum_eq_hammingNorm, Ne, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]

/-- **Binary parity extension raises an odd distance.** If every nonzero word of a binary code
has weight at least `d` with `d` odd, every nonzero word of the extended code has weight at least
`d + 1`. -/
theorem le_hammingNorm_parityExtend_binary {C : LinearCode (ZMod 2) ι} {d : ℕ} (hd : Odd d)
    (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {y : Option ι → ZMod 2}
    (hy : y ∈ parityExtend C) (hy0 : y ≠ 0) : d + 1 ≤ hammingNorm y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  have h := hC x hx hx0
  rw [hammingNorm_parityMap]
  rcases Nat.lt_or_ge d (hammingNorm x) with hlt | hle
  · split_ifs <;> omega
  · have heq : hammingNorm x = d := le_antisymm hle h
    have hodd : ∑ i, x i ≠ 0 := (sum_ne_zero_iff_odd x).2 (heq ▸ hd)
    simp only [hodd, ↓reduceIte]
    omega

/-- Every word of a binary parity-extended code has even weight. -/
theorem even_hammingNorm_parityExtend {C : LinearCode (ZMod 2) ι} {y : Option ι → ZMod 2}
    (hy : y ∈ parityExtend C) : Even (hammingNorm y) := by
  have h := sum_eq_zero_of_mem_parityExtend hy
  rw [sum_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even] at h
  exact h

end Parity

/-! ### Construction X -/

section ConstructionX

/-- The map `x ↦ (x | ψ x)`. -/
def appendMap (ψ : (ι → K) →ₗ[K] (κ → K)) : (ι → K) →ₗ[K] (ι ⊕ κ → K) where
  toFun x := Sum.elim x (ψ x)
  map_add' x y := by
    funext j
    cases j <;> simp
  map_smul' c x := by
    funext j
    cases j <;> simp

@[simp] theorem appendMap_inl (ψ : (ι → K) →ₗ[K] (κ → K)) (x : ι → K) (i : ι) :
    appendMap ψ x (Sum.inl i) = x i := rfl

@[simp] theorem appendMap_inr (ψ : (ι → K) →ₗ[K] (κ → K)) (x : ι → K) (k : κ) :
    appendMap ψ x (Sum.inr k) = ψ x k := rfl

theorem appendMap_injective (ψ : (ι → K) →ₗ[K] (κ → K)) : Function.Injective (appendMap ψ) :=
  fun x y h => funext fun i => by simpa [appendMap] using congrFun h (Sum.inl i)

/-- **Construction X**: the words `(x | ψ x)` for `x ∈ C₁`. -/
def constructionX (C₁ : LinearCode K ι) (ψ : (ι → K) →ₗ[K] (κ → K)) : LinearCode K (ι ⊕ κ) :=
  C₁.map (appendMap ψ)

theorem finrank_constructionX (C₁ : LinearCode K ι) (ψ : (ι → K) →ₗ[K] (κ → K)) :
    finrank K (constructionX C₁ ψ) = finrank K C₁ :=
  (Submodule.equivMapOfInjective _ (appendMap_injective ψ) _).finrank_eq.symm

variable [Fintype ι] [Fintype κ] [DecidableEq K]

theorem hammingNorm_appendMap (ψ : (ι → K) →ₗ[K] (κ → K)) (x : ι → K) :
    hammingNorm (appendMap ψ x) = hammingNorm x + hammingNorm (ψ x) := by
  classical
  simp only [hammingNorm]
  rw [← Finset.card_disjSum]
  congr 1
  ext j
  cases j <;> simp

/-- **The distance of Construction X.** Suppose `ψ` maps `C₁` into `C_a`, vanishes on `x ∈ C₁`
exactly when `x ∈ C₂`, and the nonzero words of `C₁`, `C₂`, `C_a` have weights at least `d₁`,
`d₂`, `d_a`. Then the nonzero words of `constructionX C₁ ψ` have weight at least
`min(d₂, d₁ + d_a)`. -/
theorem le_hammingNorm_constructionX {C₁ C₂ : LinearCode K ι} {Ca : LinearCode K κ}
    {ψ : (ι → K) →ₗ[K] (κ → K)} (hψ : ∀ x ∈ C₁, ψ x ∈ Ca) (hker : ∀ x ∈ C₁, ψ x = 0 → x ∈ C₂)
    {d₁ d₂ da : ℕ} (h₁ : ∀ x ∈ C₁, x ≠ 0 → d₁ ≤ hammingNorm x)
    (h₂ : ∀ x ∈ C₂, x ≠ 0 → d₂ ≤ hammingNorm x) (ha : ∀ z ∈ Ca, z ≠ 0 → da ≤ hammingNorm z)
    {y : ι ⊕ κ → K} (hy : y ∈ constructionX C₁ ψ) (hy0 : y ≠ 0) :
    min d₂ (d₁ + da) ≤ hammingNorm y := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx0 : x ≠ 0 := fun h => hy0 (by rw [h, map_zero])
  rw [hammingNorm_appendMap]
  by_cases hψ0 : ψ x = 0
  · have := h₂ x (hker x hx hψ0) hx0
    omega
  · have := h₁ x hx hx0
    have := ha _ (hψ x hx) hψ0
    omega

omit [Fintype ι] [Fintype κ] [DecidableEq K] in
/-- **Existence of the Construction X map.** If `C₂ ≤ C₁` and `dim C_a = dim C₁ - dim C₂`, there
is a linear map `ψ` sending `C₁` into `C_a` whose kernel on `C₁` is `C₂`. -/
theorem exists_constructionX_map [Finite ι] [Finite κ] {C₁ C₂ : LinearCode K ι}
    {Ca : LinearCode K κ} (h : C₂ ≤ C₁) (hdim : finrank K Ca + finrank K C₂ = finrank K C₁) :
    ∃ ψ : (ι → K) →ₗ[K] (κ → K), (∀ x ∈ C₁, ψ x ∈ Ca) ∧ (∀ x ∈ C₁, ψ x = 0 → x ∈ C₂) := by
  set P : Submodule K C₁ := C₂.comap C₁.subtype
  have hP : finrank K P = finrank K C₂ := by
    have e : P ≃ₗ[K] C₂ :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun y => ⟨⟨y.val, h y.property⟩, y.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hQ : finrank K (C₁ ⧸ P) = finrank K Ca := by
    have := Submodule.finrank_quotient_add_finrank P
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hQ
  let f : C₁ →ₗ[K] (κ → K) := Ca.subtype ∘ₗ e.toLinearMap ∘ₗ P.mkQ
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend f
  have hψx : ∀ x (hx : x ∈ C₁), ψ x = f ⟨x, hx⟩ := fun x hx => by
    rw [← hψ]
    rfl
  refine ⟨ψ, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [hψx x hx]
    exact (e (P.mkQ ⟨x, hx⟩)).property
  · rw [hψx x hx] at h0
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero, LinearEquiv.coe_toLinearMap, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0

end ConstructionX

end LinearCode
