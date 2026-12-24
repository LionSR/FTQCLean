/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import FTQCLean.Classical.Linear

/-!
# Tensor product codes

The *product* (tensor) code `C₁ ⊗ C₂` of linear codes `C₁ ≤ K^ι₁` and `C₂ ≤ K^ι₂` consists of
the arrays `x : ι₁ × ι₂ → K` all of whose rows lie in `C₂` and all of whose columns lie in `C₁`.
Product codes are the oldest way of building long codes from short ones (Elias 1954), and their
local structure is what quantum Tanner codes and the good qLDPC codes of Panteleev–Kalachev are
built from.

## Main results

* `LinearCode.hammingNorm_eq_sum_rows`: the weight of an array is the sum of its row weights.
* `LinearCode.mul_le_hammingNorm_of_mem_productCode`: every nonzero codeword of `C₁ ⊗ C₂` has
  weight at least `d₁ d₂`.
* `LinearCode.hammingNorm_tensor`: the array `a ⊗ b` has weight `|a| |b|`, so the bound is
  attained (`LinearCode.minDist_productCode`: `d(C₁ ⊗ C₂) = d₁ d₂`).
* `LinearCode.finrank_productCode`: `dim (C₁ ⊗ C₂) = dim C₁ · dim C₂`. Writing every row in a
  basis of `C₂` identifies `C₁ ⊗ C₂` with `dim C₂` copies of `C₁`.

## References

* P. Elias, *Error-free coding*, Trans. IRE PGIT 4 (1954) 29–37.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, Ch. 18, §2.
-/

open Finset

namespace LinearCode

variable {K ι₁ ι₂ : Type*} [Field K]

/-- The row `i` of an array. -/
def row (x : ι₁ × ι₂ → K) (i : ι₁) : ι₂ → K := fun j => x (i, j)

/-- The column `j` of an array. -/
def col (x : ι₁ × ι₂ → K) (j : ι₂) : ι₁ → K := fun i => x (i, j)

/-- The tensor product code: arrays whose rows lie in `C₂` and whose columns lie in `C₁`. -/
def productCode (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) : LinearCode K (ι₁ × ι₂) where
  carrier := {x | (∀ i, row x i ∈ C₂) ∧ ∀ j, col x j ∈ C₁}
  add_mem' hx hy := ⟨fun i => C₂.add_mem (hx.1 i) (hy.1 i), fun j => C₁.add_mem (hx.2 j) (hy.2 j)⟩
  zero_mem' := ⟨fun _ => C₂.zero_mem, fun _ => C₁.zero_mem⟩
  smul_mem' c _ hx := ⟨fun i => C₂.smul_mem c (hx.1 i), fun j => C₁.smul_mem c (hx.2 j)⟩

theorem mem_productCode {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {x : ι₁ × ι₂ → K} :
    x ∈ productCode C₁ C₂ ↔ (∀ i, row x i ∈ C₂) ∧ ∀ j, col x j ∈ C₁ := Iff.rfl

/-- The array `(a ⊗ b) (i, j) = a i * b j`. -/
def tensor (a : ι₁ → K) (b : ι₂ → K) : ι₁ × ι₂ → K := fun p => a p.1 * b p.2

theorem tensor_mem_productCode {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {a : ι₁ → K}
    {b : ι₂ → K} (ha : a ∈ C₁) (hb : b ∈ C₂) : tensor a b ∈ productCode C₁ C₂ := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have : row (tensor a b) i = a i • b := by funext j; simp [row, tensor]
    rw [this]
    exact C₂.smul_mem _ hb
  · have : col (tensor a b) j = b j • a := by funext i; simp [col, tensor, mul_comm]
    rw [this]
    exact C₁.smul_mem _ ha

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq K]

/-- The weight of an array is the sum of the weights of its rows. -/
theorem hammingNorm_eq_sum_rows (x : ι₁ × ι₂ → K) :
    hammingNorm x = ∑ i, hammingNorm (row x i) := by
  unfold hammingNorm row
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]

/-- The weight of `a ⊗ b` is the product of the weights. -/
theorem hammingNorm_tensor (a : ι₁ → K) (b : ι₂ → K) :
    hammingNorm (tensor a b) = hammingNorm a * hammingNorm b := by
  rw [hammingNorm_eq_sum_rows]
  have : ∀ i, hammingNorm (row (tensor a b) i) = if a i ≠ 0 then hammingNorm b else 0 := by
    intro i
    split_ifs with h
    · unfold hammingNorm row tensor
      congr 1
      ext j
      simp [h]
    · rw [not_not] at h
      have : row (tensor a b) i = 0 := by funext j; simp [row, tensor, h]
      rw [this, hammingNorm_zero]
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

/-- **Distance of product codes**: if nonzero codewords of `C₁` and `C₂` have weight at least
`d₁` and `d₂`, nonzero codewords of `C₁ ⊗ C₂` have weight at least `d₁ d₂`. A nonzero entry
gives a nonzero column, with at least `d₁` nonzero entries, each in a nonzero row. -/
theorem mul_le_hammingNorm_of_mem_productCode {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {d₁ d₂ : ℕ} (h₁ : ∀ a ∈ C₁, a ≠ 0 → d₁ ≤ hammingNorm a)
    (h₂ : ∀ b ∈ C₂, b ≠ 0 → d₂ ≤ hammingNorm b) {x : ι₁ × ι₂ → K}
    (hx : x ∈ productCode C₁ C₂) (hx0 : x ≠ 0) : d₁ * d₂ ≤ hammingNorm x := by
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.1 hx0
  have hcol : col x j₀ ≠ 0 := fun h => hij (congrFun h i₀)
  have hR := h₁ _ (hx.2 j₀) hcol
  rw [hammingNorm_eq_sum_rows]
  calc d₁ * d₂ ≤ hammingNorm (col x j₀) * d₂ := Nat.mul_le_mul_right _ hR
    _ = ∑ i ∈ {i | col x j₀ i ≠ 0}, d₂ := by
        rw [Finset.sum_const, smul_eq_mul]; rfl
    _ ≤ ∑ i ∈ {i | col x j₀ i ≠ 0}, hammingNorm (row x i) := by
        refine Finset.sum_le_sum fun i hi => h₂ _ (hx.1 i) ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact fun h => hi (congrFun h j₀)
    _ ≤ ∑ i, hammingNorm (row x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- The distance of `C₁ ⊗ C₂` is the product of the distances, for nonzero codes. -/
theorem minDist_productCode (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) (h₁ : C₁ ≠ ⊥)
    (h₂ : C₂ ≠ ⊥) :
    ClassicalCode.minDist (productCode C₁ C₂ : Set (ι₁ × ι₂ → K)) =
      ClassicalCode.minDist (C₁ : Set (ι₁ → K)) * ClassicalCode.minDist (C₂ : Set (ι₂ → K)) := by
  obtain ⟨a, ha, ha0, hda⟩ := exists_hammingNorm_eq_minDist C₁ h₁
  obtain ⟨b, hb, hb0, hdb⟩ := exists_hammingNorm_eq_minDist C₂ h₂
  rw [hda, hdb]
  apply le_antisymm
  · have hab : tensor a b ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
      intro h
      have := congrFun h (i, j)
      simp only [tensor, Pi.zero_apply, mul_eq_zero] at this
      tauto
    have := minDist_le_hammingNorm _ (tensor_mem_productCode ha hb) hab
    rw [hammingNorm_tensor] at this
    exact_mod_cast this
  · have key := (natCast_le_minDist_iff (productCode C₁ C₂)
      (d := hammingNorm a * hammingNorm b)).2 fun x hx hx0 =>
      mul_le_hammingNorm_of_mem_productCode
        (fun a' ha' ha'0 => by
          have := minDist_le_hammingNorm C₁ ha' ha'0
          rw [hda] at this
          exact_mod_cast this)
        (fun b' hb' hb'0 => by
          have := minDist_le_hammingNorm C₂ hb' hb'0
          rw [hdb] at this
          exact_mod_cast this) hx hx0
    exact_mod_cast key

/-! ### Dimension -/

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq K] in
/-- Build an array from `k` codewords of `C₁` and a linear map `β : K^k → K^ι₂`: row `i` is
`β` applied to the `i`-th entries of the codewords. -/
private theorem exists_prodMap {k : ℕ} (C₁ : LinearCode K ι₁) (β : (Fin k → K) →ₗ[K] (ι₂ → K)) :
    ∃ Φ : (Fin k → C₁) →ₗ[K] (ι₁ × ι₂ → K),
      ∀ c p, Φ c p = β (fun q => (c q : ι₁ → K) p.1) p.2 := by
  refine ⟨{ toFun := fun c p => β (fun q => (c q : ι₁ → K) p.1) p.2
            map_add' := fun c c' => ?_
            map_smul' := fun a c => ?_ }, fun _ _ => rfl⟩
  · funext p
    have : (fun q => ((c + c') q : ι₁ → K) p.1) =
        (fun q => (c q : ι₁ → K) p.1) + fun q => (c' q : ι₁ → K) p.1 := by
      funext q; simp
    change β (fun q => ((c + c') q : ι₁ → K) p.1) p.2 = _
    rw [this, map_add]
    rfl
  · funext p
    have : (fun q => ((a • c) q : ι₁ → K) p.1) = a • fun q => (c q : ι₁ → K) p.1 := by
      funext q; simp
    change β (fun q => ((a • c) q : ι₁ → K) p.1) p.2 = _
    rw [this, map_smul]
    rfl

omit [Fintype ι₁] [Fintype ι₂] [DecidableEq K] in
/-- **Dimension of product codes**: `dim (C₁ ⊗ C₂) = dim C₁ · dim C₂`. -/
theorem finrank_productCode [Finite ι₁] [Finite ι₂] (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    Module.finrank K (productCode C₁ C₂) =
      Module.finrank K C₁ * Module.finrank K C₂ := by
  classical
  have := Fintype.ofFinite ι₂
  set k := Module.finrank K C₂
  -- an injective parametrisation `β : K^k → K^ι₂` of `C₂` and a left inverse `g`
  let e : (Fin k → K) ≃ₗ[K] C₂ := (Module.finBasis K C₂).equivFun.symm
  let β : (Fin k → K) →ₗ[K] (ι₂ → K) := C₂.subtype ∘ₗ e.toLinearMap
  have hβinj : Function.Injective β :=
    C₂.injective_subtype.comp e.injective
  have hβrange : ∀ y, β y ∈ C₂ := fun y => (e y).property
  have hβsurj : ∀ b ∈ C₂, ∃ y, β y = b := fun b hb => ⟨e.symm ⟨b, hb⟩, by simp [β]⟩
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective β
    (LinearMap.ker_eq_bot.2 hβinj)
  have hgβ : ∀ y, g (β y) = y := fun y => congrArg (· y) hg
  obtain ⟨Φ, hΦ⟩ := exists_prodMap C₁ β
  have hΦinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext q
    apply Subtype.ext
    funext i
    have hrow : β (fun q => (c q : ι₁ → K) i) = 0 := by
      funext j
      have := congrFun hc (i, j)
      rw [hΦ] at this
      exact this
    have := hβinj (hrow.trans (map_zero β).symm)
    exact congrFun this q
  have hrange : LinearMap.range Φ = productCode C₁ C₂ := by
    apply le_antisymm
    · rintro x ⟨c, rfl⟩
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have : row (Φ c) i = β (fun q => (c q : ι₁ → K) i) := by
          funext j; rw [row, hΦ]
        rw [this]
        exact hβrange _
      · -- column `j` is a combination of the codewords `c q`
        have : col (Φ c) j = ∑ q, (β (Pi.single q 1) j) • (c q : ι₁ → K) := by
          funext i
          rw [col, hΦ]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          conv_lhs => rw [show (fun q => (c q : ι₁ → K) i) =
            ∑ q, (c q : ι₁ → K) i • Pi.single q 1 from by
              funext q'; simp [Finset.sum_apply, Pi.single_apply]]
          rw [map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun q _ => mul_comm _ _
        rw [this]
        exact C₁.sum_mem fun q _ => C₁.smul_mem _ (c q).property
    · intro x hx
      -- the coordinates of every row, read off with `g`, are columns of `C₁`
      let c : Fin k → C₁ := fun q => ⟨fun i => g (row x i) q, by
        have : (fun i => g (row x i) q) = ∑ j, (g (Pi.single j 1) q) • col x j := by
          funext i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
          conv_lhs => rw [show row x i = ∑ j, x (i, j) • Pi.single j 1 from by
            funext j'; simp [row, Finset.sum_apply, Pi.single_apply]]
          rw [map_sum]
          simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [this]
        exact C₁.sum_mem fun j _ => C₁.smul_mem _ (hx.2 j)⟩
      refine ⟨c, ?_⟩
      funext ⟨i, j⟩
      rw [hΦ]
      obtain ⟨y, hy⟩ := hβsurj _ (hx.1 i)
      have : (fun q => (c q : ι₁ → K) i) = y := by
        funext q
        change g (row x i) q = y q
        rw [← hy, hgβ]
      rw [this, hy]
      rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hΦinj, Module.finrank_pi_fintype]
  simp [k, mul_comm]

end LinearCode
