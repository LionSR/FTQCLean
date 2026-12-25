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

/-- If the columns of an array lie in `C`, so does the word of the values of one linear functional
on its rows: it is a combination of the columns. -/
theorem functional_rows_mem {ι κ : Type*} [Finite κ] (C : LinearCode K ι)
    (φ : (κ → K) →ₗ[K] K) {y : ι → κ → K} (hy : ∀ j, (fun i => y i j) ∈ C) :
    (fun i => φ (y i)) ∈ C := by
  classical
  cases nonempty_fintype κ
  convert C.sum_mem fun j (_ : j ∈ Finset.univ) =>
    C.smul_mem (φ fun j' => if j = j' then 1 else 0) (hy j) using 1
  funext i
  rw [φ.pi_apply_eq_sum_univ]
  simp [mul_comm]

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

/-- `s` rows of weight at least `d` give weight at least `s d`. -/
theorem card_mul_le_hammingNorm_of_rows {x : ι₁ × ι₂ → K} {s : Finset ι₁} {d : ℕ}
    (h : ∀ i ∈ s, d ≤ hammingNorm (row x i)) : s.card * d ≤ hammingNorm x := by
  rw [hammingNorm_eq_sum_rows, ← smul_eq_mul]
  exact (Finset.card_nsmul_le_sum _ _ _ h).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))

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
  exact (Nat.mul_le_mul_right _ hR).trans <| card_mul_le_hammingNorm_of_rows fun i hi =>
    h₂ _ (hx.1 i) fun h => (Finset.mem_filter.1 hi).2 (congrFun h j₀)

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
/-- **Dimension of product codes**: `dim (C₁ ⊗ C₂) = dim C₁ · dim C₂`. -/
theorem finrank_productCode [Finite ι₁] [Finite ι₂] (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    Module.finrank K (productCode C₁ C₂) =
      Module.finrank K C₁ * Module.finrank K C₂ := by
  classical
  have := Fintype.ofFinite ι₂
  -- with a basis `b` of `C₂`, the words of the product code are the sums `∑ c_q ⊗ b_q`
  set b := Module.finBasis K C₂
  let Φ : (Fin (Module.finrank K C₂) → C₁) →ₗ[K] (ι₁ × ι₂ → K) := LinearMap.pi fun p =>
    ∑ q, (b q : ι₂ → K) p.2 • (LinearMap.proj p.1 ∘ₗ C₁.subtype ∘ₗ LinearMap.proj q)
  have hrow : ∀ c i, row (Φ c) i = ∑ q, (c q : ι₁ → K) i • (b q : ι₂ → K) := fun c i => by
    funext j
    simp [Φ, row, Finset.sum_apply, mul_comm]
  have hcol : ∀ c j, col (Φ c) j = ∑ q, (b q : ι₂ → K) j • (c q : ι₁ → K) := fun c j => by
    funext i
    simp [Φ, col, Finset.sum_apply]
  have hΦinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc => funext fun q =>
      Subtype.ext (funext fun i => ?_)
    refine Fintype.linearIndependent_iff.1 (b.linearIndependent.map' C₂.subtype C₂.ker_subtype)
      (fun q => (c q : ι₁ → K) i) ?_ q
    exact (hrow c i).symm.trans (by rw [hc]; rfl)
  have hrange : LinearMap.range Φ = productCode C₁ C₂ := by
    apply le_antisymm
    · rintro x ⟨c, rfl⟩
      exact ⟨fun i => hrow c i ▸ C₂.sum_mem fun q _ => C₂.smul_mem _ (b q).property,
        fun j => hcol c j ▸ C₁.sum_mem fun q _ => C₁.smul_mem _ (c q).property⟩
    · intro x hx
      -- the coordinates of the rows are combinations of the columns
      choose φ hφ using fun q => LinearMap.exists_extend (b.coord q)
      have hmem : ∀ q, (fun i => φ q (row x i)) ∈ C₁ := fun q => C₁.functional_rows_mem (φ q) hx.2
      refine ⟨fun q => ⟨_, hmem q⟩, funext fun ⟨i, j⟩ => ?_⟩
      have h := congrFun (congrArg C₂.subtype (b.sum_repr ⟨_, hx.1 i⟩)) j
      rw [map_sum] at h
      have hφ' : ∀ q, φ q (row x i) = b.repr ⟨_, hx.1 i⟩ q := fun q =>
        LinearMap.congr_fun (hφ q) ⟨_, hx.1 i⟩
      refine (congrFun (hrow _ i) j).trans (Eq.trans ?_ h)
      simp [hφ']
  rw [← hrange, LinearMap.finrank_range_of_inj hΦinj, Module.finrank_pi_fintype]
  simp [mul_comm]

end LinearCode
