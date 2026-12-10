/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProductCodes
import FTQCLean.Stabilizer.CSSCleaning

/-!
# Dual tensor codes

The *dual tensor code* of `C₁ ≤ K^ι₁` and `C₂ ≤ K^ι₂` is
`C₁ ⊞ C₂ = C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂`: the sums of an array whose columns lie in `C₁` and an array
whose rows lie in `C₂`. It is orthogonal to `C₁^⊥ ⊗ C₂^⊥` (and is in fact its dual). Dual tensor
codes are the local codes of quantum Tanner codes, and their *robustness* drives the good qLDPC
constructions of Panteleev–Kalachev and Leverrier–Zémor.

## Main results

* `LinearCode.exists_dual_eq_single_on`: if no nonzero codeword of `C` is supported on `R`,
  then for every `i₀` some dual codeword restricts to the indicator of `i₀` on `R`.
* `LinearCode.dotProduct_tensor_eq_zero`: `C₁ ⊞ C₂ ⊥ u ⊗ v` for `u ∈ C₁^⊥`, `v ∈ C₂^⊥`.
* `LinearCode.min_le_hammingNorm_of_mem_dualTensor`: every nonzero word of `C₁ ⊞ C₂` has weight
  at least `min d₁ d₂`. A word of smaller weight touches fewer than `d₁` rows and fewer than `d₂`
  columns; probing each entry with `u ⊗ v` for dual codewords that are indicators on these rows
  and columns shows the entry vanishes.
* `LinearCode.minDist_dualTensor`: the distance of `C₁ ⊞ C₂` is exactly `min d₁ d₂`.
* `LinearCode.dualTensor_eq_dual_productCode`: `C₁ ⊞ C₂ = (C₁^⊥ ⊗ C₂^⊥)^⊥`, from orthogonality and
  `dim (C₁ ⊞ C₂) = k₁ n₂ + n₁ k₂ - k₁ k₂`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §2.
* P. Panteleev and G. Kalachev, *Asymptotically good quantum and locally testable classical LDPC
  codes*, STOC 2022, arXiv:2111.03654.
-/

open Finset Matrix

namespace LinearCode

variable {K ι ι₁ ι₂ : Type*} [Field K]

section Probe

variable [Fintype ι]

theorem dual_bot : (⊥ : LinearCode K ι).dual = ⊤ := by
  refine eq_top_iff.2 fun y _ => mem_dual.2 fun x hx => ?_
  rw [(Submodule.mem_bot K).1 hx, zero_dotProduct]

/-- If no nonzero codeword of `C` is supported on `R`, every pattern on `R` is the restriction of a
dual codeword; in particular some dual codeword is the indicator of `i₀` on `R`. -/
theorem exists_dual_eq_single_on [DecidableEq ι] {C : LinearCode K ι} {R : Finset ι}
    (hR : C ⊓ supp (R : Set ι) = ⊥) (i₀ : ι) :
    ∃ u ∈ C.dual, ∀ i ∈ R, u i = (Pi.single i₀ (1 : K) : ι → K) i := by
  have hH : C.dual ≤ (⊥ : LinearCode K ι).dual := by rw [dual_bot]; exact le_top
  have hA : C.dual.dual ⊓ supp (R : Set ι) ≤ ⊥ := by rw [dual_dual, hR]
  have hv : -(Pi.single i₀ 1 : ι → K) ∈ (⊥ : LinearCode K ι).dual := by
    rw [dual_bot]; exact Submodule.mem_top
  obtain ⟨u, hu, hvu⟩ := exists_clean hH hA hv
  refine ⟨u, hu, fun i hi => ?_⟩
  have := hvu i (by simpa using hi)
  simp only [Pi.add_apply, Pi.neg_apply] at this
  linear_combination this

/-- A code of distance above `|R|` has no nonzero codeword supported on `R`. -/
theorem inf_supp_eq_bot [DecidableEq K] {C : LinearCode K ι} {d : ℕ}
    (hC : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {R : Finset ι} (hR : R.card < d) :
    C ⊓ supp (R : Set ι) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 ?_
  by_contra hx0
  have h1 := hC x hx.1 hx0
  have h2 : hammingNorm x ≤ R.card := by
    unfold hammingNorm
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hiR
    exact hi (hx.2 i (by simpa using hiR))
  omega

end Probe

/-- The dual tensor code `C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂`. -/
def dualTensor (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) : LinearCode K (ι₁ × ι₂) :=
  productCode C₁ ⊤ ⊔ productCode ⊤ C₂

theorem productCode_le_dualTensor (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    productCode C₁ C₂ ≤ dualTensor C₁ C₂ :=
  fun _ hx => Submodule.mem_sup_left ⟨fun _ => Submodule.mem_top, hx.2⟩

variable [Fintype ι₁] [Fintype ι₂]

/-- The dual tensor code is orthogonal to `u ⊗ v` for `u ∈ C₁^⊥` and `v ∈ C₂^⊥`. -/
theorem dotProduct_tensor_eq_zero {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) {u : ι₁ → K} (hu : u ∈ C₁.dual)
    {v : ι₂ → K} (hv : v ∈ C₂.dual) : x ⬝ᵥ tensor u v = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [add_dotProduct]
  have h1 : a ⬝ᵥ tensor u v = ∑ j, v j * (col a j ⬝ᵥ u) := by
    simp only [dotProduct, tensor, col, Fintype.sum_prod_type, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : b ⬝ᵥ tensor u v = ∑ i, u i * (row b i ⬝ᵥ v) := by
    simp only [dotProduct, tensor, row, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  simp [mem_dual.1 hu _ (ha.2 _), mem_dual.1 hv _ (hb.1 _)]

omit [Fintype ι₁] [Fintype ι₂] in
/-- Arrays with columns in `C₁` and arrays with rows in `C₂` meet in `C₁ ⊗ C₂`. -/
theorem productCode_top_inf_productCode_top (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    productCode C₁ ⊤ ⊓ productCode ⊤ C₂ = productCode C₁ C₂ := by
  ext x
  simp only [Submodule.mem_inf, mem_productCode, Submodule.mem_top, implies_true, true_and,
    and_true]
  exact and_comm

/-- `dim (C₁ ⊞ C₂) + k₁ k₂ = k₁ n₂ + n₁ k₂`. -/
theorem finrank_dualTensor_add (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    Module.finrank K (dualTensor C₁ C₂) + Module.finrank K C₁ * Module.finrank K C₂ =
      Module.finrank K C₁ * Fintype.card ι₂ + Fintype.card ι₁ * Module.finrank K C₂ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (productCode C₁ ⊤) (productCode ⊤ C₂)
  rw [productCode_top_inf_productCode_top, finrank_productCode, finrank_productCode,
    finrank_productCode, finrank_top, finrank_top, Module.finrank_pi, Module.finrank_pi] at h
  exact h

/-- **Duality of tensor codes**: `C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂ = (C₁^⊥ ⊗ C₂^⊥)^⊥`. -/
theorem dualTensor_eq_dual_productCode (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) :
    dualTensor C₁ C₂ = (productCode C₁.dual C₂.dual).dual := by
  have hle : dualTensor C₁ C₂ ≤ (productCode C₁.dual C₂.dual).dual := by
    intro x hx
    refine mem_dual.2 fun y hy => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [dotProduct_comm, add_dotProduct]
    have h1 : a ⬝ᵥ y = ∑ j, col a j ⬝ᵥ col y j := by
      simp only [dotProduct, col, Fintype.sum_prod_type_right]
    have h2 : b ⬝ᵥ y = ∑ i, row b i ⬝ᵥ row y i := by
      simp only [dotProduct, row, Fintype.sum_prod_type]
    rw [h1, h2]
    simp [mem_dual.1 (hy.2 _) _ (ha.2 _), mem_dual.1 (hy.1 _) _ (hb.1 _)]
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  have e1 := finrank_dual_add_finrank (productCode C₁.dual C₂.dual)
  have e2 := finrank_dualTensor_add C₁ C₂
  have e3 := finrank_dual_add_finrank C₁
  have e4 := finrank_dual_add_finrank C₂
  rw [finrank_productCode, Fintype.card_prod] at e1
  set k₁ := Module.finrank K C₁
  set k₂ := Module.finrank K C₂
  set m₁ := Module.finrank K C₁.dual
  set m₂ := Module.finrank K C₂.dual
  rw [← e3, ← e4] at e1 e2
  have h5 : (m₁ + k₁) * (m₂ + k₂) = m₁ * m₂ + m₁ * k₂ + k₁ * m₂ + k₁ * k₂ := by ring
  have h6 : k₁ * (m₂ + k₂) = k₁ * m₂ + k₁ * k₂ := by ring
  have h7 : (m₁ + k₁) * k₂ = m₁ * k₂ + k₁ * k₂ := by ring
  omega

variable [DecidableEq K]

omit [Fintype ι₂] in
theorem card_filter_ne_zero_le_sum {α : Type*} [Fintype α] (f : α → ℕ) :
    #{a | f a ≠ 0} ≤ ∑ a, f a :=
  calc #{a | f a ≠ 0} = ∑ _a ∈ ({a | f a ≠ 0} : Finset α), 1 := by simp
    _ ≤ ∑ a ∈ ({a | f a ≠ 0} : Finset α), f a := Finset.sum_le_sum fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        omega
    _ ≤ ∑ a, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-- The weight of an array is the sum of the weights of its columns. -/
theorem hammingNorm_eq_sum_cols (x : ι₁ × ι₂ → K) :
    hammingNorm x = ∑ j, hammingNorm (col x j) := by
  unfold hammingNorm col
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_filter]

/-- **Distance of dual tensor codes**: every nonzero word of `C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂` has weight at
least `min d₁ d₂`. -/
theorem min_le_hammingNorm_of_mem_dualTensor {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {d₁ d₂ : ℕ} (h₁ : ∀ a ∈ C₁, a ≠ 0 → d₁ ≤ hammingNorm a)
    (h₂ : ∀ b ∈ C₂, b ≠ 0 → d₂ ≤ hammingNorm b) {x : ι₁ × ι₂ → K}
    (hx : x ∈ dualTensor C₁ C₂) (hx0 : x ≠ 0) : min d₁ d₂ ≤ hammingNorm x := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  -- the rows and columns touched by `x`
  set R : Finset ι₁ := {i | row x i ≠ 0}
  set S : Finset ι₂ := {j | col x j ≠ 0}
  have hRcard : R.card ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_rows]
    refine le_of_eq_of_le ?_ (card_filter_ne_zero_le_sum _)
    congr 1
    ext i
    simp [R, hammingNorm_eq_zero]
  have hScard : S.card ≤ hammingNorm x := by
    rw [hammingNorm_eq_sum_cols]
    refine le_of_eq_of_le ?_ (card_filter_ne_zero_le_sum _)
    congr 1
    ext j
    simp [S, hammingNorm_eq_zero]
  have hR := inf_supp_eq_bot h₁ (R := R) (by omega)
  have hS := inf_supp_eq_bot h₂ (R := S) (by omega)
  apply hx0
  funext ⟨i₀, j₀⟩
  by_contra hne
  have hmemR : ∀ p : ι₁ × ι₂, x p ≠ 0 → p.1 ∈ R := fun p hp => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hp (congrFun h p.2)
  have hmemS : ∀ p : ι₁ × ι₂, x p ≠ 0 → p.2 ∈ S := fun p hp => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hp (congrFun h p.1)
  obtain ⟨u, hu, hu'⟩ := exists_dual_eq_single_on hR i₀
  obtain ⟨v, hv, hv'⟩ := exists_dual_eq_single_on hS j₀
  have h0 := dotProduct_tensor_eq_zero hx hu hv
  have hval : x ⬝ᵥ tensor u v = x (i₀, j₀) := by
    unfold dotProduct
    rw [Finset.sum_eq_single (i₀, j₀)]
    · rw [tensor, hu' _ (hmemR (i₀, j₀) hne), hv' _ (hmemS (i₀, j₀) hne)]
      simp
    · intro p _ hp
      by_cases hxp : x p = 0
      · simp [hxp]
      · rw [tensor, hu' _ (hmemR p hxp), hv' _ (hmemS p hxp)]
        obtain ⟨p₁, p₂⟩ := p
        by_cases h1 : p₁ = i₀
        · have h2 : p₂ ≠ j₀ := fun h2 => hp (by rw [h1, h2])
          simp [Pi.single_apply, h2]
        · simp [Pi.single_apply, h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact hne (hval ▸ h0)

/-- The distance of `C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂` is the smaller of the two distances, for nonzero
codes. -/
theorem minDist_dualTensor (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) (h₁ : C₁ ≠ ⊥)
    (h₂ : C₂ ≠ ⊥) :
    ClassicalCode.minDist (dualTensor C₁ C₂ : Set (ι₁ × ι₂ → K)) =
      min (ClassicalCode.minDist (C₁ : Set (ι₁ → K)))
        (ClassicalCode.minDist (C₂ : Set (ι₂ → K))) := by
  classical
  obtain ⟨a, ha, ha0, hda⟩ := exists_hammingNorm_eq_minDist C₁ h₁
  obtain ⟨b, hb, hb0, hdb⟩ := exists_hammingNorm_eq_minDist C₂ h₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
  have hi : a i ≠ 0 := hi
  have hj : b j ≠ 0 := hj
  rw [hda, hdb]
  apply le_antisymm
  · -- one codeword placed in a single column, or in a single row
    have hcol : tensor a (Pi.single j 1) ∈ dualTensor C₁ C₂ :=
      Submodule.mem_sup_left (tensor_mem_productCode ha Submodule.mem_top)
    have hrow : tensor (Pi.single i 1) b ∈ dualTensor C₁ C₂ :=
      Submodule.mem_sup_right (tensor_mem_productCode Submodule.mem_top hb)
    have hcol0 : tensor a (Pi.single j 1) ≠ 0 := fun h => by
      have := congrFun h (i, j)
      simp [tensor, hi] at this
    have hrow0 : tensor (Pi.single i 1) b ≠ 0 := fun h => by
      have := congrFun h (i, j)
      simp [tensor, hj] at this
    have e1 := minDist_le_hammingNorm _ hcol hcol0
    have e2 := minDist_le_hammingNorm _ hrow hrow0
    rw [hammingNorm_tensor, hammingNorm_single _ one_ne_zero, mul_one] at e1
    rw [hammingNorm_tensor, hammingNorm_single _ one_ne_zero, one_mul] at e2
    rcases le_total (hammingNorm a) (hammingNorm b) with h | h
    · rw [min_eq_left (by exact_mod_cast h)]; exact e1
    · rw [min_eq_right (by exact_mod_cast h)]; exact e2
  · have key := (natCast_le_minDist_iff (dualTensor C₁ C₂)
      (d := min (hammingNorm a) (hammingNorm b))).2 fun x hx hx0 =>
      min_le_hammingNorm_of_mem_dualTensor
        (fun a' ha' ha'0 => by
          have := minDist_le_hammingNorm C₁ ha' ha'0
          rw [hda] at this
          exact_mod_cast this)
        (fun b' hb' hb'0 => by
          have := minDist_le_hammingNorm C₂ hb' hb'0
          rw [hdb] at this
          exact_mod_cast this) hx hx0
    rw [(Nat.mono_cast (α := ℕ∞)).map_min] at key
    exact key

end LinearCode
