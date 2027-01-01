/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.Robustness

/-!
# Product expansion of dual tensor codes

A word of the dual tensor code `C₁ ⊞ C₂ = C₁ ⊗ K^ι₂ + K^ι₁ ⊗ C₂` splits as `x = c + r`. Here
every column of `c` lies in `C₁` and every row of `r` lies in `C₂`. The pair `(C₁, C₂)` is
`ρ`-**product-expanding** (Kalachev–Panteleev; Leverrier–Zémor, decoder paper, §2.7) if every
`x` has a splitting with `ρ (n₁ ‖c‖ + n₂ ‖r‖) ≤ |x|`. Here `‖c‖` counts the nonzero columns of
`c`, `‖r‖` counts the nonzero rows of `r`, and `n₁ = |ι₁|`, `n₂ = |ι₂|` are the column and row
lengths.

## Main results

* `LinearCode.colSupp`, `LinearCode.rowSupp`: the nonzero columns and rows of an array.
* `LinearCode.IsProductExpanding`: product expansion with constant `ρ`.
* `LinearCode.IsProductExpanding.isRobust`: product expansion gives robustness for every weight
  bound `w`, with the line constants `d₁ ≤ ρ n₁` and `d₂ ≤ ρ n₂`.
* `LinearCode.IsProductExpanding.mono`: smaller constants are implied.
* `LinearCode.IsProductExpanding.symm`: product expansion is symmetric in the two factors.

## References

* G. Kalachev and P. Panteleev, *Two-sided robustly testable codes*, arXiv:2206.09973.
* A. Leverrier and G. Zémor, *Decodable quantum LDPC codes beyond the √n distance barrier using
  high dimensional expanders*, arXiv:2208.05537, §2.7.
-/

open Finset

namespace LinearCode

variable {K ι₁ ι₂ : Type*} [Field K] [DecidableEq K] [Fintype ι₁] [Fintype ι₂]

/-- The nonzero columns of an array. -/
def colSupp (c : ι₁ × ι₂ → K) : Finset ι₂ := {j | col c j ≠ 0}

/-- The nonzero rows of an array. -/
def rowSupp (r : ι₁ × ι₂ → K) : Finset ι₁ := {i | row r i ≠ 0}

theorem eq_zero_of_not_mem_colSupp {c : ι₁ × ι₂ → K} {j : ι₂} (hj : j ∉ colSupp c) (i : ι₁) :
    c (i, j) = 0 := by
  simp only [colSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
  exact congrFun hj i

theorem eq_zero_of_not_mem_rowSupp {r : ι₁ × ι₂ → K} {i : ι₁} (hi : i ∉ rowSupp r) (j : ι₂) :
    r (i, j) = 0 := by
  simp only [rowSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  exact congrFun hi j

/-- The columns of an array vanishing off `S` lie in `S`. -/
theorem colSupp_subset_of_vanish {c : ι₁ × ι₂ → K} {S : Finset ι₂}
    (h : ∀ i j, j ∉ S → c (i, j) = 0) : colSupp c ⊆ S := fun j hj =>
  by_contra fun hjS => (Finset.mem_filter.1 hj).2 (funext fun i => h i j hjS)

/-- The rows of an array vanishing off `R` lie in `R`. -/
theorem rowSupp_subset_of_vanish {r : ι₁ × ι₂ → K} {R : Finset ι₁}
    (h : ∀ i j, i ∉ R → r (i, j) = 0) : rowSupp r ⊆ R := fun i hi =>
  by_contra fun hiR => (Finset.mem_filter.1 hi).2 (funext fun j => h i j hiR)

/-- **Product expansion** with constant `ρ`: every word of `C₁ ⊞ C₂` splits as `c + r`, columns of
`c` in `C₁` and rows of `r` in `C₂`, with `ρ (n₁ ‖c‖ + n₂ ‖r‖) ≤ |x|`. -/
def IsProductExpanding (C₁ : LinearCode K ι₁) (C₂ : LinearCode K ι₂) (ρ : ℝ) : Prop :=
  ∀ x ∈ dualTensor C₁ C₂, ∃ c ∈ productCode C₁ ⊤, ∃ r ∈ productCode ⊤ C₂, x = c + r ∧
    ρ * (Fintype.card ι₁ * (colSupp c).card + Fintype.card ι₂ * (rowSupp r).card) ≤
      hammingNorm x

namespace IsProductExpanding

variable {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {ρ : ℝ}

theorem mono {ρ' : ℝ} (h : IsProductExpanding C₁ C₂ ρ) (hρ' : ρ' ≤ ρ) :
    IsProductExpanding C₁ C₂ ρ' := by
  intro x hx
  obtain ⟨c, hc, r, hr, rfl, hle⟩ := h x hx
  refine ⟨c, hc, r, hr, rfl, le_trans ?_ hle⟩
  exact mul_le_mul_of_nonneg_right hρ' (by positivity)

/-- **Product expansion implies robustness** for every weight bound, with line constants
`d₁ ≤ ρ n₁` and `d₂ ≤ ρ n₂`: the support of a word lies in the rows of its row part and the
columns of its column part. -/
theorem isRobust (h : IsProductExpanding C₁ C₂ ρ) (hρ : 0 ≤ ρ) {d₁ d₂ : ℕ}
    (hd₁ : (d₁ : ℝ) ≤ ρ * Fintype.card ι₁) (hd₂ : (d₂ : ℝ) ≤ ρ * Fintype.card ι₂) (w : ℕ) :
    IsRobust C₁ C₂ d₁ d₂ w := by
  intro x hx _
  obtain ⟨c, -, r, -, rfl, hle⟩ := h x hx
  have hS : (0 : ℝ) ≤ ρ * (Fintype.card ι₁ * (colSupp c).card) := by positivity
  have hR : (0 : ℝ) ≤ ρ * (Fintype.card ι₂ * (rowSupp r).card) := by positivity
  rw [mul_add] at hle
  refine ⟨rowSupp r, colSupp c, ?_, ?_, fun i j hi hj => ?_⟩
  · have : ((rowSupp r).card * d₂ : ℝ) ≤ hammingNorm (c + r) := by
      calc ((rowSupp r).card * d₂ : ℝ) ≤ (rowSupp r).card * (ρ * Fintype.card ι₂) :=
            mul_le_mul_of_nonneg_left hd₂ (by positivity)
        _ = ρ * (Fintype.card ι₂ * (rowSupp r).card) := by ring
        _ ≤ _ := by linarith
    exact_mod_cast this
  · have : ((colSupp c).card * d₁ : ℝ) ≤ hammingNorm (c + r) := by
      calc ((colSupp c).card * d₁ : ℝ) ≤ (colSupp c).card * (ρ * Fintype.card ι₁) :=
            mul_le_mul_of_nonneg_left hd₁ (by positivity)
        _ = ρ * (Fintype.card ι₁ * (colSupp c).card) := by ring
        _ ≤ _ := by linarith
    exact_mod_cast this
  · simp [eq_zero_of_not_mem_colSupp hj, eq_zero_of_not_mem_rowSupp hi]

end IsProductExpanding

/-! ### Transposition -/

/-- The transpose of an array. -/
def transp (x : ι₁ × ι₂ → K) : ι₂ × ι₁ → K := fun p => x (p.2, p.1)

omit [DecidableEq K] [Fintype ι₁] [Fintype ι₂] in
theorem transp_add (x y : ι₁ × ι₂ → K) : transp (x + y) = transp x + transp y := rfl

theorem hammingNorm_transp (x : ι₁ × ι₂ → K) : hammingNorm (transp x) = hammingNorm x :=
  hammingNorm_comp_equiv (Equiv.prodComm ι₂ ι₁) x

theorem colSupp_transp (x : ι₁ × ι₂ → K) : colSupp (transp x) = rowSupp x := by
  ext i; simp [colSupp, rowSupp, col, row, transp, funext_iff]

theorem rowSupp_transp (x : ι₁ × ι₂ → K) : rowSupp (transp x) = colSupp x := by
  ext j; simp [colSupp, rowSupp, col, row, transp, funext_iff]

omit [DecidableEq K] [Fintype ι₁] [Fintype ι₂] in
theorem transp_mem_productCode {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ productCode C₁ C₂) : transp x ∈ productCode C₂ C₁ :=
  ⟨fun j => hx.2 j, fun i => hx.1 i⟩

omit [Field K] [DecidableEq K] [Fintype ι₁] [Fintype ι₂] in
theorem transp_transp (x : ι₁ × ι₂ → K) : transp (transp x) = x := rfl

omit [DecidableEq K] [Fintype ι₁] [Fintype ι₂] in
theorem transp_mem_dualTensor {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂}
    {x : ι₁ × ι₂ → K} (hx : x ∈ dualTensor C₁ C₂) : transp x ∈ dualTensor C₂ C₁ := by
  obtain ⟨c, hc, r, hr, rfl⟩ := Submodule.mem_sup.1 hx
  rw [transp_add]
  exact Submodule.mem_sup.2 ⟨transp r, transp_mem_productCode hr, transp c,
    transp_mem_productCode hc, add_comm _ _⟩

/-- **Product expansion is symmetric** in the two factors. -/
theorem IsProductExpanding.symm {C₁ : LinearCode K ι₁} {C₂ : LinearCode K ι₂} {ρ : ℝ}
    (h : IsProductExpanding C₁ C₂ ρ) : IsProductExpanding C₂ C₁ ρ := by
  intro x hx
  obtain ⟨c, hc, r, hr, hxe, hle⟩ := h (transp x) (transp_mem_dualTensor hx)
  refine ⟨transp r, transp_mem_productCode hr, transp c, transp_mem_productCode hc, ?_, ?_⟩
  · rw [← transp_add, add_comm, ← hxe, transp_transp]
  · rw [colSupp_transp, rowSupp_transp, ← hammingNorm_transp x]
    linarith

end LinearCode
