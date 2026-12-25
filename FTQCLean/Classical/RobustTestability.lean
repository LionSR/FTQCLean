/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.ProductExpansion
import FTQCLean.ForMathlib.LinearAlgebra.TensorComplexExact

/-!
# Robust testability: short preimages in the tensor complex

Let `H_A : K^A → K^M` and `H_B : K^B → K^N` be linear maps with kernels `C_A` and `C_B`. They
act on arrays `A × B → K` along the columns and the rows (`TensorComplex.left`,
`TensorComplex.right`). The map `∂₂ c = (H_A c, H_B c)` is the first map of the complex
`Y(H_A, H_B)` of Dinur, Hsieh, Lin and Vidick (arXiv:2206.07750).

The weight of an array `c : A × B → K` is the number of its nonzero columns and nonzero rows.
The weight of a pair `(x, y)` with `x : M × B → K` and `y : A × N → K` is the number of nonzero
columns of `x` and nonzero rows of `y`.

**Robust testability** (`LinearCode.exists_preimage_le`, Lemma `lem:robust-testability` of the
source): if `(C_A, C_B)` is `d₂`-robust (Definition `def:robust`), then every pair in the image
of `∂₂` has a preimage of weight at most `(1 + Δ / d₂)` times its own, where `Δ` bounds the
lengths `|A|` and `|B|`.

The source states the robustness hypothesis for the pair `(C_A^⊥, C_B^⊥)`, where its matrices
`H_A^⊥` are the parity checks of `C_A^⊥`. The proof uses the robustness of the pair of kernels
of the maps `H_A`, `H_B` that `∂₂` applies, which is the hypothesis here
(`docs/paper-gaps/dhlv_decoder_robust.tex`).

## Main results

* `LinearCode.hammingNorm_le_card_mul_colSupp`, `LinearCode.hammingNorm_le_card_mul_rowSupp`.
* `LinearCode.exists_preimage_le`.

## References

* I. Dinur, M.-H. Hsieh, T.-C. Lin and T. Vidick, *Good quantum LDPC codes with linear time
  decoders*, arXiv:2206.07750, Lemma `lem:robust-testability`.
-/

open Finset TensorComplex

namespace LinearCode

variable {K A B M N : Type*} [Field K] [DecidableEq K] [Fintype A] [Fintype B]

/-- An array weighs at most the column length times its number of nonzero columns. -/
theorem hammingNorm_le_card_mul_colSupp (x : A × B → K) :
    hammingNorm x ≤ Fintype.card A * (colSupp x).card := by
  rw [hammingNorm_eq_sum_cols, mul_comm, ← smul_eq_mul, ← sum_const]
  calc ∑ j, hammingNorm (col x j) ≤ ∑ j ∈ colSupp x, hammingNorm (col x j) :=
        sum_le_sum_of_ne_zero fun j _ hj => by
          simpa [colSupp, hammingNorm_eq_zero] using hj
    _ ≤ ∑ _j ∈ colSupp x, Fintype.card A := sum_le_sum fun j _ => hammingNorm_le_card_fintype

/-- An array weighs at most the row length times its number of nonzero rows. -/
theorem hammingNorm_le_card_mul_rowSupp (x : A × B → K) :
    hammingNorm x ≤ Fintype.card B * (rowSupp x).card := by
  rw [← hammingNorm_transp, ← colSupp_transp]
  exact hammingNorm_le_card_mul_colSupp _

theorem colSupp_add_subset [DecidableEq B] (x y : A × B → K) :
    colSupp (x + y) ⊆ colSupp x ∪ colSupp y := by
  intro j hj
  simp only [colSupp, mem_filter, mem_univ, true_and, mem_union] at hj ⊢
  by_contra h
  simp only [not_or, not_not] at h
  exact hj (show col x j + col y j = 0 by rw [h.1, h.2, add_zero])

theorem rowSupp_add_subset [DecidableEq A] (x y : A × B → K) :
    rowSupp (x + y) ⊆ rowSupp x ∪ rowSupp y := by
  intro i hi
  simp only [rowSupp, mem_filter, mem_univ, true_and, mem_union] at hi ⊢
  by_contra h
  simp only [not_or, not_not] at h
  exact hi (show row x i + row y i = 0 by rw [h.1, h.2, add_zero])

omit [DecidableEq K] [Fintype A] [Fintype B] in
theorem left_eq_zero_of_mem {HA : (A → K) →ₗ[K] (M → K)} {u : A × B → K}
    (hu : u ∈ productCode (LinearMap.ker HA) ⊤) : left HA u = 0 := by
  funext ⟨m, b⟩
  rw [left_apply]
  exact congrFun (LinearMap.mem_ker.1 (hu.2 b)) m

omit [DecidableEq K] [Fintype A] [Fintype B] in
theorem right_eq_zero_of_mem {HB : (B → K) →ₗ[K] (N → K)} {v : A × B → K}
    (hv : v ∈ productCode ⊤ (LinearMap.ker HB)) : right HB v = 0 := by
  funext ⟨a, n⟩
  rw [right_apply]
  exact congrFun (LinearMap.mem_ker.1 (hv.1 a)) n

/-- **Robust testability** (Dinur, Hsieh, Lin and Vidick, Lemma `lem:robust-testability`). If
the pair of kernels of `H_A` and `H_B` is `d₂`-robust (Definition `def:robust`), then every pair
`(x, y) = (H_A c₀, H_B c₀)` in the image of `∂₂` is `(H_A c, H_B c)` for an array `c` with
`‖c‖ ≤ (1 + Δ / d₂) ‖(x, y)‖`. Here `‖c‖` counts the nonzero columns and rows of `c`, and
`‖(x, y)‖` the nonzero columns of `x` and the nonzero rows of `y`. -/
theorem exists_preimage_le [Fintype M] [Fintype N]
    {HA : (A → K) →ₗ[K] (M → K)} {HB : (B → K) →ₗ[K] (N → K)}
    {d₂ Δ : ℝ} (hd₂ : 0 < d₂) (hA : (Fintype.card A : ℝ) ≤ Δ) (hB : (Fintype.card B : ℝ) ≤ Δ)
    (hrob : ∀ t ∈ dualTensor (LinearMap.ker HA) (LinearMap.ker HB),
      ∃ u ∈ productCode (LinearMap.ker HA) ⊤, ∃ v ∈ productCode ⊤ (LinearMap.ker HB),
        t = u + v ∧ d₂ * ((colSupp u).card + (rowSupp v).card) ≤ hammingNorm t)
    (c₀ : A × B → K) :
    ∃ c : A × B → K, left HA c = left HA c₀ ∧ right HB c = right HB c₀ ∧
      ((colSupp c).card + (rowSupp c).card : ℝ) ≤
        (1 + Δ / d₂) * ((colSupp (left HA c₀)).card + (rowSupp (right HB c₀)).card) := by
  classical
  set x := left HA c₀
  set y := right HB c₀
  -- the column-wise and row-wise preimages, zero where `x` or `y` is zero
  set s : A × B → K := fun p => if col x p.2 = 0 then 0 else c₀ p
  set s' : A × B → K := fun p => if row y p.1 = 0 then 0 else c₀ p
  have hs : left HA s = x := by
    funext ⟨m, b⟩
    rw [left_apply]
    by_cases hb : col x b = 0
    · simp only [s, hb, ↓reduceIte]
      rw [show (fun _ : A => (0 : K)) = 0 from rfl, map_zero]
      exact (congrFun hb m).symm
    · simp only [s, hb, ↓reduceIte]
      rfl
  have hs' : right HB s' = y := by
    funext ⟨a, n⟩
    rw [right_apply]
    by_cases ha : row y a = 0
    · simp only [s', ha, ↓reduceIte]
      rw [show (fun _ : B => (0 : K)) = 0 from rfl, map_zero]
      exact (congrFun ha n).symm
    · simp only [s', ha, ↓reduceIte]
      rfl
  have hsupp : colSupp s ⊆ colSupp x := by
    intro b hb
    simp only [colSupp, mem_filter, mem_univ, true_and] at hb ⊢
    intro h
    exact hb (funext fun a => by simp [s, col, h])
  have hsupp' : rowSupp s' ⊆ rowSupp y := by
    intro a ha
    simp only [rowSupp, mem_filter, mem_univ, true_and] at ha ⊢
    intro h
    exact ha (funext fun b => by simp [s', row, h])
  -- the difference lies in the dual tensor code of the kernels
  have hmemA : s - c₀ ∈ productCode (LinearMap.ker HA) ⊤ := by
    refine ⟨fun _ => Submodule.mem_top, fun b => LinearMap.mem_ker.2 ?_⟩
    funext m
    have h := congrFun (hs.trans rfl : left HA s = left HA c₀) (m, b)
    rw [left_apply, left_apply] at h
    rw [show col (s - c₀) b = (fun a => s (a, b)) - fun a => c₀ (a, b) from rfl, map_sub,
      Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have hmemB : c₀ - s' ∈ productCode ⊤ (LinearMap.ker HB) := by
    refine ⟨fun a => LinearMap.mem_ker.2 ?_, fun _ => Submodule.mem_top⟩
    funext n
    have h := congrFun (hs'.trans rfl : right HB s' = right HB c₀) (a, n)
    rw [right_apply, right_apply] at h
    rw [show row (c₀ - s') a = (fun b => c₀ (a, b)) - fun b => s' (a, b) from rfl, map_sub,
      Pi.sub_apply, h, sub_self, Pi.zero_apply]
  have ht : s - s' ∈ dualTensor (LinearMap.ker HA) (LinearMap.ker HB) := by
    have := Submodule.add_mem_sup hmemA hmemB
    rwa [sub_add_sub_cancel] at this
  obtain ⟨u, hu, v, hv, htuv, hle⟩ := hrob _ ht
  have hc : s - u = s' + v := by rw [sub_eq_iff_eq_add, add_assoc, add_comm v, ← htuv]; abel
  refine ⟨s - u, ?_, ?_, ?_⟩
  · rw [map_sub, hs, left_eq_zero_of_mem hu, sub_zero]
  · rw [hc, map_add, hs', right_eq_zero_of_mem hv, add_zero]
  -- the weight bound
  have h1 : (colSupp (s - u)).card ≤ (colSupp x).card + (colSupp u).card := by
    rw [sub_eq_add_neg]
    refine (card_le_card ((colSupp_add_subset s (-u)).trans
      (union_subset_union hsupp le_rfl))).trans ?_
    refine (card_union_le _ _).trans (le_of_eq ?_)
    congr 2
    ext j
    simp [colSupp, col, funext_iff]
  have h2 : (rowSupp (s - u)).card ≤ (rowSupp y).card + (rowSupp v).card := by
    rw [hc]
    exact (card_le_card ((rowSupp_add_subset s' v).trans
      (union_subset_union hsupp' le_rfl))).trans (card_union_le _ _)
  have h3 : hammingNorm (s - s') ≤
      Fintype.card A * (colSupp x).card + Fintype.card B * (rowSupp y).card :=
    (hammingNorm_sub_le s s').trans (add_le_add
      ((hammingNorm_le_card_mul_colSupp s).trans (Nat.mul_le_mul_left _ (card_le_card hsupp)))
      ((hammingNorm_le_card_mul_rowSupp s').trans
        (Nat.mul_le_mul_left _ (card_le_card hsupp'))))
  have h1' : ((colSupp (s - u)).card : ℝ) ≤ (colSupp x).card + (colSupp u).card := by
    exact_mod_cast h1
  have h2' : ((rowSupp (s - u)).card : ℝ) ≤ (rowSupp y).card + (rowSupp v).card := by
    exact_mod_cast h2
  have h3' : (hammingNorm (s - s') : ℝ) ≤
      Fintype.card A * (colSupp x).card + Fintype.card B * (rowSupp y).card := by
    exact_mod_cast h3
  set X : ℝ := ((colSupp x).card : ℝ)
  set Y : ℝ := ((rowSupp y).card : ℝ)
  have hX : 0 ≤ X := Nat.cast_nonneg _
  have hY : 0 ≤ Y := Nat.cast_nonneg _
  have h4 : (Fintype.card A : ℝ) * X + Fintype.card B * Y ≤ Δ * (X + Y) := by
    nlinarith
  have h5 : ((colSupp u).card + (rowSupp v).card : ℝ) ≤ Δ / d₂ * (X + Y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd₂]
    linarith
  linarith

end LinearCode
