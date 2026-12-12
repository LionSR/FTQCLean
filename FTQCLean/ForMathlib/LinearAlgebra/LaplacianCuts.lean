/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum

/-!
# Laplacian eigenvalues and edge cuts

For `S ⊆ V` let `e(S, Sᶜ)` be the number of edges between `S` and its complement, and let
`μ₀ ≥ ⋯ ≥ μ_{N-1} = 0` be the Laplacian eigenvalues of a graph on `N` vertices.

* `inner_vec`: for the two-valued vector `x = a 𝟙_S + b 𝟙_{Sᶜ}`, `⟨L x, x⟩ = (a - b)² e(S, Sᶜ)`.
* `four_mul_cut_le` (spectral max-cut bound, Mohar–Poljak): `4 e(S, Sᶜ) ≤ N μ₀`, so the maximum cut
  is at most `N μ₀ / 4`.
* `fiedler_cut` (Fiedler 1973): `μ_{N-2} |S| |Sᶜ| ≤ N e(S, Sᶜ)`. The plane spanned by `𝟙` and
  `𝟙_S` meets the span of the top `N - 1` eigenvectors; on it `⟨L x, x⟩ = (a - b)² e(S, Sᶜ)`
  while `N ‖x‖² ≥ (a - b)² |S| |Sᶜ|`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973).
* B. Mohar and S. Poljak, *Eigenvalues and the max-cut problem*, Czechoslovak Math. J. 40
  (1990).
-/

open RCLike Module Finset Matrix

namespace LaplacianCuts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

/-- The two-valued vector `a` on `S`, `b` off `S`. -/
noncomputable def vec (S : Finset V) (a b : ℝ) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i => if i ∈ S then a else b

omit [Fintype V] in
@[simp] lemma vec_apply (S : Finset V) (a b : ℝ) (i : V) :
    vec S a b i = if i ∈ S then a else b := rfl

/-- The number of edges leaving `S`. -/
noncomputable def cut (S : Finset V) : ℝ :=
  ∑ i, ∑ j, if G.Adj i j ∧ i ∈ S ∧ j ∉ S then 1 else 0

lemma cut_nonneg (S : Finset V) : 0 ≤ cut G S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num

lemma inner_vec (S : Finset V) (a b : ℝ) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin (vec S a b)) (vec S a b) =
      (a - b) ^ 2 * cut G S := by
  rw [LaplacianSpectrum.inner_eq]
  have h : ∀ i j, (if G.Adj i j then (vec S a b i - vec S a b j) ^ 2 else 0) =
      (a - b) ^ 2 * ((if G.Adj i j ∧ i ∈ S ∧ j ∉ S then 1 else 0) +
        (if G.Adj j i ∧ j ∈ S ∧ i ∉ S then 1 else 0)) := by
    intro i j
    have hba : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    by_cases h : G.Adj i j <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [h, hi, hj, G.adj_comm j i, hba]
  simp_rw [h, ← mul_sum, sum_add_distrib]
  have h2 : ∑ i, ∑ j, (if G.Adj j i ∧ j ∈ S ∧ i ∉ S then (1 : ℝ) else 0) = cut G S := by
    rw [cut, sum_comm]
  rw [h2, cut]
  ring

lemma norm_sq_vec (S : Finset V) (a b : ℝ) :
    ‖vec S a b‖ ^ 2 = a ^ 2 * #S + b ^ 2 * #Sᶜ := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [vec_apply, Real.norm_eq_abs, sq_abs, apply_ite (· ^ 2)]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter,
    univ_inter]
  simp only [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff]
  ring

lemma card_add_compl (S : Finset V) : (#S : ℝ) + #Sᶜ = Fintype.card V := by
  exact_mod_cast card_add_card_compl S

include hL in
/-- **Spectral max-cut bound**: `4 e(S, Sᶜ) ≤ N μ₀`. -/
theorem four_mul_cut_le (hpos : 0 < n) (S : Finset V) :
    4 * cut G S ≤ Fintype.card V * hL.eigenvalues hn ⟨0, hpos⟩ := by
  have h := CourantFischer.le_max hn hpos hL (vec S 1 (-1))
  rw [re_to_real, inner_vec, norm_sq_vec] at h
  have := card_add_compl S
  norm_num at h
  rw [this] at h
  linarith

include hL in
/-- **Fiedler's cut bound**: `μ_{N-2} |S| |Sᶜ| ≤ N e(S, Sᶜ)`. -/
theorem fiedler_cut (h2 : 2 ≤ n) (S : Finset V) :
    hL.eigenvalues hn ⟨n - 2, by omega⟩ * #S * #Sᶜ ≤ Fintype.card V * cut G S := by
  set μ := hL.eigenvalues hn ⟨n - 2, by omega⟩
  have hN : (Fintype.card V : ℝ) = #S + #Sᶜ := (card_add_compl S).symm
  have hc := cut_nonneg G S
  rcases le_or_gt μ 0 with hμ | hμ
  · have : μ * #S * #Sᶜ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hμ (by positivity))
        (by positivity)
    nlinarith [hN ▸ (by positivity : (0 : ℝ) ≤ #S + #Sᶜ)]
  -- the plane spanned by `𝟙` and `𝟙_S`
  by_cases hS : S = ∅
  · subst hS; simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]; positivity
  by_cases hSc : Sᶜ = ∅
  · rw [hSc]; simp only [card_empty, Nat.cast_zero, mul_zero]; positivity
  obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hS
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hSc
  rw [mem_compl] at hj
  set W := Submodule.span ℝ {vec S 1 1, vec S 1 0}
  have hli : LinearIndependent ℝ ![vec S 1 1, vec S 1 0] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hi' := congrArg (fun x : EuclideanSpace ℝ V => x i) hst
    have hj' := congrArg (fun x : EuclideanSpace ℝ V => x j) hst
    simp only [PiLp.add_apply, PiLp.smul_apply, vec_apply, hi, ↓reduceIte, smul_eq_mul,
      mul_one, PiLp.zero_apply, hj, mul_zero, add_zero] at hi' hj'
    exact ⟨hj', by simpa [hj'] using hi'⟩
  have hW : finrank ℝ W = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
  set k : Fin n := ⟨n - 2, by omega⟩
  obtain ⟨x, hxW, hxT, hx0⟩ := CourantFischer.exists_mem_inf_ne_zero hn W
    (Submodule.span ℝ (Set.range fun i : (Finset.Iic k) => hL.eigenvectorBasis hn i))
    (by rw [hW, CourantFischer.finrank_span, Fin.card_Iic]; simp [k]; omega)
  have hle := CourantFischer.le_of_mem_top hn hL k hxT
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hxW
  have hform : s • vec S 1 1 + t • vec S 1 0 = vec S (s + t) s := by
    ext v; by_cases hv : v ∈ S <;> simp [hv]
  rw [hform] at hle hx0
  rw [re_to_real, inner_vec, norm_sq_vec] at hle
  have hst : (s + t - s) ^ 2 * (#S * #Sᶜ) ≤
      (#S + #Sᶜ) * ((s + t) ^ 2 * #S + s ^ 2 * #Sᶜ) := by
    nlinarith [sq_nonneg ((s + t) * #S + s * #Sᶜ)]
  rcases eq_or_ne t 0 with ht | ht
  · subst ht
    have : vec S (s + 0) s = s • vec S 1 1 := by ext v; by_cases hv : v ∈ S <;> simp [hv]
    rw [add_zero, sub_self] at hle
    have hs : s ≠ 0 := by rintro rfl; exact hx0 (by ext v; simp)
    have hpos : 0 < (s + 0) ^ 2 * #S + s ^ 2 * #Sᶜ := by
      have : (0 : ℝ) < #S := by exact_mod_cast card_pos.2 ⟨i, hi⟩
      have hs2 : 0 < s ^ 2 := by positivity
      rw [add_zero]
      positivity
    nlinarith
  · have ht2 : 0 < t ^ 2 := by positivity
    rw [show s + t - s = t by ring] at hst hle
    have h1 : μ * (t ^ 2 * (#S * #Sᶜ)) ≤ t ^ 2 * ((#S + #Sᶜ) * cut G S) := by
      calc μ * (t ^ 2 * (#S * #Sᶜ)) ≤ μ * ((#S + #Sᶜ) * ((s + t) ^ 2 * #S + s ^ 2 * #Sᶜ)) :=
            mul_le_mul_of_nonneg_left hst hμ.le
        _ = (#S + #Sᶜ) * (μ * ((s + t) ^ 2 * #S + s ^ 2 * #Sᶜ)) := by ring
        _ ≤ (#S + #Sᶜ) * (t ^ 2 * cut G S) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = t ^ 2 * ((#S + #Sᶜ) * cut G S) := by ring
    rw [hN]
    have h1' : t ^ 2 * (μ * #S * #Sᶜ) ≤ t ^ 2 * ((#S + #Sᶜ) * cut G S) := by linarith
    exact le_of_mul_le_mul_left h1' ht2

end LaplacianCuts
