/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.InertiaBound

/-!
# Perron–Frobenius for symmetric nonnegative matrices

Let `A` be a real symmetric matrix with nonnegative entries, viewed as the self-adjoint
operator `T = toEuclideanLin A`, with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯`.

* `eq_smul_of_re_inner_eq` (any self-adjoint `T`): a maximiser of the Rayleigh quotient,
  `re ⟪T x, x⟫ = λ₀ ‖x‖²`, is an eigenvector, `T x = λ₀ x`;
* `abs_inner_le`: `|⟪T x, x⟫| ≤ ⟪T |x|, |x|⟫`, where `|x|` is the entrywise absolute value;
* `abs_eigenvalue_le` (**spectral radius**): `|λⱼ| ≤ λ₀` for every `j`;
* `exists_nonneg_eigenvector` (**Perron vector**): `λ₀` has an eigenvector `v ≠ 0` with
  `v ≥ 0` entrywise;
* `eigenvalue_le_of_mulVec_le` and `le_eigenvalue_of_le_mulVec` (**Collatz–Wielandt**): if
  `x > 0` entrywise and `c x ≤ A x ≤ C x`, then `c ≤ λ₀ ≤ C`;
* `minDegree_le_eigenvalue` and `eigenvalue_le_maxDegree`: for a graph,
  `δ(G) ≤ λ_max(G) ≤ Δ(G)`.

## References

* O. Perron, *Zur Theorie der Matrices*, Math. Ann. 64 (1907).
* G. Frobenius, *Über Matrizen aus nicht negativen Elementen*, Sitzungsber. Preuss. Akad.
  Wiss. (1912).
* L. Collatz, *Einschließungssatz für die charakteristischen Zahlen von Matrizen*, Math. Z. 48
  (1942).
-/

open RCLike Module Finset CourantFischer Matrix

namespace PerronFrobeniusSymm

section General

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric)

/-- A maximiser of the Rayleigh quotient is a top eigenvector. -/
theorem eq_smul_of_re_inner_eq (hpos : 0 < n) {x : E}
    (hx : re (inner 𝕜 (T x) x) = hT.eigenvalues hn ⟨0, hpos⟩ * ‖x‖ ^ 2) :
    T x = ((hT.eigenvalues hn ⟨0, hpos⟩ : ℝ) : 𝕜) • x := by
  set l0 := hT.eigenvalues hn ⟨0, hpos⟩
  have hle : ∀ j, hT.eigenvalues hn j ≤ l0 := fun j =>
    hT.eigenvalues_antitone hn (show (⟨0, hpos⟩ : Fin n) ≤ j from Nat.zero_le _)
  have hsum : ∑ j, (l0 - hT.eigenvalues hn j) * ‖coord hn hT x j‖ ^ 2 = 0 := by
    have h1 := re_inner_eq hn hT x
    have h2 := norm_sq_eq hn hT x
    rw [hx, h2, mul_sum] at h1
    simp only [sub_mul, sum_sub_distrib]
    linarith
  have hterm := (sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.2 (hle j)) (by positivity)).1 hsum
  have hrepr : (hT.eigenvectorBasis hn).repr (T x - (l0 : 𝕜) • x) = 0 := by
    ext j
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      hT.eigenvectorBasis_apply_self_apply hn, PiLp.zero_apply]
    rcases mul_eq_zero.1 (hterm j (mem_univ j)) with h | h
    · rw [show hT.eigenvalues hn j = l0 by linarith]; ring
    · have : coord hn hT x j = 0 := by simpa using h
      rw [coord] at this
      rw [this]; ring
  have := (hT.eigenvectorBasis hn).repr.map_eq_zero_iff.1 hrepr
  exact sub_eq_zero.1 this

end General

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n) (hA : A.toEuclideanLin.IsSymmetric)

/-- Entrywise absolute value. -/
noncomputable def absv (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun i => |x i|

omit [Fintype V] [DecidableEq V] in
@[simp] lemma absv_apply (x : EuclideanSpace ℝ V) (i : V) : absv x i = |x i| := rfl

omit [DecidableEq V] in
lemma norm_absv (x : EuclideanSpace ℝ V) : ‖absv x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq]

lemma inner_toEuclideanLin (x y : EuclideanSpace ℝ V) :
    inner ℝ (A.toEuclideanLin x) y = ∑ i, ∑ j, A i j * x j * y i := by
  simp only [PiLp.inner_apply, ofLp_toLpLin, mulVec, dotProduct,
    RCLike.inner_apply, map_sum, conj_trivial]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

/-- The quadratic form of a nonnegative matrix is maximised in absolute value on `|x|`. -/
lemma abs_inner_le (hnn : ∀ i j, 0 ≤ A i j) (x : EuclideanSpace ℝ V) :
    |inner ℝ (A.toEuclideanLin x) x| ≤ inner ℝ (A.toEuclideanLin (absv x)) (absv x) := by
  rw [inner_toEuclideanLin, inner_toEuclideanLin]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  rw [abs_mul, abs_mul, abs_of_nonneg (hnn i j), absv_apply, absv_apply]

include hA in
lemma inner_eigenvector (j : Fin n) :
    inner ℝ (A.toEuclideanLin (hA.eigenvectorBasis hn j)) (hA.eigenvectorBasis hn j) =
      hA.eigenvalues hn j := by
  rw [hA.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (hA.eigenvectorBasis hn).orthonormal.1 j]
  simp

include hA in
lemma inner_le_top (hpos : 0 < n) (x : EuclideanSpace ℝ V) :
    inner ℝ (A.toEuclideanLin x) x ≤ hA.eigenvalues hn ⟨0, hpos⟩ * ‖x‖ ^ 2 := by
  simpa using le_max hn hpos hA x

/-- **Spectral radius.**  For a symmetric nonnegative matrix, `|λⱼ| ≤ λ₀`. -/
theorem abs_eigenvalue_le (hnn : ∀ i j, 0 ≤ A i j) (hpos : 0 < n) (j : Fin n) :
    |hA.eigenvalues hn j| ≤ hA.eigenvalues hn ⟨0, hpos⟩ := by
  have h2 := inner_le_top hn hA hpos (absv (hA.eigenvectorBasis hn j))
  have h1 : ‖hA.eigenvectorBasis hn j‖ = 1 := (hA.eigenvectorBasis hn).orthonormal.1 j
  rw [norm_absv, h1, one_pow, mul_one] at h2
  rw [← inner_eigenvector hn hA j]
  exact (abs_inner_le hnn (hA.eigenvectorBasis hn j)).trans h2

/-- **Perron vector.**  The top eigenvalue has a nonnegative eigenvector. -/
theorem exists_nonneg_eigenvector (hnn : ∀ i j, 0 ≤ A i j) (hpos : 0 < n) :
    ∃ v : EuclideanSpace ℝ V, v ≠ 0 ∧ (∀ i, 0 ≤ v i) ∧
      A.toEuclideanLin v = hA.eigenvalues hn ⟨0, hpos⟩ • v := by
  set u := hA.eigenvectorBasis hn ⟨0, hpos⟩
  have hu : ‖u‖ = 1 := (hA.eigenvectorBasis hn).orthonormal.1 _
  have hnorm : ‖absv u‖ = 1 := by rw [norm_absv, hu]
  have hle := inner_le_top hn hA hpos (absv u)
  rw [hnorm, one_pow, mul_one] at hle
  have hge : hA.eigenvalues hn ⟨0, hpos⟩ ≤ inner ℝ (A.toEuclideanLin (absv u)) (absv u) := by
    rw [← inner_eigenvector hn hA]
    exact (le_abs_self _).trans (abs_inner_le hnn u)
  refine ⟨absv u, fun h => by simp [h] at hnorm, fun i => abs_nonneg _, ?_⟩
  have := eq_smul_of_re_inner_eq hn hA hpos (x := absv u)
    (by rw [hnorm, one_pow, mul_one, re_to_real]; linarith)
  simpa using this

omit [DecidableEq V] in
lemma inner_pos_of_nonneg {v : EuclideanSpace ℝ V} (hv0 : v ≠ 0) (hv : ∀ i, 0 ≤ v i)
    {x : V → ℝ} (hx : ∀ i, 0 < x i) : 0 < inner ℝ v (WithLp.toLp 2 x : EuclideanSpace ℝ V) := by
  simp only [PiLp.inner_apply]
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv0 (by ext i; simp [h i])
  refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · simpa using mul_nonneg (hx j).le (hv j)
  · simpa using mul_pos (hx i) (lt_of_le_of_ne (hv i) (Ne.symm hi))

/-- **Collatz–Wielandt, upper bound.**  If `x > 0` and `A x ≤ C x`, then `λ₀ ≤ C`. -/
theorem eigenvalue_le_of_mulVec_le (hnn : ∀ i j, 0 ≤ A i j) (hpos : 0 < n) {x : V → ℝ}
    (hx : ∀ i, 0 < x i) {C : ℝ} (h : ∀ i, (A *ᵥ x) i ≤ C * x i) :
    hA.eigenvalues hn ⟨0, hpos⟩ ≤ C := by
  obtain ⟨v, hv0, hvnn, hTv⟩ := exists_nonneg_eigenvector hn hA hnn hpos
  set X : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hvx := inner_pos_of_nonneg hv0 hvnn hx
  have h1 : inner ℝ (A.toEuclideanLin v) X = hA.eigenvalues hn ⟨0, hpos⟩ * inner ℝ v X := by
    rw [hTv, real_inner_smul_left]
  have h2 : inner ℝ v (A.toEuclideanLin X) ≤ C * inner ℝ v X := by
    simp only [X, PiLp.inner_apply, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (h i) (hvnn i)
  rw [← hA v X, h1] at h2
  exact le_of_mul_le_mul_right h2 hvx

/-- **Collatz–Wielandt, lower bound.**  If `x > 0` and `c x ≤ A x`, then `c ≤ λ₀`. -/
theorem le_eigenvalue_of_le_mulVec (hnn : ∀ i j, 0 ≤ A i j) (hpos : 0 < n) {x : V → ℝ}
    (hx : ∀ i, 0 < x i) {c : ℝ} (h : ∀ i, c * x i ≤ (A *ᵥ x) i) :
    c ≤ hA.eigenvalues hn ⟨0, hpos⟩ := by
  obtain ⟨v, hv0, hvnn, hTv⟩ := exists_nonneg_eigenvector hn hA hnn hpos
  set X : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hvx := inner_pos_of_nonneg hv0 hvnn hx
  have h1 : inner ℝ (A.toEuclideanLin v) X = hA.eigenvalues hn ⟨0, hpos⟩ * inner ℝ v X := by
    rw [hTv, real_inner_smul_left]
  have h2 : c * inner ℝ v X ≤ inner ℝ v (A.toEuclideanLin X) := by
    simp only [X, PiLp.inner_apply, mul_sum]
    refine sum_le_sum fun i _ => ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left (h i) (hvnn i)
  rw [← hA v X, h1] at h2
  exact le_of_mul_le_mul_right h2 hvx

section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]
  (hG : (G.adjMatrix ℝ).toEuclideanLin.IsSymmetric)

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_nonneg (i j : V) : 0 ≤ G.adjMatrix ℝ i j := by
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

/-- `λ_max(G) ≤ Δ(G)`. -/
theorem eigenvalue_le_maxDegree (hpos : 0 < n) :
    hG.eigenvalues hn ⟨0, hpos⟩ ≤ G.maxDegree := by
  refine eigenvalue_le_of_mulVec_le hn hG (adjMatrix_nonneg G) hpos (x := Function.const V 1)
    (fun _ => one_pos) fun i => ?_
  rw [SimpleGraph.adjMatrix_mulVec_const_apply, Function.const_apply, mul_one, mul_one]
  exact_mod_cast G.degree_le_maxDegree i

/-- `δ(G) ≤ λ_max(G)`. -/
theorem minDegree_le_eigenvalue (hpos : 0 < n) :
    (G.minDegree : ℝ) ≤ hG.eigenvalues hn ⟨0, hpos⟩ := by
  refine le_eigenvalue_of_le_mulVec hn hG (adjMatrix_nonneg G) hpos (x := Function.const V 1)
    (fun _ => one_pos) fun i => ?_
  rw [SimpleGraph.adjMatrix_mulVec_const_apply, Function.const_apply, mul_one, mul_one]
  exact_mod_cast G.minDegree_le_degree i

end Graph

end PerronFrobeniusSymm
