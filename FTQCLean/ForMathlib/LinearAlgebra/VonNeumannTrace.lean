/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.SchurMajorization
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Von Neumann's trace inequality and the Hoffman–Wielandt inequality

Let `S, T` be self-adjoint on an `n`-dimensional inner product space, with eigenvalues
`μ₀ ≥ ⋯ ≥ μ_{n-1}` and `λ₀ ≥ ⋯ ≥ λ_{n-1}`.

* `re_trace_comp_eq`: `re tr(S T) = ∑ⱼ μⱼ re ⟪T vⱼ, vⱼ⟫` in the eigenbasis `v` of `S`;
* `re_trace_comp_le` (**von Neumann trace inequality**, Hermitian case):
  `re tr(S T) ≤ ∑ⱼ μⱼ λⱼ`;
* `re_trace_comp_self`: `re tr(T T) = ∑ⱼ λⱼ²`, and `re tr(A A) = ∑ᵢ ‖A eᵢ‖²` for every
  orthonormal basis `e` and symmetric `A` (`re_trace_comp_self_eq_sum_norm_sq`);
* `hoffman_wielandt`: `∑ⱼ (μⱼ - λⱼ)² ≤ ∑ᵢ ‖(S - T) eᵢ‖² = ‖S - T‖²_F`.

The proof combines Schur's majorization (the diagonal of `T` in the eigenbasis of `S` is
majorized by the spectrum of `T`) with Abel summation (`abel_nonneg`).

## References

* J. von Neumann, *Some matrix-inequalities and metrization of matric-space*,
  Tomsk Univ. Rev. 1 (1937).
* A. J. Hoffman and H. W. Wielandt, *The variation of the spectrum of a normal matrix*,
  Duke Math. J. 20 (1953).
-/

open RCLike Module Finset CourantFischer

namespace VonNeumannTrace

/-- **Abel summation.**  If the partial sums of `δ` are nonnegative and the total is zero, then
pairing with a nonincreasing `μ` gives a nonnegative sum. -/
theorem abel_nonneg {n : ℕ} (μ δ : ℕ → ℝ) (hμ : ∀ m, m + 1 < n → μ (m + 1) ≤ μ m)
    (hP : ∀ m ≤ n, 0 ≤ ∑ j ∈ range m, δ j) (hPn : ∑ j ∈ range n, δ j = 0) :
    0 ≤ ∑ j ∈ range n, μ j * δ j := by
  have key : ∀ m ≤ n, μ m * ∑ j ∈ range m, δ j ≤ ∑ j ∈ range m, μ j * δ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hP1 := hP (m + 1) hm
      rw [sum_range_succ] at hP1 ⊢
      rw [sum_range_succ]
      have : μ (m + 1) * (∑ j ∈ range m, δ j + δ m) ≤ μ m * (∑ j ∈ range m, δ j + δ m) := by
        rcases lt_or_eq_of_le hm with h | h
        · exact mul_le_mul_of_nonneg_right (hμ m h) hP1
        · have h0 : ∑ j ∈ range m, δ j + δ m = 0 := by
            rw [← sum_range_succ, h, hPn]
          rw [h0, mul_zero, mul_zero]
      linarith
  have := key n le_rfl
  rwa [hPn, mul_zero] at this

/-- Extension of a `Fin n`-indexed family by zero. -/
noncomputable def ext {n : ℕ} (f : Fin n → ℝ) (m : ℕ) : ℝ := if h : m < n then f ⟨m, h⟩ else 0

lemma sum_ext {n : ℕ} (f : Fin n → ℝ) : ∑ m ∈ range n, ext f m = ∑ j, f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by simp [ext, j.isLt]

lemma sum_range_ext {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    ∑ m ∈ range k, ext f m = ∑ j ∈ univ.filter (fun j : Fin n => (j : ℕ) < k), f j := by
  rw [sum_filter]
  have h1 : ∑ j : Fin n, (if (j : ℕ) < k then f j else 0) =
      ∑ m ∈ range n, (if m < k then ext f m else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun m => if m < k then ext f m else 0) n]
    exact sum_congr rfl fun j _ => by simp [ext, j.isLt]
  rw [h1, ← sum_filter]
  congr 1
  ext m
  simp only [mem_filter, mem_range]
  omega

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n) {S T : E →ₗ[𝕜] E}
  (hS : S.IsSymmetric) (hT : T.IsSymmetric)

/-- Pairing the spectrum of `S` with the diagonal of `T` in the eigenbasis of `S` is dominated
by pairing the two spectra. -/
theorem sum_mul_diag_le :
    ∑ j, hS.eigenvalues hn j *
        re (inner 𝕜 (T (hS.eigenvectorBasis hn j)) (hS.eigenvectorBasis hn j)) ≤
      ∑ j, hS.eigenvalues hn j * hT.eigenvalues hn j := by
  set v := hS.eigenvectorBasis hn
  set μ := hS.eigenvalues hn
  set d : Fin n → ℝ := fun j => re (inner 𝕜 (T (v j)) (v j))
  set l := hT.eigenvalues hn
  have h := abel_nonneg (n := n) (ext μ) (ext fun j => l j - d j) ?_ ?_ ?_
  · have : ∑ m ∈ range n, ext μ m * ext (fun j => l j - d j) m = ∑ j, μ j * (l j - d j) := by
      rw [← sum_ext]
      exact sum_congr rfl fun m hm => by simp [ext, mem_range.1 hm]
    rw [this] at h
    simp only [mul_sub, sum_sub_distrib] at h
    linarith
  · intro m hm
    simp only [ext, hm, show m < n by omega, ↓reduceDIte]
    exact hS.eigenvalues_antitone hn (Fin.mk_le_mk.2 (by omega))
  · intro m hm
    rw [sum_range_ext hm, sum_sub_distrib, sub_nonneg]
    have := SchurMajorization.sum_diag_le hn hT v (univ.filter fun j : Fin n => (j : ℕ) < m)
    rwa [KyFan.card_filter_lt hm] at this
  · rw [sum_ext, sum_sub_distrib, sub_eq_zero]
    exact (SchurMajorization.sum_diag_eq hn hT v).symm

omit hT in
include hS in
/-- The trace of `S T` in the eigenbasis of `S`. -/
theorem re_trace_comp_eq (T : E →ₗ[𝕜] E) :
    re (LinearMap.trace 𝕜 E (S ∘ₗ T)) = ∑ j, hS.eigenvalues hn j *
        re (inner 𝕜 (T (hS.eigenvectorBasis hn j)) (hS.eigenvectorBasis hn j)) := by
  rw [LinearMap.trace_eq_sum_inner _ (hS.eigenvectorBasis hn), map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, ← hS, hS.apply_eigenvectorBasis, inner_smul_left, conj_ofReal,
    re_ofReal_mul, inner_re_symm]

/-- **Von Neumann's trace inequality** (self-adjoint case): `re tr(S T) ≤ ∑ⱼ μⱼ λⱼ`. -/
theorem re_trace_comp_le :
    re (LinearMap.trace 𝕜 E (S ∘ₗ T)) ≤ ∑ j, hS.eigenvalues hn j * hT.eigenvalues hn j := by
  rw [re_trace_comp_eq hn hS]
  exact sum_mul_diag_le hn hS hT

omit hS in
include hT in
/-- `re tr(T²) = ∑ⱼ λⱼ²`. -/
theorem re_trace_comp_self :
    re (LinearMap.trace 𝕜 E (T ∘ₗ T)) = ∑ j, hT.eigenvalues hn j ^ 2 := by
  rw [re_trace_comp_eq hn hT]
  refine sum_congr rfl fun j _ => ?_
  rw [hT.apply_eigenvectorBasis, inner_smul_left, conj_ofReal, re_ofReal_mul,
    inner_self_eq_norm_sq, (hT.eigenvectorBasis hn).orthonormal.1 j]
  ring

omit [FiniteDimensional 𝕜 E] in
/-- `re tr(A²) = ∑ᵢ ‖A eᵢ‖²` (the squared Frobenius norm) for symmetric `A` and any
orthonormal basis `e`. -/
theorem re_trace_comp_self_eq_sum_norm_sq {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) :
    re (LinearMap.trace 𝕜 E (A ∘ₗ A)) = ∑ i, ‖A (e i)‖ ^ 2 := by
  rw [LinearMap.trace_eq_sum_inner _ e, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, ← hA, inner_self_eq_norm_sq]

/-- **Hoffman–Wielandt inequality** (self-adjoint case): matching the sorted spectra,
`∑ⱼ (μⱼ - λⱼ)² ≤ ‖S - T‖²_F`. -/
theorem hoffman_wielandt {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) :
    ∑ j, (hS.eigenvalues hn j - hT.eigenvalues hn j) ^ 2 ≤ ∑ i, ‖(S - T) (e i)‖ ^ 2 := by
  rw [← re_trace_comp_self_eq_sum_norm_sq (hS.sub hT) e]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, map_sub]
  rw [LinearMap.trace_comp_comm' S T, re_trace_comp_self hn hS, re_trace_comp_self hn hT]
  have h := re_trace_comp_le hn hS hT
  have e1 : ∑ j, (hS.eigenvalues hn j - hT.eigenvalues hn j) ^ 2 =
      ∑ j, hS.eigenvalues hn j ^ 2 - 2 * ∑ j, hS.eigenvalues hn j * hT.eigenvalues hn j +
        ∑ j, hT.eigenvalues hn j ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e1]
  linarith

end VonNeumannTrace
