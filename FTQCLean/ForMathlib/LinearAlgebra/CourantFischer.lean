/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Courant–Fischer min-max principle and Weyl's inequality

Let `T` be a self-adjoint operator on an `n`-dimensional inner product space over `ℝ` or `ℂ`,
with eigenvalues `λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{n-1}` (Mathlib's `LinearMap.IsSymmetric.eigenvalues`, sorted
decreasingly) and orthonormal eigenbasis `b`.  Write `R(x) = re ⟪T x, x⟫`.

**Theorem** (Courant–Fischer).  `λ_k = max_{dim V = k+1} min_{x ∈ V, ‖x‖ = 1} R(x)`.  Precisely:

* `exists_subspace_le`: on the span `V` of `b₀, …, b_k` (dimension `k+1`),
  `λ_k ‖x‖² ≤ R(x)`;
* `exists_mem_le_of_finrank`: every subspace of dimension `≥ k+1` contains `x ≠ 0` with
  `R(x) ≤ λ_k ‖x‖²`.  Such a subspace must meet the span of `b_k, …, b_{n-1}`, whose dimension is
  `n - k`.

**Corollaries.**

* `weyl`: **Weyl's inequality** `λ_k(S + T) ≤ λ_k(S) + λ_max(T)`;
* `eigenvalues_mono`: if `T ≥ 0` then `λ_k(S) ≤ λ_k(S + T)`.  Adding a positive
  semidefinite perturbation raises every eigenvalue.
-/

open RCLike Module Submodule

namespace CourantFischer

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n)

/-- Coordinates in the orthonormal eigenbasis. -/
noncomputable abbrev coord {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) (i : Fin n) : 𝕜 :=
  ((hT.eigenvectorBasis hn).repr x).ofLp i

lemma norm_sq_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    ‖x‖ ^ 2 = ∑ i, ‖coord hn hT x i‖ ^ 2 := by
  rw [← (hT.eigenvectorBasis hn).repr.norm_map, EuclideanSpace.norm_sq_eq]

/-- The quadratic form in eigencoordinates: `R(x) = ∑ λᵢ |cᵢ|²`. -/
theorem re_inner_eq {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    re (inner 𝕜 (T x) x) = ∑ i, hT.eigenvalues hn i * ‖coord hn hT x i‖ ^ 2 := by
  set b := hT.eigenvectorBasis hn
  have h : inner 𝕜 (T x) x = ∑ i, (starRingEnd 𝕜) ((b.repr (T x)).ofLp i) * (b.repr x).ofLp i := by
    rw [← b.repr.inner_map_map, PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hT.eigenvectorBasis_apply_self_apply hn, (starRingEnd 𝕜).map_mul, conj_ofReal, mul_assoc,
    RCLike.conj_mul, ← ofReal_pow, ← ofReal_mul, ofReal_re]

lemma coord_eq_zero_of_mem {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) {s : Finset (Fin n)} {x : E}
    (hx : x ∈ span 𝕜 (Set.range fun i : s => hT.eigenvectorBasis hn i)) {j : Fin n}
    (hj : j ∉ s) : coord hn hT x j = 0 := by
  set b := hT.eigenvectorBasis hn
  have : ∀ y ∈ span 𝕜 (Set.range fun i : s => b i), inner 𝕜 (b j) y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hy
      exact b.orthonormal.2 (fun h => hj (h ▸ hi))
    | zero => exact inner_zero_right _
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul a y _ hy => rw [inner_smul_right, hy, mul_zero]
  rw [coord, OrthonormalBasis.repr_apply_apply]
  exact this x hx

/-- The span of the eigenvectors indexed by `s` has dimension `|s|`. -/
lemma finrank_span {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (s : Finset (Fin n)) :
    finrank 𝕜 (span 𝕜 (Set.range fun i : s => hT.eigenvectorBasis hn i)) = s.card := by
  exact (finrank_span_eq_card ((hT.eigenvectorBasis hn).orthonormal.linearIndependent.comp _
    Subtype.val_injective)).trans (Fintype.card_coe s)

/-- On the span of the top `k+1` eigenvectors, `λ_k ‖x‖² ≤ R(x)`. -/
theorem le_of_mem_top {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : Fin n) {x : E}
    (hx : x ∈ span 𝕜 (Set.range fun i : (Finset.Iic k) => hT.eigenvectorBasis hn i)) :
    hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x) := by
  rw [re_inner_eq hn hT, norm_sq_eq hn hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ≤ k
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (by positivity)
  · rw [coord_eq_zero_of_mem hn hT hx (by simpa using hi)]
    simp

/-- On the span of the eigenvectors `b_k, …, b_{n-1}`, `R(x) ≤ λ_k ‖x‖²`. -/
theorem le_of_mem_bot {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : Fin n) {x : E}
    (hx : x ∈ span 𝕜 (Set.range fun i : (Finset.Ici k) => hT.eigenvectorBasis hn i)) :
    re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 := by
  rw [re_inner_eq hn hT, norm_sq_eq hn hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : k ≤ i
  · exact mul_le_mul_of_nonneg_right (hT.eigenvalues_antitone hn hi) (by positivity)
  · rw [coord_eq_zero_of_mem hn hT hx (by simpa using hi)]
    simp

/-- `R(x) ≤ λ₀ ‖x‖²` for every `x`. -/
theorem le_max (hpos : 0 < n) {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (x : E) :
    re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn ⟨0, hpos⟩ * ‖x‖ ^ 2 := by
  rw [re_inner_eq hn hT, norm_sq_eq hn hT, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right
    (hT.eigenvalues_antitone hn (show (⟨0, hpos⟩ : Fin n) ≤ i from Nat.zero_le _)) (by positivity)

/-- **Courant–Fischer, max part.**  Some `(k+1)`-dimensional subspace has `λ_k ‖x‖² ≤ R(x)`
throughout. -/
theorem exists_subspace_le {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : Fin n) :
    ∃ V : Submodule 𝕜 E, finrank 𝕜 V = k + 1 ∧
      ∀ x ∈ V, hT.eigenvalues hn k * ‖x‖ ^ 2 ≤ re (inner 𝕜 (T x) x) :=
  ⟨_, by rw [finrank_span, Fin.card_Iic], fun _ hx => le_of_mem_top hn hT k hx⟩

include hn in
/-- Two subspaces whose dimensions add up to more than `n` meet nontrivially. -/
lemma exists_mem_inf_ne_zero (V W : Submodule 𝕜 E) (h : n < finrank 𝕜 V + finrank 𝕜 W) :
    ∃ x ∈ V, x ∈ W ∧ x ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hsup : finrank 𝕜 ↥(V ⊔ W) ≤ n := hn ▸ Submodule.finrank_le _
  have hne : V ⊓ W ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx.1, hx.2, hx0⟩

/-- **Courant–Fischer, min part.**  Every subspace of dimension at least `k+1` contains `x ≠ 0`
with `R(x) ≤ λ_k ‖x‖²`. -/
theorem exists_mem_le_of_finrank {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (k : Fin n)
    (V : Submodule 𝕜 E) (hV : k + 1 ≤ finrank 𝕜 V) :
    ∃ x ∈ V, x ≠ 0 ∧ re (inner 𝕜 (T x) x) ≤ hT.eigenvalues hn k * ‖x‖ ^ 2 := by
  obtain ⟨x, hxV, hxW, hx0⟩ := exists_mem_inf_ne_zero hn V
    (span 𝕜 (Set.range fun i : (Finset.Ici k) => hT.eigenvectorBasis hn i))
    (by rw [finrank_span, Fin.card_Ici]; omega)
  exact ⟨x, hxV, hx0, le_of_mem_bot hn hT k hxW⟩

/-- **Weyl's inequality**: `λ_k(S + T) ≤ λ_k(S) + λ_max(T)`. -/
theorem weyl (hpos : 0 < n) {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hST : (S + T).IsSymmetric) (k : Fin n) :
    hST.eigenvalues hn k ≤ hS.eigenvalues hn k + hT.eigenvalues hn ⟨0, hpos⟩ := by
  obtain ⟨V, hVdim, hV⟩ := exists_subspace_le hn hST k
  obtain ⟨x, hxV, hx0, hxS⟩ := exists_mem_le_of_finrank hn hS k V hVdim.ge
  have h1 := hV x hxV
  have h2 := le_max hn hpos hT x
  rw [LinearMap.add_apply, inner_add_left, map_add] at h1
  have hx : 0 < ‖x‖ ^ 2 := by positivity
  have : hST.eigenvalues hn k * ‖x‖ ^ 2 ≤
      (hS.eigenvalues hn k + hT.eigenvalues hn ⟨0, hpos⟩) * ‖x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right this hx

/-- **Monotonicity**: a positive semidefinite perturbation raises every eigenvalue. -/
theorem eigenvalues_mono {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric)
    (hST : (S + T).IsSymmetric) (hT0 : ∀ x, 0 ≤ re (inner 𝕜 (T x) x)) (k : Fin n) :
    hS.eigenvalues hn k ≤ hST.eigenvalues hn k := by
  obtain ⟨V, hVdim, hV⟩ := exists_subspace_le hn hS k
  obtain ⟨x, hxV, hx0, hxST⟩ := exists_mem_le_of_finrank hn hST k V hVdim.ge
  have h1 := hV x hxV
  have h2 := hT0 x
  rw [LinearMap.add_apply, inner_add_left, map_add] at hxST
  have hx : 0 < ‖x‖ ^ 2 := by positivity
  have : hS.eigenvalues hn k * ‖x‖ ^ 2 ≤ hST.eigenvalues hn k * ‖x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right this hx

end CourantFischer
