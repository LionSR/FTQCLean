/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.CourantFischer

/-!
# Weyl's eigenvalue inequalities

For self-adjoint operators `S, T` on an `n`-dimensional inner product space, with eigenvalues
sorted decreasingly:

* `weyl_add`: **Weyl's inequality** `λ_{i+j}(S + T) ≤ λ_i(S) + λ_j(T)` for `i + j < n`;
* `eigenvalue_perturbation`: **Weyl's perturbation bound**.  If `|re ⟪T x, x⟫| ≤ c ‖x‖²` for
  all `x` (e.g. `c = ‖T‖`), then `|λ_k(S + T) - λ_k(S)| ≤ c` for every `k`.  Eigenvalues of
  self-adjoint operators are `1`-Lipschitz functions of the operator.

Both follow from the Courant–Fischer principle.  For the first we need a vector in the
intersection of three subspaces of dimensions `i + j + 1`, `n - i` and `n - j`
(`finrank_inf_ge`).
-/

open RCLike Module Submodule CourantFischer

namespace WeylInequalities

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {n : ℕ} (hn : finrank 𝕜 E = n)

include hn in
/-- `dim (A ∩ B) ≥ dim A + dim B - n`. -/
lemma finrank_inf_ge (A B : Submodule 𝕜 E) :
    finrank 𝕜 A + finrank 𝕜 B ≤ finrank 𝕜 ↥(A ⊓ B) + n := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hsup : finrank 𝕜 ↥(A ⊔ B) ≤ n := hn ▸ Submodule.finrank_le _
  omega

/-- **Weyl's inequality** `λ_{i+j}(S + T) ≤ λ_i(S) + λ_j(T)`. -/
theorem weyl_add {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hST : (S + T).IsSymmetric) (i j : ℕ) (hij : i + j < n) :
    hST.eigenvalues hn ⟨i + j, hij⟩ ≤
      hS.eigenvalues hn ⟨i, by omega⟩ + hT.eigenvalues hn ⟨j, by omega⟩ := by
  set V := span 𝕜 (Set.range fun l : (Finset.Iic (⟨i + j, hij⟩ : Fin n)) =>
    hST.eigenvectorBasis hn l)
  set BS := span 𝕜 (Set.range fun l : (Finset.Ici (⟨i, by omega⟩ : Fin n)) =>
    hS.eigenvectorBasis hn l)
  set BT := span 𝕜 (Set.range fun l : (Finset.Ici (⟨j, by omega⟩ : Fin n)) =>
    hT.eigenvectorBasis hn l)
  have hV : finrank 𝕜 V = i + j + 1 := by rw [finrank_span, Fin.card_Iic]
  have hBS : finrank 𝕜 BS = n - i := by rw [finrank_span, Fin.card_Ici]
  have hBT : finrank 𝕜 BT = n - j := by rw [finrank_span, Fin.card_Ici]
  have h1 := finrank_inf_ge hn V BS
  have h2 := finrank_inf_ge hn (V ⊓ BS) BT
  obtain ⟨x, hx, hxBT, hx0⟩ := exists_mem_inf_ne_zero hn (V ⊓ BS) BT (by omega)
  have a1 := le_of_mem_top hn hST ⟨i + j, hij⟩ hx.1
  have a2 := le_of_mem_bot hn hS ⟨i, by omega⟩ hx.2
  have a3 := le_of_mem_bot hn hT ⟨j, by omega⟩ hxBT
  rw [LinearMap.add_apply, inner_add_left, map_add] at a1
  have hx2 : 0 < ‖x‖ ^ 2 := by positivity
  have : hST.eigenvalues hn ⟨i + j, hij⟩ * ‖x‖ ^ 2 ≤
      (hS.eigenvalues hn ⟨i, by omega⟩ + hT.eigenvalues hn ⟨j, by omega⟩) * ‖x‖ ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right this hx2

/-- **Weyl's perturbation bound.** -/
theorem eigenvalue_perturbation {S T : E →ₗ[𝕜] E} (hS : S.IsSymmetric)
    (hST : (S + T).IsSymmetric) {c : ℝ} (hc : ∀ x, |re (inner 𝕜 (T x) x)| ≤ c * ‖x‖ ^ 2)
    (k : Fin n) : |hST.eigenvalues hn k - hS.eigenvalues hn k| ≤ c := by
  rw [abs_le]
  constructor
  · -- `λ_k(S) ≤ λ_k(S + T) + c`
    obtain ⟨V, hVdim, hV⟩ := exists_subspace_le hn hS k
    obtain ⟨x, hxV, hx0, hxST⟩ := exists_mem_le_of_finrank hn hST k V hVdim.ge
    have h1 := hV x hxV
    have h2 := (abs_le.1 (hc x)).2
    rw [LinearMap.add_apply, inner_add_left, map_add] at hxST
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have : hS.eigenvalues hn k * ‖x‖ ^ 2 ≤ (hST.eigenvalues hn k + c) * ‖x‖ ^ 2 := by
      nlinarith [(abs_le.1 (hc x)).1]
    have := le_of_mul_le_mul_right this hx2
    linarith
  · -- `λ_k(S + T) ≤ λ_k(S) + c`
    obtain ⟨V, hVdim, hV⟩ := exists_subspace_le hn hST k
    obtain ⟨x, hxV, hx0, hxS⟩ := exists_mem_le_of_finrank hn hS k V hVdim.ge
    have h1 := hV x hxV
    rw [LinearMap.add_apply, inner_add_left, map_add] at h1
    have h2 := (abs_le.1 (hc x)).2
    have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    have : hST.eigenvalues hn k * ‖x‖ ^ 2 ≤ (hS.eigenvalues hn k + c) * ‖x‖ ^ 2 := by
      nlinarith
    have := le_of_mul_le_mul_right this hx2
    linarith

end WeylInequalities
