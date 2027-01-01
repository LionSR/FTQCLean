/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.CSSReindexComp
import FTQCLean.Stabilizer.ProductCodes.HGP

/-!
# Relabelling the factors of a hypergraph product

Relabelling the rows and columns of the second factor of a hypergraph product relabels the
qubits of the product code (`CSSCode.hgp_submatrix_right`). The cyclic repetition check
`ringRepCheck L hL` is its own transpose up to a cyclic shift of the rows
(`ringRepCheck_transpose_eq_submatrix`): row `i` of the transpose checks the bits `i - 1` and
`i`, which is row `i - 1` of the check. Together, the hypergraph product of `ringRepCheck` with
its transpose is the toric code `toricCode L hL` relabelled (`hgp_ringRepCheck_transpose`).

## Main results

* `hgpHX_submatrix_right`, `hgpHZ_submatrix_right`: the check matrices of
  `CSSCode.hgp H₁ (H₂.submatrix σ τ)`.
* `CSSCode.hgp_submatrix_right`: the code `CSSCode.hgp H₁ (H₂.submatrix σ τ)` is
  `CSSCode.hgp H₁ H₂` relabelled.
* `ringRepCheck_transpose_eq_submatrix`: the reflection identity of the cyclic repetition check.
* `hgp_ringRepCheck_transpose`: `CSSCode.hgp R Rᵀ` is the toric code relabelled.
-/

open Matrix

section Submatrix

variable {r₁ n₁ r₂ n₂ r₂' n₂' : Type*}

/-- The relabelling of the qubits `(n₁ × n₂') ⊕ (r₁ × r₂')` of a hypergraph product along
relabellings `σ` of the rows and `τ` of the columns of the second factor. -/
def hgpQubitEquiv (σ : r₂' ≃ r₂) (τ : n₂' ≃ n₂) :
    (n₁ × n₂') ⊕ (r₁ × r₂') ≃ (n₁ × n₂) ⊕ (r₁ × r₂) :=
  ((Equiv.refl n₁).prodCongr τ).sumCongr ((Equiv.refl r₁).prodCongr σ)

/-- The `X`-checks of the hypergraph product with a relabelled second factor. -/
theorem hgpHX_submatrix_right [DecidableEq r₁] [DecidableEq n₂] [DecidableEq n₂']
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (σ : r₂' ≃ r₂) (τ : n₂' ≃ n₂) :
    hgpHX H₁ (H₂.submatrix σ τ) =
      (hgpHX H₁ H₂).submatrix ((Equiv.refl r₁).prodCongr τ) (hgpQubitEquiv σ τ) := by
  ext ⟨i₁, j₂⟩ (⟨j₁, j₂'⟩ | ⟨i₁', i₂⟩) <;>
    simp [hgpQubitEquiv, τ.injective.eq_iff]

/-- The `Z`-checks of the hypergraph product with a relabelled second factor. -/
theorem hgpHZ_submatrix_right [DecidableEq n₁] [DecidableEq r₂] [DecidableEq r₂']
    (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (σ : r₂' ≃ r₂) (τ : n₂' ≃ n₂) :
    hgpHZ H₁ (H₂.submatrix σ τ) =
      (hgpHZ H₁ H₂).submatrix ((Equiv.refl n₁).prodCongr σ) (hgpQubitEquiv σ τ) := by
  ext ⟨j₁, i₂⟩ (⟨j₁', j₂⟩ | ⟨i₁, i₂'⟩) <;>
    simp [hgpQubitEquiv, σ.injective.eq_iff]

/-- **Relabelling the second factor of a hypergraph product** relabels the qubits of the
product code along `hgpQubitEquiv σ τ`. -/
theorem CSSCode.hgp_submatrix_right [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [Fintype r₂'] [Fintype n₂'] [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂]
    [DecidableEq n₂] [DecidableEq r₂'] [DecidableEq n₂'] (H₁ : Matrix r₁ n₁ F2)
    (H₂ : Matrix r₂ n₂ F2) (σ : r₂' ≃ r₂) (τ : n₂' ≃ n₂) :
    CSSCode.hgp H₁ (H₂.submatrix σ τ) = (CSSCode.hgp H₁ H₂).reindex (hgpQubitEquiv σ τ).symm := by
  ext y
  · rw [CSSCode.mem_reindex_C_X]
    change y ∈ LinearCode.ofGenerator (hgpHX H₁ (H₂.submatrix σ τ)) ↔ _
    rw [hgpHX_submatrix_right, LinearCode.mem_ofGenerator_submatrix]
    rfl
  · rw [CSSCode.mem_reindex_C_Z]
    change y ∈ LinearCode.ofGenerator (hgpHZ H₁ (H₂.submatrix σ τ)) ↔ _
    rw [hgpHZ_submatrix_right, LinearCode.mem_ofGenerator_submatrix]
    rfl

end Submatrix

section Ring

/-- The entries of the cyclic repetition check on `Fin (n + 2)`, written with the addition of
`Fin (n + 2)`: row `i` checks the bits `i` and `i + 1`. -/
theorem ringRepCheck_apply_add_one (n : ℕ) (hL : 2 ≤ n + 2) (i j : Fin (n + 2)) :
    ringRepCheck (n + 2) hL i j = if j = i ∨ j = i + 1 then 1 else 0 := by
  have h : (⟨(i.val + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩ : Fin (n + 2)) = i + 1 := by
    ext
    simp [Fin.val_add]
  rw [← h]
  rfl

/-- **Reflection identity of the cyclic repetition check**: the transpose of `ringRepCheck L hL`
is the check with its rows shifted cyclically by one, `Rᵀ i j = R (i - 1) j`. -/
theorem ringRepCheck_transpose_eq_submatrix (L : ℕ) (hL : 2 ≤ L) :
    (ringRepCheck L hL)ᵀ = (ringRepCheck L hL).submatrix (finRotate L).symm (Equiv.refl _) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  ext i j
  obtain ⟨k, rfl⟩ := (finRotate (n + 2)).surjective i
  have hk : finRotate (n + 2) k = k + 1 := finRotate_apply k
  simp only [transpose_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.refl_apply,
    ringRepCheck_apply_add_one]
  rw [hk]
  simp only [add_left_inj]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm

/-- The hypergraph product of the cyclic repetition check with its transpose is the toric code
`toricCode L hL`, with the qubits relabelled. -/
theorem hgp_ringRepCheck_transpose (L : ℕ) (hL : 2 ≤ L) :
    CSSCode.hgp (ringRepCheck L hL) (ringRepCheck L hL)ᵀ =
      (toricCode L hL).reindex (hgpQubitEquiv (finRotate L).symm (Equiv.refl _)).symm := by
  rw [ringRepCheck_transpose_eq_submatrix, CSSCode.hgp_submatrix_right]
  rfl

end Ring
