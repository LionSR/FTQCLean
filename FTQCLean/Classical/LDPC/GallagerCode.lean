/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.Gallager
import FTQCLean.Binary.F2
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Gallager codes: LDPC codes with polynomial minimum distance

The parity-check matrix of Gallager's ensemble for permutations `σ₀, …, σ_{c-1}` of the bits
`Fin b × Fin r` (`Gallager.checkMatrix`) has the checks `(i, j)`, `i < c`, `j < b`; check
`(i, j)` reads the bits `q` with `σᵢ(q)` in block `j`. Every row has weight `r` and every column
weight `c`, and the code has dimension at least `n - c b` (`n = b r`).

`exists_ldpc_code` combines this with the union bound of `FTQCLean.Classical.LDPC.Gallager`:
**for `c ≥ 4`, `r > 0` and `16 D⁷ r⁴ ≤ n` there is a binary code of length `n` with an
`(r, c)`-regular parity-check matrix, dimension at least `n - c b`, and minimum distance
greater than `D`.** With `c = 4`, `r = 8` this gives codes of rate at least `1/2` and distance
of order `n^{1/7}`.

Source: R. G. Gallager, *Low-Density Parity-Check Codes* (1963), Chapter 2.
-/

open Finset Equiv Matrix

namespace Gallager

variable {b r c : ℕ}

/-- The parity-check matrix of the Gallager code of the permutations `σ`. -/
def checkMatrix (σ : Fin c → Perm (Fin b × Fin r)) :
    Matrix (Fin c × Fin b) (Fin b × Fin r) F2 :=
  fun ij q => if (σ ij.1 q).1 = ij.2 then 1 else 0

/-- The support of a binary vector. -/
def supp {α : Type*} [Fintype α] (x : α → F2) : Finset α := univ.filter (x · ≠ 0)

theorem sum_eq_card_supp {α : Type*} (A : Finset α) (x : α → F2) :
    ∑ q ∈ A, x q = (#(A.filter (x · ≠ 0)) : F2) := by
  have hx : ∀ q, x q = if x q ≠ 0 then 1 else 0 := fun q => by
    by_cases h : x q = 0
    · simp [h]
    · simp [F2.eq_one_of_ne_zero h]
  rw [Finset.sum_congr rfl fun q _ => hx q, Finset.sum_boole]

theorem card_filter_map (σ : Perm (Fin b × Fin r)) (S : Finset (Fin b × Fin r)) (j : Fin b) :
    #((S.map σ.toEmbedding).filter (·.1 = j)) = #(S.filter fun q => (σ q).1 = j) := by
  rw [Finset.filter_map, card_map]
  rfl

theorem checkMatrix_mulVec_apply (σ : Fin c → Perm (Fin b × Fin r)) (x : Fin b × Fin r → F2)
    (i : Fin c) (j : Fin b) :
    (checkMatrix σ *ᵥ x) (i, j) = (#(((supp x).map (σ i).toEmbedding).filter (·.1 = j)) : F2) := by
  rw [card_filter_map]
  simp only [mulVec, dotProduct, checkMatrix, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, sum_eq_card_supp, supp, Finset.filter_filter, Finset.filter_filter]
  congr 2
  ext q
  simp [and_comm]

/-- **The codewords of a Gallager code** are the vectors whose support is mapped to a
block-even set by every permutation. -/
theorem checkMatrix_mulVec_eq_zero_iff (σ : Fin c → Perm (Fin b × Fin r))
    (x : Fin b × Fin r → F2) :
    checkMatrix σ *ᵥ x = 0 ↔ ∀ i, BlockEven ((supp x).map (σ i).toEmbedding) := by
  constructor
  · intro h i j
    have := congrFun h (i, j)
    rw [checkMatrix_mulVec_apply, Pi.zero_apply] at this
    exact (ZMod.natCast_eq_zero_iff_even).1 this
  · intro h
    funext ⟨i, j⟩
    rw [checkMatrix_mulVec_apply, Pi.zero_apply]
    exact (ZMod.natCast_eq_zero_iff_even).2 (h i j)

theorem card_block (j : Fin b) : #(univ.filter fun p : Fin b × Fin r => p.1 = j) = r := by
  have : (univ.filter fun p : Fin b × Fin r => p.1 = j) = {j} ×ˢ univ := by
    ext ⟨p1, p2⟩; simp [eq_comm]
  rw [this, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

/-- **Every check of a Gallager code reads `r` bits.** -/
theorem hammingNorm_row (σ : Fin c → Perm (Fin b × Fin r)) (ij : Fin c × Fin b) :
    hammingNorm (checkMatrix σ ij) = r := by
  unfold hammingNorm
  have : (univ.filter fun q => checkMatrix σ ij q ≠ 0) =
      (univ.filter fun p : Fin b × Fin r => p.1 = ij.2).map (σ ij.1).symm.toEmbedding := by
    ext q
    by_cases h : (σ ij.1 q).1 = ij.2 <;> simp [checkMatrix, h]
  rw [this, card_map, card_block]

/-- **Every bit of a Gallager code is read by `c` checks**, one in each layer. -/
theorem hammingNorm_col (σ : Fin c → Perm (Fin b × Fin r)) (q : Fin b × Fin r) :
    hammingNorm (fun ij => checkMatrix σ ij q) = c := by
  unfold hammingNorm
  have : (univ.filter fun ij : Fin c × Fin b => checkMatrix σ ij q ≠ 0) =
      univ.image fun i => (i, (σ i q).1) := by
    ext ⟨i, j⟩
    by_cases h : (σ i q).1 = j <;> simp [checkMatrix, h]
  rw [this, card_image_of_injective _ fun i i' h => (Prod.mk.inj h).1, card_univ,
    Fintype.card_fin]

/-- **A Gallager code has dimension at least `n - c b`.** -/
theorem finrank_ker_add (σ : Fin c → Perm (Fin b × Fin r)) :
    b * r ≤ Module.finrank F2 (LinearMap.ker (checkMatrix σ).mulVecLin) + c * b := by
  have h := LinearMap.finrank_range_add_finrank_ker (checkMatrix σ).mulVecLin
  have h2 : Module.finrank F2 (LinearMap.range (checkMatrix σ).mulVecLin) ≤ c * b := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    simp
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- **Gallager codes with large distance exist.** For `c ≥ 4` layers, row weight `r > 0` and
`16 D⁷ r⁴ ≤ n = b r`, some Gallager code has no nonzero codeword of weight at most `D`. -/
theorem exists_ldpc_code {D : ℕ} (hr : 0 < r) (hc : 4 ≤ c) (hD : 16 * D ^ 7 * r ^ 4 ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ ij, hammingNorm (H ij) = r) ∧ (∀ q, hammingNorm (fun ij => H ij q) = c) ∧
      b * r ≤ Module.finrank F2 (LinearMap.ker H.mulVecLin) + c * b ∧
      ∀ x, x ≠ 0 → H *ᵥ x = 0 → D < hammingNorm x := by
  obtain ⟨σ, hσ⟩ := exists_noSmallSupport (c := c) hr hc hD
  refine ⟨checkMatrix σ, hammingNorm_row σ, hammingNorm_col σ, finrank_ker_add σ,
    fun x hx hHx => ?_⟩
  by_contra hle
  push Not at hle
  have hne : (supp x).Nonempty := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hx
    exact ⟨q, mem_filter.2 ⟨mem_univ _, hq⟩⟩
  obtain ⟨i, hi⟩ := hσ (supp x) hne hle
  exact hi ((checkMatrix_mulVec_eq_zero_iff σ x).1 hHx i)

end Gallager
