/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ClusterSearch
import FTQCLean.Stabilizer.TwoBlockShift

/-!
# Distances of bivariate bicycle codes by growing clusters

The search `ClusterSearch.grow` for a bivariate bicycle code. The code is invariant under the
translations of the group, so it suffices to grow the clusters from the two qubits of the origin.
The checks of the matrix of the search are the `Z`-checks, numbered by any bijection, and its
other rows are `Z`-logical operators; the theorem below needs only tables of bit masks, which a
particular code checks by evaluation.

## Main statements

* `ClusterSearch.xDistGE_bivariateBicycle_of_grow`: the `X`-distance of a bivariate bicycle
  code from a search from the two qubits of the origin.
-/

open Matrix

namespace ClusterSearch

variable {ℓ m : ℕ} [NeZero ℓ] [NeZero m] {A B : Finset (ZMod ℓ × ZMod m)}

/-- An `X`-logical candidate of a bivariate bicycle code is checked by any numbering of the
`Z`-checks. -/
theorem forall_castAdd_eq_zero_iff_bivariateBicycle {n N k : ℕ}
    (e : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) ≃ Fin n) (σ : Fin N ≃ ZMod ℓ × ZMod m)
    (M : Matrix (Fin (N + k)) (Fin n) F2)
    (hM : ∀ j q, M (Fin.castAdd k j) q = bbHZ ℓ m A B (σ j) (e.symm q))
    (v : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) → F2) :
    (∀ j : Fin N, (M *ᵥ (v ∘ e.symm)) (Fin.castAdd k j) = 0) ↔
      v ∈ (CSSCode.bivariateBicycle ℓ m A B).C_Z.dual := by
  rw [CSSCode.bivariateBicycle, CSSCode.abelianTwoBlock, CSSCode.ofCommuting,
    CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  change _ ↔ bbHZ ℓ m A B *ᵥ v = 0
  have key : ∀ j, (M *ᵥ (v ∘ e.symm)) (Fin.castAdd k j) = (bbHZ ℓ m A B *ᵥ v) (σ j) := by
    intro j
    simp only [Matrix.mulVec, dotProduct, hM, Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  simp only [key]
  constructor
  · intro h
    funext g
    simpa using h (σ.symm g)
  · intro h j
    exact congrFun h (σ j)

/-- **The `X`-distance of a bivariate bicycle code from a search** from the two qubits of the
origin. The checks of the matrix `M` are the `Z`-checks, and the masks `rowMask` are the
`X`-checks. -/
theorem xDistGE_bivariateBicycle_of_grow {n N k : ℕ}
    (e : (ZMod ℓ × ZMod m) ⊕ (ZMod ℓ × ZMod m) ≃ Fin n) (σ : Fin N ≃ ZMod ℓ × ZMod m)
    (M : Matrix (Fin (N + k)) (Fin n) F2)
    (hM : ∀ j q, M (Fin.castAdd k j) q = bbHZ ℓ m A B (σ j) (e.symm q))
    (hk : (CSSCode.bivariateBicycle ℓ m A B).toStabCode.numLogical = k) {col : ℕ → ℕ}
    (hcol : ∀ i : Fin n, matrixCode M (Pi.single i 1) = col i)
    (rowMask : ZMod ℓ × ZMod m → ℕ)
    (hrow : ∀ g, ∀ q : Fin n, bbHX ℓ m A B g (e.symm q) = if (rowMask g).testBit q then 1 else 0)
    (hrowCode : ∀ g, maskCode col n (rowMask g) >>> N = 0) (xm : Fin k → ℕ)
    (hxZ : ∀ i, maskCode col n (xm i) &&& (2 ^ N - 1) = 0)
    (hxbit : ∀ i j : Fin k, (maskCode col n (xm i)).testBit (N + j) = decide (i = j))
    {nbr : ℕ → List ℕ} {w : ℕ}
    (hnbr : ∀ (i : Fin n) (c : ℕ), c < N → (col i).testBit c = true → i.val ∈ nbr c)
    (hw : ∀ i : Fin n, SyndromeSearch.pop N (col i &&& (2 ^ N - 1)) ≤ w) {K : ℕ}
    {starts : List ℕ} (hS : branch (grow col nbr (2 ^ N - 1) w K) col starts 0 = true)
    (h0 : (e (Sum.inl 0)).val ∈ starts) (h1 : (e (Sum.inr 0)).val ∈ starts) :
    (CSSCode.bivariateBicycle ℓ m A B).XDistGE (K + 2) := by
  refine xDistGE_of_matrix _ e M (forall_castAdd_eq_zero_iff_bivariateBicycle e σ M hM)
    ?_ hk hcol xm hxZ hxbit hnbr hw hS ?_
  · exact forall_natAdd_eq_zero_of_rows M e (bbHX ℓ m A B)
      (mulVec_row_eq_zero_of_masks M hcol e _ rowMask hrow hrowCode)
  · intro u hu hX
    have hne : ∃ q, u q ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hX (by rw [show u = 0 from funext h]; exact zero_mem _)
    obtain ⟨q, hq⟩ := hne
    obtain ⟨g, hg⟩ : ∃ g : ZMod ℓ × ZMod m,
        u (twoBlockShift g (Sum.inl 0)) ≠ 0 ∨ u (twoBlockShift g (Sum.inr 0)) ≠ 0 := by
      rcases q with g | g
      · exact ⟨g, Or.inl (by simpa [twoBlockShift] using hq)⟩
      · exact ⟨g, Or.inr (by simpa [twoBlockShift] using hq)⟩
    refine ⟨u ∘ twoBlockShift g, CSSCode.abelianTwoBlock_dual_C_Z_shift _ _ g hu,
      fun h => hX (CSSCode.abelianTwoBlock_C_X_of_shift _ _ g h), hammingNorm_comp_equiv _ _, ?_⟩
    rcases hg with hg | hg
    · exact ⟨e (Sum.inl 0), h0, by simpa using hg⟩
    · exact ⟨e (Sum.inr 0), h1, by simpa using hg⟩

end ClusterSearch
