/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Enumerators.Singleton
import Mathlib.Data.Nat.Log
import QICLean.ManyBody.Entropy.Cut.RegionRank
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Schmidt ranks of a codeword across correctable regions

For a nonzero vector in a quantum code, the product of the Schmidt ranks across the parts of
a correctable partition is at least the code dimension. The code need not be additive.
-/

open Matrix Finset
open ManyBody (cutRank rank_regionState_eq_cutRank rank_regionMatrix_union_le)
open scoped ComplexOrder

namespace QCode
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {Q : QCode (∀ i, X i)} {ψ : (∀ i, X i) → ℂ}

omit [∀ i, DecidableEq (X i)] in
private theorem rank_reducedOn_univ (A : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    A.rank ≤ (reducedOn Finset.univ A).rank := by
  let : IsEmpty {i : ι // i ∉ (univ : Finset ι)} := ⟨fun i ↦ i.property (mem_univ _)⟩
  let e := Register.cut X univ
  have h (x : ∀ i, X i) : e.symm ((e x).1, default) = x := by
    rw [Subsingleton.elim (default : ∀ i : {i : ι // i ∉ (univ : Finset ι)}, X i) (e x).2,
      Prod.mk.eta, Equiv.symm_apply_apply]
  have he : A = (reducedOn univ A).submatrix (fun x ↦ (e x).1) (fun x ↦ (e x).1) := by
    ext x y
    rw [submatrix_apply, reducedOn_apply, Fintype.sum_unique, h, h]
  conv_lhs => rw [he]
  exact rank_submatrix_le _ _ _

private theorem rank_reducedOn_projMatrix_le {S : Finset ι}
    (hS : Q.Detects (supportedOperators X S)) (hψ : ψ ∈ Q) (hne : ψ ≠ 0) :
    (reducedOn S Q.projMatrix).rank ≤ (reducedOn S (vecMulVec ψ (star ψ))).rank := by
  obtain ⟨Γ, hΓ⟩ := exists_reducedOn_vecMulVec_eq hS
  obtain ⟨V, hV, hQ⟩ := Submodule.exists_isometry_range_eq Q
  have hcol (i) : V.col i ∈ Q := by
    have := hQ.le (LinearMap.mem_range_self V.mulVecLin (Pi.single i 1))
    simpa using this
  have he : reducedOn S (V * Vᴴ) = (∑ i, star (V.col i) ⬝ᵥ V.col i) • Γ := by
    ext a b
    rw [Finset.sum_smul, Matrix.sum_apply]
    simp_rw [← hΓ _ (hcol _) _ (hcol _)]
    simp only [reducedOn_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
      Pi.star_apply, col_apply]
    exact Finset.sum_comm
  rw [Submodule.projMatrix_eq_mul_conjTranspose hV hQ, he, hΓ _ hψ _ hψ,
    rank_smul_of_mem_nonZeroDivisors Γ (mem_nonZeroDivisors_of_ne_zero
      (star_dotProduct_self_eq_zero.not.mpr hne)), ← smul_one_mul]
  exact rank_mul_le_right _ _

/-- The dimension available on a region in the support of the code projector's marginal.
No normalization is needed, and the zero code has rank zero. -/
noncomputable def regionRank (Q : QCode (∀ i, X i)) (S : Finset ι) : ℕ :=
  (reducedOn S Q.projMatrix).rank

/-- On any correctable region the Schmidt rank of even one nonzero codeword witnesses the
entire local support of the code. This uses the erasure criterion (Gottesman, Prop. 2.12). -/
theorem regionRank_le_cutRank {S : Finset ι} (hS : Q.Detects (supportedOperators X S))
    (hψ : ψ ∈ Q) (hne : ψ ≠ 0) : Q.regionRank S ≤ cutRank S ψ :=
  (rank_reducedOn_projMatrix_le hS hψ hne).trans_eq
    (rank_regionState_eq_cutRank (X := X) (WithLp.toLp 2 ψ) S)

/-- Retaining all sites retains the full dimension. -/
theorem finrank_le_regionRank_univ (Q : QCode (∀ i, X i)) :
    Module.finrank ℂ Q ≤ Q.regionRank univ := by
  have h := rank_reducedOn_univ Q.projMatrix
  rwa [← finrank_range_mulVecLin, Submodule.range_projMatrix] at h

/-- The marginal on a union of disjoint regions is supported on the product of their
marginal supports, iterating the bipartite rank bound in QICLean. -/
theorem regionRank_biUnion_le (Q : QCode (∀ i, X i)) {α : Type*} (I : Finset α)
    (F : α → Finset ι) (hF : (I : Set α).PairwiseDisjoint F) :
    Q.regionRank (I.biUnion F) ≤ ∏ a ∈ I, Q.regionRank (F a) := by
  classical
  have hQ : Q.projMatrix.PosSemidef := by
    simpa only [Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self] using
      posSemidef_self_mul_conjTranspose Q.projMatrix
  induction I using Finset.induction_on with
  | empty =>
    rw [biUnion_empty, prod_empty]
    let : IsEmpty {i : ι // i ∈ (∅ : Finset ι)} := ⟨fun i ↦ notMem_empty _ i.property⟩
    exact (rank_le_card_height _).trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  | @insert a I ha ih =>
    rw [biUnion_insert, prod_insert ha]
    have hsep : Disjoint (F a) (I.biUnion F) := by
      refine (disjoint_biUnion_right ..).mpr fun b hb ↦ ?_
      exact hF (mem_insert_self ..) (mem_insert_of_mem hb) (by rintro rfl; contradiction)
    exact (rank_regionMatrix_union_le X hQ _ _ hsep).trans <|
      Nat.mul_le_mul_left _ <| ih fun _ hb _ hc ↦
        hF (mem_insert_of_mem hb) (mem_insert_of_mem hc)

/-- **Correctable partition bound.** The product of the Schmidt ranks of any nonzero codeword
across the parts of a correctable partition is at least the dimension of the code. This is a
rank version of the entanglement argument of Baspin, Fawzi and Shayeghi, arXiv:2302.04317,
Theorems 23–24. It applies to individual postselected vectors, with no success probability
or stabilizer assumption. -/
theorem finrank_le_prod_cutRank (hψ : ψ ∈ Q) (hne : ψ ≠ 0) {α : Type*} (I : Finset α)
    (F : α → Finset ι) (hcover : I.biUnion F = univ)
    (hF : (I : Set α).PairwiseDisjoint F)
    (hdet : ∀ a ∈ I, Q.Detects (supportedOperators X (F a))) :
    Module.finrank ℂ Q ≤ ∏ a ∈ I, cutRank (F a) ψ := by
  have h := Q.regionRank_biUnion_le I F hF
  rw [hcover] at h
  exact Q.finrank_le_regionRank_univ.trans <| h.trans <|
    prod_le_prod fun a ha ↦ regionRank_le_cutRank (hdet a ha) hψ hne

/-- Number of qubits needed to hold the marginal support on a region, rounded up. -/
noncomputable def regionBits (Q : QCode (∀ i, X i)) (S : Finset ι) : ℕ :=
  Nat.clog 2 (Q.regionRank S)

/-- The code can be stored on the separate supports of any disjoint decomposition. -/
theorem regionBits_biUnion_le (Q : QCode (∀ i, X i)) {α : Type*} (I : Finset α)
    (F : α → Finset ι) (hF : (I : Set α).PairwiseDisjoint F) :
    Q.regionBits (I.biUnion F) ≤ ∑ a ∈ I, Q.regionBits (F a) := by
  apply Nat.clog_le_of_le_pow
  rw [← prod_pow_eq_pow_sum]
  exact (Q.regionRank_biUnion_le I F hF).trans <|
    prod_le_prod fun _ _ ↦ Nat.le_pow_clog (by decide : 1 < 2) _

end QCode
