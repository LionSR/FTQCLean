/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Concatenation

/-!
# Parallel use of quantum block codes

Independent encoders on disjoint blocks multiply the code dimensions
and preserve a common distance bound. The proof allows errors supported
across both blocks, by expanding an arbitrary operator on its support
in matrix units.
-/

open Matrix Finset
open scoped Kronecker

namespace QCode

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype X] [DecidableEq X] {Q : QCode (ι → X)} {R : QCode (κ → X)}
  {k l d : ℕ}

omit [DecidableEq ι] [Fintype κ] in
private theorem slice_bound {S : Finset κ} (h : #S < d) (e : ι ↪ κ) :
    #{i | e i ∈ S} < d :=
  lt_of_le_of_lt (card_le_card_of_injOn e (fun _ hi => (mem_filter.mp hi).2)
    e.injective.injOn) h

omit [DecidableEq ι] [DecidableEq κ] [DecidableEq X] [Fintype X] in
private theorem split_piKron (M : ι ⊕ κ → Matrix X X ℂ) :
    piKron M = ((piKron fun i => M (.inl i)) ⊗ₖ (piKron fun j => M (.inr j))).submatrix
      (Equiv.sumArrowEquivProdArrow ι κ X) (Equiv.sumArrowEquivProdArrow ι κ X) := by
  ext x y
  rw [piKron_apply,Fintype.prod_sum_type]
  rfl

/-- The tensor product of two subspace codes on disjoint blocks.
The two lengths, logical dimensions and encoders may differ. -/
theorem HasParams.parallel (hQ : HasParams Q k d) (hR : HasParams R l d) :
    ∃ P : QCode (ι ⊕ κ → X), HasParams P (k * l) d := by
  obtain ⟨U⟩ := nonempty_encoder Q
  obtain ⟨V⟩ := nonempty_encoder R
  let e := Equiv.sumArrowEquivProdArrow ι κ X
  let W := (U.toMatrix ⊗ₖ V.toMatrix).submatrix e id
  have hw : Wᴴ * W = 1 := by
    apply isometry_submatrix_equiv
    rw [conjTranspose_kronecker,← mul_kronecker_mul,U.isometry,V.isometry,one_kronecker_one]
  refine ⟨LinearMap.range W.mulVecLin,?_,?_⟩
  · rw [finrank_range_mulVecLin_of_isometry hw,Fintype.card_prod,← U.finrank_eq,
      ← V.finrank_eq,hQ.finrank_eq,hR.finrank_eq]
  intro S hS E hE
  obtain ⟨M,rfl⟩ := isSupportedOn_iff_exists_placeOn.mp hE
  rw [placeOn_eq_sum_piKron]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ ?_
  let A := fun i : ι ⊕ κ =>
    if h : i ∈ S then Matrix.single (a ⟨i,h⟩) (b ⟨i,h⟩) (1 : ℂ) else 1
  change piKron A ∈ QCode.detectable _
  obtain ⟨c,hc⟩ := U.mem_detectable_iff.mp (hQ.distGE _
    (slice_bound hS (Function.Embedding.inl (β := κ))) (isSupportedOn_piKron
      (fun i => A (.inl i)) fun i hi => ⟨1,by
        have hn : Sum.inl i ∉ S := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp [A,hn]⟩))
  obtain ⟨z,hz⟩ := V.mem_detectable_iff.mp (hR.distGE _
    (slice_bound hS (Function.Embedding.inr (α := ι))) (isSupportedOn_piKron
      (fun j => A (.inr j)) fun j hj => ⟨1,by
        have hn : Sum.inr j ∉ S := fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp [A,hn]⟩))
  refine (mem_detectable_range_iff hw).mpr ⟨c * z,?_⟩
  dsimp only [W,e]
  rw [split_piKron,conjTranspose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv,
    submatrix_id_id,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    hc,hz,smul_kronecker,kronecker_smul,one_kronecker_one,smul_smul]

end QCode
