/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ErrorStructure.Erasure.ErasureRank
import FTQCLean.Stabilizer.Concatenation.StabInterleavedConcatenation

/-!
# Additivity of the erased logical dimension on independent copies

Both the supported stabilizer space and the supported normalizer space
split by columns, even when the erasure pattern is different in every
column. The flags may be correlated across the entire array.
-/

open Finset Module Pauli.Interleave

namespace StabCode

variable {ι κ : Type*}

private def slice (v : Symp (ι × κ) F2) (k : κ) : Symp ι F2 :=
  Symp.mk (fun i => v (.inl (i, k))) (fun i => v (.inr (i, k)))

private def joinSlices (f : κ → Symp ι F2) : Symp (ι × κ) F2 :=
  Symp.mk (fun p => f p.2 (.inl p.1)) (fun p => f p.2 (.inr p.1))

private theorem slice_join (f : κ → Symp ι F2) (k : κ) : slice (joinSlices f) k = f k := by
  funext x
  cases x <;> rfl

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private theorem finrank_by_column (A : Finset (ι × κ))
    (V : Submodule F2 (Symp (ι × κ) F2)) (U : Submodule F2 (Symp ι F2))
    (h : ∀ v, v ∈ V ↔ ∀ k, slice v k ∈ U) :
    finrank F2 (V ⊓ Symp.supported (A : Set (ι × κ)) : Submodule F2 (Symp (ι × κ) F2)) =
      ∑ k : κ, finrank F2 (U ⊓ Symp.supported (↑({i | (i, k) ∈ A} : Finset ι) : Set ι) :
        Submodule F2 (Symp ι F2)) := by
  let W := V ⊓ Symp.supported (A : Set (ι × κ))
  let T (k : κ) := U ⊓ Symp.supported (↑({i | (i, k) ∈ A} : Finset ι) : Set ι)
  have ht (v) : v ∈ W ↔ ∀ k, slice v k ∈ T k := by
    simp only [W, T, Submodule.mem_inf, h, Symp.mem_supported, mem_coe, mem_filter,
      mem_univ, true_and]
    constructor
    · exact fun hv k => ⟨hv.1 k, fun i => hv.2 (i, k)⟩
    exact fun hv => ⟨fun k => (hv k).1, fun p => (hv p.2).2 p.1⟩
  let e : W ≃ₗ[F2] ∀ k, T k :=
    { toFun := fun v k => ⟨slice v.val k, (ht v.val).mp v.property k⟩
      invFun := fun f => ⟨joinSlices (fun k => (f k).val), (ht _).mpr fun k => by
        rw [slice_join]
        exact (f k).property⟩
      left_inv := fun v => Subtype.ext (by funext i; cases i <;> rfl)
      right_inv := fun f => funext fun k => Subtype.ext (slice_join (fun j => (f j).val) k)
      map_add' := fun _ _ => funext fun _ => Subtype.ext (by funext i; cases i <;> rfl)
      map_smul' := fun _ _ => funext fun _ => Subtype.ext (by funext i; cases i <;> rfl) }
  exact e.finrank_eq.trans (finrank_pi_fintype _)

/-- The dimension of stabilizers supported in a region is additive
over copies, with arbitrary and possibly different losses. -/
theorem stabilizerCount_copies (S : StabCode ι) (A : Finset (ι × κ)) :
    (S.copies κ).stabilizerCount A = ∑ k : κ, S.stabilizerCount {i | (i, k) ∈ A} := by
  have hh (v : Symp (ι × κ) F2) :
      v ∈ (S.copies κ).hat ↔ ∀ k, slice v k ∈ S.hat := by
    have h := toSymp_mem_hat_copies_iff S κ (T := GenPauli.ofSymp v)
    rw [GenPauli.toSymp_ofSymp] at h
    exact h
  exact finrank_by_column A _ _ hh

/-- The total number of independent erased logical Paulis is exactly the
sum over columns. This is a pointwise identity for arbitrary erasures. -/
theorem logicalCount_copies (S : StabCode ι) (A : Finset (ι × κ)) :
    (S.copies κ).logicalCount A = ∑ k : κ, S.logicalCount {i | (i, k) ∈ A} := by
  have hn (v : Symp (ι × κ) F2) :
      v ∈ Symp.dual (S.copies κ).hat ↔ ∀ k, slice v k ∈ Symp.dual S.hat := by
    have h := mem_normalizer_copies_iff S κ (T := GenPauli.ofSymp v)
    simp only [mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp] at h
    exact h
  unfold logicalCount
  have h := S.stabilizerCount_copies A
  unfold stabilizerCount at h
  rw [finrank_by_column A _ _ hn, h]
  exact (sum_tsub_distrib univ fun k _ =>
    Submodule.finrank_mono (S.hat_inf_le_dual_inf {i | (i, k) ∈ A})).symm

end StabCode
