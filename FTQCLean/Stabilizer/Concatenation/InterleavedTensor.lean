/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.DualTensorCodes
import FTQCLean.Stabilizer.Concatenation.InterleavedDistance

/-!
# Intrinsic distances of interleaved CSS codes

New result strengthening the product bound of Yamasaki and Koashi,
arXiv:2207.08826v3, Supplement, Theorem `general_rate`. The X and
Z distances multiply exactly for **every** logical basis. Minimum
logical words in the factors give a tensor-product logical word.
It commutes with every stabilizer because the stabilizer spaces sit in
the corresponding dual tensor codes. A tensor of two conjugate words
certifies nontrivial action.
-/

open Finset LinearCode
open Matrix hiding row col

namespace CSSCode

section Pair

variable {ι η κ : Type*} [Fintype ι] [Fintype η] [Fintype κ] {A : CSSCode ι}
  {B : CSSCode η} {lx lz : κ → η → F2} (b : B.IsLogicalBasis lx lz)

/-- The encoded column checks are still in the outer check space in
each column. The other checks are already inner checks in each row. -/
theorem interleave_C_X_le_dualTensor :
    (interleave A B b).C_X ≤ dualTensor A.C_X B.C_X := by
  rw [interleave, concatRows_C_X]
  refine sup_le (fun x hx => Submodule.mem_sup_right ⟨hx, fun _ => Submodule.mem_top⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine Submodule.mem_sup_left ⟨fun _ => Submodule.mem_top, fun j => ?_⟩
  have hc : col (encode lx y) j = ∑ k, lx k j • col y k := by
    ext i
    simp [col, encode, mul_comm]
  rw [hc]
  exact Submodule.sum_mem _ fun k _ => A.C_X.smul_mem _ (hy k)

theorem tensor_mem_interleave {x : ι → F2} {y : η → F2}
    (hx : x ∈ A.C_Z.dual) (hy : y ∈ B.C_Z.dual) :
    tensor x y ∈ (interleave A B b).C_Z.dual :=
  mem_dual.mpr fun _ hw => dotProduct_tensor_eq_zero
    (interleave_C_X_le_dualTensor (A := A.dual) b.dual hw) hx hy

omit [Fintype κ] in
theorem tensor_dotProduct_tensor (x z : ι → F2) (y w : η → F2) :
    tensor x y ⬝ᵥ tensor z w = (x ⬝ᵥ z) * (y ⬝ᵥ w) := by
  simp only [dotProduct, tensor, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A pair of nontrivial logical X words gives a nontrivial logical X
word, even if neither is listed in the chosen basis. -/
theorem tensor_logical {x : ι → F2} {y : η → F2}
    (hx : x ∈ A.C_Z.dual) (hnx : x ∉ A.C_X) (hy : y ∈ B.C_Z.dual) (hny : y ∉ B.C_X) :
    tensor x y ∈ (interleave A B b).C_Z.dual ∧ tensor x y ∉ (interleave A B b).C_X := by
  refine ⟨tensor_mem_interleave b hx hy, fun h => ?_⟩
  obtain ⟨u, v, a⟩ := A.exists_isLogicalBasis
  obtain ⟨i, hi⟩ := a.exists_pairing hx hnx
  obtain ⟨j, hj⟩ := b.exists_pairing hy hny
  have hz := tensor_mem_interleave (A := A.dual) b.dual (a.lz_mem i) (b.lz_mem j)
  have h0 := mem_dual.mp hz _ h
  rw [tensor_dotProduct_tensor, hi, hj, one_mul] at h0
  exact one_ne_zero h0

/-- Exact X distance for any logical basis of the inner code. -/
theorem xDistance_interleave {u v : ℕ} (hA : A.xDistance = u) (hB : B.xDistance = v) :
    (interleave A B b).xDistance = ↑(u * v) := by
  obtain ⟨x, hx, hn, hw⟩ := exists_x_of_distance hA
  obtain ⟨y, hy, hn', hw'⟩ := exists_x_of_distance hB
  obtain ⟨hm, hne⟩ := tensor_logical b hx hn hy hn'
  exact XDistGE.xDistance_eq
    (xDistGE_interleave A b (le_xDistance_iff.mp hA.ge) (le_xDistance_iff.mp hB.ge))
    hm hne (by rw [hammingNorm_tensor, hw, hw'])

theorem zDistance_interleave {u v : ℕ} (hA : A.zDistance = u) (hB : B.zDistance = v) :
    (interleave A B b).zDistance = ↑(u * v) :=
  xDistance_interleave (A := A.dual) b.dual hA hB

end Pair

variable {Q K : ℕ → Type} [∀ i, Fintype (Q i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] (C : ∀ i, CSSCode (Q i)) {lx lz : ∀ i, K i → Q i → F2}
  (b : ∀ i, (C i).IsLogicalBasis (lx i) (lz i)) {dx dz : ℕ → ℕ}

/-- **Exact sector distances for all interleaved CSS codes**, independent
of the chosen bases. The formulas also cover zero levels. -/
theorem distances_iterate (hx : ∀ i, (C i).xDistance = dx i)
    (hz : ∀ i, (C i).zDistance = dz i) (L : ℕ) :
    (iterate C b L).xDistance = ↑(∏ i ∈ range L, dx i) ∧
    (iterate C b L).zDistance = ↑(∏ i ∈ range L, dz i) := by
  induction L with
  | zero =>
    have hu := distGE_toStabCode_iff.mp distGE_unitCode
    refine ⟨le_antisymm ?_ (le_xDistance_iff.mpr hu.1),
      le_antisymm ?_ (le_zDistance_iff.mpr hu.2)⟩
    · simpa [hammingNorm] using! isLogicalBasis_unitCode.xDistance_le_weight ()
    · simpa [hammingNorm] using! isLogicalBasis_unitCode.zDistance_le_weight ()
  | succ L ih =>
    rw [prod_range_succ, prod_range_succ, mul_comm _ (dx L), mul_comm _ (dz L)]
    exact ⟨xDistance_interleave (iterateAux C b L).property (hx L) ih.1,
      zDistance_interleave (iterateAux C b L).property (hz L) ih.2⟩

/-- Use the smaller of the two products for the quantum distance. -/
theorem distance_iterate (hx : ∀ i, (C i).xDistance = dx i)
    (hz : ∀ i, (C i).zDistance = dz i) (L : ℕ) :
    (iterate C b L).toStabCode.distance =
      ↑(min (∏ i ∈ range L, dx i) (∏ i ∈ range L, dz i)) := by
  obtain ⟨hx', hz'⟩ := distances_iterate C b hx hz L
  rw [distance_toStabCode, hx', hz']
  exact (Monotone.map_min (show Monotone (Nat.cast : ℕ → ℕ∞) from fun _ _ h =>
    Nat.cast_le.mpr h)).symm

end CSSCode
