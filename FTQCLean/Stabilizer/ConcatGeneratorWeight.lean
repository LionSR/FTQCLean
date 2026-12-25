/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation

/-!
# The weight of the higher generators of a concatenated code

The introduction to topological codes contrasts surface codes, whose stabilizer has generators on a
few nearby qubits, with concatenated codes, whose higher levels have generators that act on many
qubits. This file proves the contrast. An element of the stabilizer of `S₁.concat S₂ L` is an
encoded element `N` of the top stabilizer `S₁` times elements of the block stabilizers. On each
block in the support of `N` it acts as a nontrivial logical operator of `S₂`, so on at least `d₂`
qubits if `S₂` has distance at least `d₂`, and its weight is at least `|N| d₂`. The elements without
top part lie in the stabilizers of the blocks. If the elements of `S₁` other than `1` have weight at
least `w`, every set of generators therefore contains an element of weight at least `w d₂`.

For a tower of `ℓ + 1` levels, `S₂` is the code of the lower `ℓ` levels, of distance at least
`d ^ ℓ` (`StabCode.DistGE.concat`), and the bound is `w d ^ ℓ`: it grows exponentially with the
level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
introduction to Chapter 17.

## Main statements

* `StabCode.weight_mul_le_weight_encodeTop_mul_blockProd`
* `StabCode.exists_generator_weight_ge`
-/

open Pauli

namespace StabCode

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {S₁ : StabCode ι₁} {S₂ : StabCode ι₂}

/-- **An element of the stabilizer of a concatenated code acts on `d₂` qubits of every block on
which its top part acts**: the weight of `N̄ ∏ᵢ Mᵢ`, `Mᵢ ∈ S₂`, is at least `|N| d₂` when the block
code has distance at least `d₂`. -/
theorem weight_mul_le_weight_encodeTop_mul_blockProd {d₂ : ℕ} (h₂ : S₂.DistGE d₂)
    (L : S₂.LogicalFrame Unit) (N : Pauli ι₁) {M : ι₁ → Pauli ι₂} (hM : ∀ i, M i ∈ S₂) :
    N.weight * d₂ ≤ (L.encodeTop N * blockProd M).weight := by
  set E := L.encodeTop N * blockProd M with hE
  have hslice : ∀ i, (blockSlice E i).toSymp = (L.toHom (site N i) * M i).toSymp := fun i => by
    rw [hE, toSymp_blockSlice_mul, L.toSymp_blockSlice_encodeTop, toSymp_blockSlice_blockProd,
      GenPauli.toSymp_mul]
  have hmem : ∀ i, L.toHom (site N i) * M i ∈ S₂.normalizer := fun i =>
    mul_mem (L.toHom_mem_normalizer _) (S₂.le_normalizer (hM i))
  have hblock : ∀ i, blockSlice E i ∈ S₂.normalizer := fun i =>
    (mem_normalizer_congr (hslice i)).2 (hmem i)
  have key : ∀ i ∈ N.support, d₂ ≤ (blockSlice E i).weight := by
    intro i hi
    by_contra hlt
    have h := h₂ _ (hblock i) (not_le.1 hlt)
    rw [hslice i, GenPauli.toSymp_mul] at h
    have h0 := L.toSymp_toHom_mem_hat_iff.1
      ((add_mem_cancel_right (toSymp_mem_hat (hM i))).1 h)
    have hx : N.x i = 0 := congrFun (congrArg Symp.x h0) ()
    have hz : N.z i = 0 := congrFun (congrArg Symp.z h0) ()
    exact (GenPauli.mem_support.1 hi).elim (fun h => h hx) fun h => h hz
  rw [weight_eq_sum_blockSlice E, GenPauli.weight_eq_card_support, Finset.card_eq_sum_ones,
    Finset.sum_mul]
  calc ∑ _ ∈ N.support, 1 * d₂ ≤ ∑ i ∈ N.support, (blockSlice E i).weight :=
        Finset.sum_le_sum fun i hi => (one_mul d₂).trans_le (key i hi)
    _ ≤ ∑ i, (blockSlice E i).weight := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **Every set of generators of a concatenated code contains one of large weight**: at least
`w d₂`, when the elements of the top stabilizer other than `1` have weight at least `w` and the
block code has distance at least `d₂`. The top stabilizer must not be trivial. -/
theorem exists_generator_weight_ge {w d₂ : ℕ} (h₂ : S₂.DistGE d₂) (L : S₂.LogicalFrame Unit)
    (hw : ∀ N ∈ S₁, N ≠ 1 → w ≤ N.weight) {N₀ : Pauli ι₁} (hN₀ : N₀ ∈ S₁) (hN₀' : N₀ ≠ 1)
    {G : Set (Pauli (ι₁ × ι₂))} (hG : Subgroup.closure G = (S₁.concat S₂ L).toSubgroup) :
    ∃ Q ∈ G, w * d₂ ≤ Q.weight := by
  classical
  by_contra! hlt
  have hle : (S₁.concat S₂ L).toSubgroup ≤
      Subgroup.map blockProd (Subgroup.pi Set.univ fun _ : ι₁ => S₂.toSubgroup) := by
    rw [← hG, Subgroup.closure_le]
    intro Q hQ
    have hQ' : Q ∈ S₁.concat S₂ L := by
      have h := Subgroup.subset_closure (k := G) hQ
      rwa [hG] at h
    obtain ⟨N, M, hN, hM, rfl⟩ := (mem_concat_iff S₁ S₂ L).1 hQ'
    have hN1 : N = 1 := by
      by_contra hne
      exact absurd ((Nat.mul_le_mul_right d₂ (hw N hN hne)).trans
        (weight_mul_le_weight_encodeTop_mul_blockProd h₂ L N hM)) (not_le.2 (hlt _ hQ))
    exact ⟨M, fun i _ => hM i, by rw [hN1, map_one, one_mul]⟩
  obtain ⟨M, hM, hMN⟩ := hle (encodeTop_mem_concat S₁ S₂ L hN₀)
  refine hN₀' (S₁.eq_one_of_toSymp_eq_zero hN₀ (toSymp_eq_zero_iff_site.2 fun i => ?_))
  rw [← L.toSymp_toHom_mem_hat_iff, ← L.toSymp_blockSlice_encodeTop, ← hMN,
    toSymp_blockSlice_blockProd]
  exact toSymp_mem_hat (hM i (Set.mem_univ i))

end StabCode
