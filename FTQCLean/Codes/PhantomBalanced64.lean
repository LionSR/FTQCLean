/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.PhantomQRM

/-!
# The balanced `[[64, 4, 8]]` phantom quantum Reed–Muller code

arXiv:2601.20927 (phantom codes), App. `app:qrm/construction`, Def. `def:balanced_64-4-8`. The
`20` degree-`3` monomials in the variables `x_1, …, x_6` fall into four orbits under the action
of `GL(4, F₂)` on `x_3, …, x_6` (up to monomials of degree `≤ 2`):

1. `x_1 x_2 x_j`, `3 ≤ j ≤ 6` (four monomials), kept as the `X` logicals;
2. `x_1 x_i x_j`, `3 ≤ i < j ≤ 6` (six monomials), whose negated complements become `Z`
   stabilizers;
3. `x_2 x_i x_j`, `3 ≤ i < j ≤ 6` (six monomials), and
4. `x_i x_j x_k`, `3 ≤ i < j < k ≤ 6` (four monomials), both kept as `X` stabilizers.

The balanced code thus has `X` stabilizers `C_X = RM(2, 6) + span{orbits 3, 4}`, which is the
span of the monomials `x_S` with `|S| ≤ 2`, or `|S| = 3` and `x_1 ∉ S`, and `Z` stabilizers all
`Z` operators commuting with `C_X` and with the `X` logicals of orbit 1. As in
`Codes/PhantomQRM.lean` the variables are `Fin (2 + 4)`, `x_1, x_2` being `0, 1`.

**Local fix (orbit lists of Def. `def:balanced_64-4-8`):** the printed orbits 2–4 list `5 + 5 + 4`
monomials, omit `x_1 x_4 x_5`, `x_2 x_4 x_5` and `x_4 x_5 x_6`, and repeat `x_3 x_4 x_5`; with
them the printed stabilizer counts `32` and `28` cannot hold. The orbits used here are the
`GL(4, F₂)` orbits described above, for which the counts hold
(`finrank_C_X_balancedQRM64`, `finrank_C_Z_balancedQRM64`); see
`docs/paper-gaps/koh26_phantom_codes_scope.tex`.

## Main results

* `CSSCode.balancedQRM64`: the code.
* `CSSCode.finrank_C_X_balancedQRM64`, `CSSCode.finrank_C_Z_balancedQRM64`: `32` independent `X`
  and `28` independent `Z` stabilizers (Def. `def:balanced_64-4-8`).
* `CSSCode.numLogical_balancedQRM64`, `CSSCode.xDistance_balancedQRM64`,
  `CSSCode.zDistance_balancedQRM64`, `CSSCode.distance_balancedQRM64`: parameters
  `[[64, 4, 8]]` with `d_X = d_Z = 8`.

Phantomness of the balanced code (orbit-wise invariance under `GL(4, F₂)`) is
`CSSCode.balancedQRM64_isPhantom` in `Codes/PhantomBalanced64Phantom.lean`.
-/

open Module Finset

namespace CSSCode

/-- The index sets of the monomials spanning the `X` stabilizers of the balanced code: `|S| ≤ 2`,
or `|S| = 3` with `x_1 ∉ S` (orbits 3 and 4 of arXiv:2601.20927, App. `app:qrm/construction`). -/
def balancedSets : Finset (Finset (Fin (2 + 4))) :=
  univ.filter fun S => #S ≤ 2 ∨ (#S = 3 ∧ (0 : Fin (2 + 4)) ∉ S)

theorem card_balancedSets : #balancedSets = 32 := by decide

/-- The `X` stabilizer code of the balanced `[[64, 4, 8]]` code. -/
def balancedCX : LinearCode F2 (Fin (2 + 4) → ZMod 2) :=
  Submodule.span (ZMod 2) (reedMullerMonomial '' (balancedSets : Set (Finset (Fin (2 + 4)))))

/-- The degree-`3` monomials of orbits 3 and 4. -/
def balancedOrbits34 : Finset (Finset (Fin (2 + 4))) :=
  univ.filter fun S => #S = 3 ∧ (0 : Fin (2 + 4)) ∉ S

/-- `C_X = RM(2, 6) + span{orbits 3, 4}` (arXiv:2601.20927, Def. `def:balanced_64-4-8`:
orbits 3 and 4 "retained as `X`-type stabilizers"). -/
theorem balancedCX_eq :
    balancedCX = reedMuller 2 (2 + 4) ⊔ Submodule.span (ZMod 2)
      (reedMullerMonomial '' (balancedOrbits34 : Set (Finset (Fin (2 + 4))))) := by
  rw [balancedCX, reedMuller, ← Submodule.span_union, ← Set.image_union]
  congr 2
  ext S
  simp [balancedSets, balancedOrbits34]

theorem balancedCX_le : balancedCX ≤ reedMuller 3 (2 + 4) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨S, hS, rfl⟩
  refine ⟨S, ?_, rfl⟩
  simp only [balancedSets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS ⊢
  omega

theorem reedMuller_le_balancedCX : reedMuller 2 (2 + 4) ≤ balancedCX := by
  rw [balancedCX_eq]
  exact le_sup_left

/-- **The balanced `[[64, 4, 8]]` phantom qRM code** (arXiv:2601.20927, Def.
`def:balanced_64-4-8`): `X` stabilizers `RM(2, 6)` together with orbits 3 and 4, `X` logicals
the orbit `x_1 x_2 x_j`, and `Z` stabilizers everything commuting with both.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/phantom> -/
def balancedQRM64 : CSSCode (Fin (2 + 4) → ZMod 2) where
  C_X := balancedCX
  C_Z := (balancedCX ⊔ qrmRetainedSpan 2 4).dual
  orth := by rw [LinearCode.dual_dual]; exact le_sup_left

theorem dual_C_Z_balancedQRM64 :
    balancedQRM64.C_Z.dual = balancedCX ⊔ qrmRetainedSpan 2 4 :=
  LinearCode.dual_dual _

theorem finrank_balancedCX : finrank F2 balancedCX = 32 := by
  have hli : LinearIndependent (ZMod 2)
      (fun S : (balancedSets : Set (Finset (Fin (2 + 4)))) => reedMullerMonomial S.val) :=
    (linearIndependent_reedMullerMonomial (2 + 4)).comp _ Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [Set.range_comp' (fun S => reedMullerMonomial S) Subtype.val, Subtype.range_coe] at h
  rw [balancedCX, h]
  simpa using card_balancedSets

theorem zero_mem_qrmRetained (j : Fin 4) : (0 : Fin (2 + 4)) ∈ qrmRetained 2 4 j :=
  mem_qrmRetained_castAdd j 0

theorem disjoint_balancedCX_qrmRetainedSpan : Disjoint balancedCX (qrmRetainedSpan 2 4) := by
  have h := (linearIndependent_reedMullerMonomial (2 + 4)).disjoint_span_image
    (s := (balancedSets : Set (Finset (Fin (2 + 4))))) (t := Set.range (qrmRetained 2 4)) ?_
  · rw [balancedCX, qrmRetainedSpan, Set.range_comp']
    exact h
  · rw [Set.disjoint_left]
    rintro S hS ⟨j, rfl⟩
    simp only [balancedSets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      card_qrmRetained] at hS
    rcases hS with h | h
    · omega
    · exact h (zero_mem_qrmRetained j)

theorem finrank_sup_balancedCX :
    finrank F2 ↥(balancedCX ⊔ qrmRetainedSpan 2 4) = 36 := by
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq balancedCX (qrmRetainedSpan 2 4)
  rw [disjoint_balancedCX_qrmRetainedSpan.eq_bot, finrank_bot, finrank_balancedCX,
    finrank_qrmRetainedSpan] at h3
  omega

/-- `[[64, 4, 8]]`: `n = 64`. -/
theorem card_balancedQRM64 : Fintype.card (Fin (2 + 4) → ZMod 2) = 64 := card_phantomQRM64

/-- **`32` `X`-type stabilizers** (arXiv:2601.20927, Def. `def:balanced_64-4-8`). -/
theorem finrank_C_X_balancedQRM64 : finrank F2 balancedQRM64.C_X = 32 :=
  finrank_balancedCX

/-- **`28` `Z`-type stabilizers** (arXiv:2601.20927, Def. `def:balanced_64-4-8`). -/
theorem finrank_C_Z_balancedQRM64 : finrank F2 balancedQRM64.C_Z = 28 := by
  have h := LinearCode.finrank_dual_add_finrank (balancedCX ⊔ qrmRetainedSpan 2 4)
  rw [finrank_sup_balancedCX, card_balancedQRM64] at h
  change finrank F2 (balancedCX ⊔ qrmRetainedSpan 2 4).dual = 28
  omega

/-- `[[64, 4, 8]]`: `k = 4`. -/
theorem numLogical_balancedQRM64 : balancedQRM64.toStabCode.numLogical = 4 := by
  have h := balancedQRM64.numLogical_toStabCode_add
  rw [finrank_C_X_balancedQRM64, finrank_C_Z_balancedQRM64, card_balancedQRM64] at h
  omega

/-- `[[64, 4, 8]]`: `d_X = 8`. The `X` logicals and stabilizers lie in `RM(3, 6)`, of minimum
weight `8`, and `x_1 x_2 x_3` has weight `8`. -/
theorem xDistance_balancedQRM64 : balancedQRM64.xDistance = 8 := by
  refine le_antisymm ?_ ?_
  · have hmem : reedMullerMonomial (qrmRetained 2 4 0) ∈ balancedQRM64.C_Z.dual := by
      rw [dual_C_Z_balancedQRM64]
      exact le_sup_right (a := balancedCX) (Submodule.subset_span ⟨0, rfl⟩)
    have hnot : reedMullerMonomial (qrmRetained 2 4 0) ∉ balancedQRM64.C_X :=
      (linearIndependent_reedMullerMonomial (2 + 4)).notMem_span_image (by
        simp only [balancedSets, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq,
          card_qrmRetained, not_or, not_not]
        exact ⟨by omega, zero_mem_qrmRetained 0⟩)
    have := iInf_le (fun x : {x : (Fin (2 + 4) → ZMod 2) → F2 //
      x ∈ balancedQRM64.C_Z.dual ∧ x ∉ balancedQRM64.C_X} =>
        (hammingNorm x.val : ℕ∞)) ⟨_, hmem, hnot⟩
    rwa [hammingNorm_qrmRetained (a := 2) 3 0] at this
  · have h8 : ((8 : ℕ) : ℕ∞) = 8 := rfl
    rw [← h8, le_xDistance_iff]
    intro x hx hlt
    by_contra hnot
    have hx0 : x ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    have hle : balancedQRM64.C_Z.dual ≤ reedMuller 3 (2 + 4) := by
      rw [dual_C_Z_balancedQRM64]
      refine sup_le balancedCX_le (Submodule.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      exact reedMullerMonomial_mem_reedMuller (card_qrmRetained j).le
    have h1 := LinearCode.minDist_le_hammingNorm _ (hle hx) hx0
    have h2 := pow_le_minDist_reedMuller (2 + 4) 3
    have := Nat.cast_le.1 (h2.trans h1)
    simp at this
    omega

/-- No index set of a balanced monomial is the complement of `x_4 x_5 x_6`. -/
theorem not_complement_of_mem_balancedSets {S : Finset (Fin (2 + 4))} (hS : S ∈ balancedSets) :
    ¬ ∀ i, (i ∈ qrmComplement 2 4 0 ↔ i ∉ S) := by
  revert S
  decide

/-- `[[64, 4, 8]]`: `d_Z = 8`. The `Z` logicals and stabilizers lie in `RM(2, 6)^⊥ = RM(3, 6)`,
and the negated complement monomial `(1 + x_4)(1 + x_5)(1 + x_6)` of `x_1 x_2 x_3` has
weight `8`. -/
theorem zDistance_balancedQRM64 : balancedQRM64.zDistance = 8 := by
  refine le_antisymm ?_ ?_
  · set z := negMonomial (qrmComplement 2 4 0)
    have hmem : z ∈ balancedQRM64.C_X.dual := by
      rw [LinearCode.mem_dual]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨S, hS, rfl⟩ := hy
        rw [dotProduct_comm, negMonomial_dotProduct]
        exact ite_eq_right_iff.mpr fun h => absurd h (not_complement_of_mem_balancedSets hS)
      | zero => exact zero_dotProduct _
      | add y y' _ _ h h' => rw [add_dotProduct, h, h', add_zero]
      | smul c y _ h => rw [smul_dotProduct, h, smul_zero]
    have hnot : z ∉ balancedQRM64.C_Z := by
      intro h
      have hx : reedMullerMonomial (qrmRetained 2 4 0) ∈ balancedQRM64.C_Z.dual := by
        rw [dual_C_Z_balancedQRM64]
        exact le_sup_right (a := balancedCX) (Submodule.subset_span ⟨0, rfl⟩)
      have h0 := LinearCode.mem_dual.1 hx _ h
      have hc : ∀ i, (i ∈ qrmComplement 2 4 0 ↔ i ∉ qrmRetained 2 4 0) := by decide
      have h1 : z ⬝ᵥ reedMullerMonomial (qrmRetained 2 4 0) = 1 := by
        simp only [z, negMonomial_dotProduct]
        exact ite_eq_left_iff.mpr fun h => absurd hc h
      rw [h1] at h0
      exact one_ne_zero h0
    have := iInf_le (fun z : {z : (Fin (2 + 4) → ZMod 2) → F2 //
      z ∈ balancedQRM64.C_X.dual ∧ z ∉ balancedQRM64.C_Z} =>
        (hammingNorm z.val : ℕ∞)) ⟨_, hmem, hnot⟩
    have hw : hammingNorm z = 8 := by
      have h := hammingNorm_reedMullerMonomial (qrmComplement 2 4 0)
      rw [card_qrmComplement] at h
      rw [hammingNorm_negMonomial]
      norm_num at h
      omega
    rwa [hw] at this
  · have h8 : ((8 : ℕ) : ℕ∞) = 8 := rfl
    rw [← h8, le_zDistance_iff]
    intro z hz hlt
    by_contra hnot
    have hz0 : z ≠ 0 := fun h0 => hnot (h0 ▸ Submodule.zero_mem _)
    have hle : balancedQRM64.C_X.dual ≤ reedMuller 3 (2 + 4) := by
      have := LinearCode.dual_anti reedMuller_le_balancedCX
      rwa [dual_reedMuller 2 3] at this
    have h1 := LinearCode.minDist_le_hammingNorm _ (hle hz) hz0
    have h2 := pow_le_minDist_reedMuller (2 + 4) 3
    have := Nat.cast_le.1 (h2.trans h1)
    simp at this
    omega

/-- **The balanced code has distance `8`** (arXiv:2601.20927, Def. `def:balanced_64-4-8`:
"`[[64, 4, 8]]`"). -/
theorem distance_balancedQRM64 : balancedQRM64.toStabCode.distance = 8 := by
  rw [distance_toStabCode, xDistance_balancedQRM64, zDistance_balancedQRM64, min_self]

end CSSCode
