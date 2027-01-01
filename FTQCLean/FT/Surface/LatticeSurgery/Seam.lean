/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.XX

/-!
# The seam qubits of the rough merge

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §3, Fig. 6) merge two planar patches by initializing a row of seam qubits,
measuring the merged stabilizers, and reading the product of the new boundary checks as the
logical `X̄ X̄` outcome. `FTQCLean.FT.Surface.LatticeSurgery.XX` proves the code-level facts about
the merged patch `roughMergeCode m` and the block-level statement that the merge projects the two
logical qubits onto the grown code `grownCode`. This module supplies the projection identity on
the physical qubits: once the seam qubits are read in the `Z` basis with outcome `s`, a code
state of the merged patch is the seam product state `|s⟩` tensored with a state of the two
patches, and that state is the sum of the two products of patch coset states that differ by
the logical `X̄ X̄` string.

## Main declarations

* `CSSCode.seamProj σ s`: the diagonal projector onto the computational basis states whose
  values on the sites `σ` equal `s`, the joint spectral projector of the seam `Z` operators.
* `CSSCode.seamProj_mulVec_cosetState`: for any CSS code, the projected coset state is the
  indicator of the coset of the subcode of `X` vectors that vanish on the seam, and it
  vanishes when no representative has the seam values `s`.
* `LatticeSurgery.embTop`, `LatticeSurgery.embBot`: the two patches inside the merged patch,
  inverse to `LatticeSurgery.glue` (`glue_parts`, `comp_embTop_glue`, `comp_embBot_glue`).
* `LatticeSurgery.seamGlue Ψ s`: the state of the merged patch that is `Ψ` on the two patches
  and `|s⟩` on the seam.
* `LatticeSurgery.seamProj_mulVec_roughMerge_cosetState`: **the seam projection identity**.
  For every coset state `|u + C_X⟩` of the merged patch and every representative `w` of that
  coset with seam values `s`,
  `P_s |u + C_X⟩ = seamGlue (∑_κ |w_top + κ x̄_last⟩ ⊗ |w_bot + κ x̄_0⟩) s`, where
  `x̄_last` is the bottom row of the top patch and `x̄_0` the top row of the bottom patch.
* `LatticeSurgery.seamProj_mulVec_roughMerge_cosetState_eq_zero`: the outcome `s` has
  probability zero on `|u + C_X⟩` when no representative of the coset has seam values `s`.

The span of the coset states is the code space (`CSSCode.span_cosetState_eq_codeSpace`), so
the identity determines the post-measurement state of every code state of the merged patch.
-/

open Finset Matrix

namespace CSSCode

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The diagonal projector onto the computational basis states `|y⟩` whose values on the
sites `σ a` equal `s a`. It is the joint spectral projector of the operators `Z_{σ a}` for
the outcomes `(-1)^{s a}`, the measurement of the seam qubits in Horsman et al.
(arXiv:1111.4022, §3). -/
noncomputable def seamProj (σ : A → ι) (s : A → F2) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.diagonal fun y => if y ∘ σ = s then 1 else 0

open Classical in
/-- The seam projector keeps the amplitudes of the basis states with seam values `s` and
deletes the others. -/
theorem seamProj_mulVec_apply (σ : A → ι) (s : A → F2) (ψ : (ι → F2) → ℂ) (y : ι → F2) :
    (seamProj σ s *ᵥ ψ) y = if y ∘ σ = s then ψ y else 0 := by
  rw [seamProj, Matrix.mulVec_diagonal]
  split_ifs <;> simp

open Classical in
/-- **Seam projection of a CSS coset state.** If `w` represents the coset `u + C_X` and has
seam values `s`, then projecting `|u + C_X⟩` onto the seam outcome `s` leaves the indicator of
the coset `w + K`, where `K` is the subcode of `X` vectors vanishing on the seam
(Gottesman, eq. (5.4), p. 79, for the coset states). -/
theorem seamProj_mulVec_cosetState (C : CSSCode ι) (σ : A → ι) (s : A → F2)
    (u w : ι → F2) (hw : w - u ∈ C.C_X) (hs : w ∘ σ = s) :
    seamProj σ s *ᵥ C.cosetState u =
      fun y => if y - w ∈ C.C_X ∧ (y - w) ∘ σ = 0 then 1 else 0 := by
  funext y
  rw [seamProj_mulVec_apply, cosetState]
  have hsplit : y - u = (y - w) + (w - u) := by abel
  have hcomp : (y - w) ∘ σ = y ∘ σ - w ∘ σ := rfl
  by_cases h1 : y ∘ σ = s
  · have h1' : (y - w) ∘ σ = 0 := by rw [hcomp, h1, hs, sub_self]
    have hiff : y - u ∈ C.C_X ↔ y - w ∈ C.C_X := by
      rw [hsplit]
      exact ⟨fun h => by simpa using C.C_X.sub_mem h hw, fun h => C.C_X.add_mem h hw⟩
    simp only [h1, h1', hiff, and_true, ite_true]
  · have h1' : ¬ (y - w) ∘ σ = 0 := by
      rw [hcomp, sub_eq_zero, hs]
      exact h1
    simp only [h1, h1', and_false, ite_false]

/-- The seam outcome `s` has probability zero on `|u + C_X⟩` when no element of the coset
`u + C_X` has seam values `s`. -/
theorem seamProj_mulVec_cosetState_eq_zero (C : CSSCode ι) (σ : A → ι) (s : A → F2)
    (u : ι → F2) (h : ∀ w, w - u ∈ C.C_X → w ∘ σ ≠ s) :
    seamProj σ s *ᵥ C.cosetState u = 0 := by
  funext y
  rw [seamProj_mulVec_apply, cosetState]
  by_cases h1 : y ∘ σ = s
  · by_cases h2 : y - u ∈ C.C_X
    · exact absurd h1 (h y h2)
    · simp [h1, h2]
  · simp [h1]

end CSSCode

namespace LatticeSurgery

open CSSCode

variable (m : ℕ)

/-- The top patch inside the merged patch: rows `0, …, m` of the `2 m + 2` qubit rows and
rows `0, …, m - 1` of the `2 m + 1` vertical rows (Horsman et al., arXiv:1111.4022, Fig. 6). -/
def embTop : SurfaceQubit m → RoughQubit m
  | .inl (r, c) => .inl (⟨r.val, by omega⟩, c)
  | .inr (i, j) => .inr (⟨i.val, by omega⟩, j)

/-- The bottom patch inside the merged patch: rows `m + 1, …, 2 m + 1` of the qubit rows and
rows `m + 1, …, 2 m` of the vertical rows; row `m` of the vertical rows is the seam
(Horsman et al., arXiv:1111.4022, Fig. 6). -/
def embBot : SurfaceQubit m → RoughQubit m
  | .inl (r, c) => .inl (⟨r.val + (m + 1), by omega⟩, c)
  | .inr (i, j) => .inr (⟨i.val + (m + 1), by omega⟩, j)

/-- Reading the top patch of a glued configuration returns the top configuration. -/
theorem comp_embTop_glue (u₁ u₂ : SurfaceQubit m → F2) (s : Fin m → F2) :
    glue m u₁ u₂ s ∘ embTop m = u₁ := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · have := r.isLt
    simp [glue, embTop, show r.val ≤ m by omega]
  · simp [glue, embTop]

/-- Reading the bottom patch of a glued configuration returns the bottom configuration. -/
theorem comp_embBot_glue (u₁ u₂ : SurfaceQubit m → F2) (s : Fin m → F2) :
    glue m u₁ u₂ s ∘ embBot m = u₂ := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · simp [glue, embBot, show ¬ r.val + (m + 1) ≤ m by omega]
  · simp [glue, embBot, show ¬ i.val + (m + 1) < m by omega,
      show i.val + (m + 1) ≠ m by omega]

/-- Reading the seam of a glued configuration returns the seam values. -/
theorem comp_seam_glue (u₁ u₂ : SurfaceQubit m → F2) (s : Fin m → F2) :
    glue m u₁ u₂ s ∘ seam m = s := by
  funext j
  exact glue_seam m u₁ u₂ s j

/-- Every configuration of the merged patch is glued from its two patches and its seam. -/
theorem glue_parts (y : RoughQubit m → F2) :
    glue m (y ∘ embTop m) (y ∘ embBot m) (y ∘ seam m) = y := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · have := r.isLt
    simp only [glue, Function.comp_apply, embTop, embBot]
    split_ifs with h
    · rfl
    · congr 3
      exact Fin.ext (by simp; omega)
  · have := i.isLt
    simp only [glue, Function.comp_apply, embTop, embBot, seam]
    split_ifs with h h'
    · rfl
    · congr 3
      exact Fin.ext (by simp [h'])
    · congr 3
      exact Fin.ext (by simp; omega)

/-- Two glued configurations agree only when their patches and seams agree. -/
theorem glue_eq_glue_iff (u₁ u₂ u₁' u₂' : SurfaceQubit m → F2) (s s' : Fin m → F2) :
    glue m u₁ u₂ s = glue m u₁' u₂' s' ↔ u₁ = u₁' ∧ u₂ = u₂' ∧ s = s' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← comp_embTop_glue m u₁ u₂ s, h, comp_embTop_glue]
    · rw [← comp_embBot_glue m u₁ u₂ s, h, comp_embBot_glue]
    · rw [← comp_seam_glue m u₁ u₂ s, h, comp_seam_glue]
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- Gluing commutes with subtraction. -/
theorem glue_sub (u₁ u₂ u₁' u₂' : SurfaceQubit m → F2) (s s' : Fin m → F2) :
    glue m u₁ u₂ s - glue m u₁' u₂' s' = glue m (u₁ - u₁') (u₂ - u₂') (s - s') := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp only [glue, Pi.sub_apply] <;> split_ifs <;> rfl

open Classical in
/-- The state of the merged patch that is `Ψ` on the two patches (top patch first) and the
seam product state `|s⟩` on the seam qubits. -/
noncomputable def seamGlue (Ψ : (SurfaceQubit m ⊕ SurfaceQubit m → F2) → ℂ) (s : Fin m → F2) :
    (RoughQubit m → F2) → ℂ :=
  fun y => if y ∘ seam m = s then Ψ (Sum.elim (y ∘ embTop m) (y ∘ embBot m)) else 0

/-- The `X̄ X̄` string of the rough merge: the bottom row of the top patch and the top row of
the bottom patch. -/
def seamLogicalXX : RoughQubit m → F2 :=
  glue m (Rect.xRow m m (Fin.last m)) (Rect.xRow m m 0) 0

/-- **Membership in the seam-trivial subcode of the rough merge.** A difference `y - w` is an
`X` vector of the merged patch vanishing on the seam if and only if `y` and `w` agree on the
seam and, for one `κ`, the top and bottom patches of `y` lie in the cosets of the patches of
`w + κ X̄ X̄` (Horsman et al., arXiv:1111.4022, §3; via `roughSplit_iff`). -/
theorem roughSplit_sub_iff (y w : RoughQubit m → F2) :
    (y - w ∈ (roughMergeCode m).C_X ∧ (y - w) ∘ seam m = 0) ↔
      y ∘ seam m = w ∘ seam m ∧ ∃ κ : F2,
        y ∘ embTop m - (w ∘ embTop m + κ • Rect.xRow m m (Fin.last m)) ∈ (surfaceCode m).C_X ∧
        y ∘ embBot m - (w ∘ embBot m + κ • Rect.xRow m m 0) ∈ (surfaceCode m).C_X := by
  have hseam : (y - w) ∘ seam m = 0 ↔ ∀ j, (y - w) (seam m j) = 0 := funext_iff
  have hdiff : y - w = glue m (y ∘ embTop m - w ∘ embTop m) (y ∘ embBot m - w ∘ embBot m)
      (y ∘ seam m - w ∘ seam m) := by
    conv_lhs => rw [← glue_parts m y, ← glue_parts m w]
    exact glue_sub m _ _ _ _ _ _
  rw [hseam, roughSplit_iff]
  constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, κ, h⟩
    rw [glue_smul, ← glue_add, hdiff, glue_eq_glue_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨?_, κ, ?_, ?_⟩
    · simpa [sub_eq_zero] using h3
    · have : y ∘ embTop m - (w ∘ embTop m + κ • Rect.xRow m m (Fin.last m)) = u₁ := by
        rw [← sub_sub, h1]; abel_nf
      rwa [this]
    · have : y ∘ embBot m - (w ∘ embBot m + κ • Rect.xRow m m 0) = u₂ := by
        rw [← sub_sub, h2]; abel_nf
      rwa [this]
  · rintro ⟨hs, κ, h1, h2⟩
    refine ⟨_, h1, _, h2, κ, ?_⟩
    rw [glue_smul, ← glue_add, hdiff, glue_eq_glue_iff]
    refine ⟨?_, ?_, ?_⟩
    · abel_nf
    · abel_nf
    · rw [hs, sub_self]; simp

open Classical in
/-- **The seam projection identity of the rough merge.** Let `w` represent the coset
`u + C_X` of the merged patch. Reading the seam qubits in the `Z` basis with outcome
`s = w|_seam` sends the coset state `|u + C_X⟩` to the seam product state `|s⟩` tensored with
`∑_κ |w_top + κ x̄_last + C_X⟩ ⊗ |w_bot + κ x̄_0 + C_X⟩`, the two patch coset states that the
logical string `X̄ X̄` exchanges. This is the physical content of the rough merge of Horsman et
al. (arXiv:1111.4022, §3, Fig. 6): after the seam readout, the merged code state factors into
the two patches and the seam, and the patch state is the `X̄ X̄`-symmetrized product
(`grownKet0_eq` at the logical level). -/
theorem seamProj_mulVec_roughMerge_cosetState (u w : RoughQubit m → F2)
    (hw : w - u ∈ (roughMergeCode m).C_X) :
    seamProj (seam m) (w ∘ seam m) *ᵥ (roughMergeCode m).cosetState u =
      seamGlue m (∑ κ : F2, tensorSum
        ((surfaceCode m).cosetState (w ∘ embTop m + κ • Rect.xRow m m (Fin.last m)))
        ((surfaceCode m).cosetState (w ∘ embBot m + κ • Rect.xRow m m 0))) (w ∘ seam m) := by
  rw [seamProj_mulVec_cosetState _ _ _ u w hw rfl]
  funext y
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  simp only [seamGlue, Finset.sum_apply, huniv,
    Finset.sum_pair (show (0 : F2) ≠ 1 by decide), tensorSum, Sum.elim_comp_inl,
    Sum.elim_comp_inr, cosetState, roughSplit_sub_iff, zero_smul, add_zero, one_smul]
  by_cases hs : y ∘ seam m = w ∘ seam m
  · have hx := (xRow_logical m (Fin.last m)).2
    have key : ∀ a t x : SurfaceQubit m → F2, a - t ∈ (surfaceCode m).C_X →
        a - (t + x) ∈ (surfaceCode m).C_X → x ∈ (surfaceCode m).C_X := by
      intro a t x h0 h1
      have := (surfaceCode m).C_X.sub_mem h0 h1
      rwa [show a - t - (a - (t + x)) = x by abel] at this
    have hex : ∀ κ : F2, κ = 0 ∨ κ = 1 := by decide
    have e : ∀ A B : F2 → Prop, (∃ κ : F2, A κ ∧ B κ) ↔ ((A 0 ∧ B 0) ∨ (A 1 ∧ B 1)) := by
      intro A B
      constructor
      · rintro ⟨κ, hκ⟩
        rcases hex κ with rfl | rfl
        · exact Or.inl hκ
        · exact Or.inr hκ
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    simp only [hs, true_and, ite_true, e, zero_smul, add_zero, one_smul]
    by_cases h0 : y ∘ embTop m - w ∘ embTop m ∈ (surfaceCode m).C_X <;>
    by_cases h1 : y ∘ embTop m - (w ∘ embTop m + Rect.xRow m m (Fin.last m)) ∈ (surfaceCode m).C_X
    · exact absurd (key _ _ _ h0 h1) hx
    all_goals
      by_cases h2 : y ∘ embBot m - w ∘ embBot m ∈ (surfaceCode m).C_X <;>
      by_cases h3 : y ∘ embBot m - (w ∘ embBot m + Rect.xRow m m 0) ∈ (surfaceCode m).C_X <;>
      simp [h0, h1, h2, h3]
  · simp [hs]

/-- The seam outcome `s` has probability zero on the coset state `|u + C_X⟩` of the merged
patch when no element of the coset has seam values `s` (Horsman et al., arXiv:1111.4022,
§3). -/
theorem seamProj_mulVec_roughMerge_cosetState_eq_zero (u : RoughQubit m → F2) (s : Fin m → F2)
    (h : ∀ w, w - u ∈ (roughMergeCode m).C_X → w ∘ seam m ≠ s) :
    seamProj (seam m) s *ᵥ (roughMergeCode m).cosetState u = 0 :=
  seamProj_mulVec_cosetState_eq_zero _ _ _ u h

end LatticeSurgery
