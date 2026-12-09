/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgerySeam
import FTQCLean.Stabilizer.CSSLogical

/-!
# The seam identity of the smooth merge, by Hadamard duality

Horsman, Fowler, Devitt and Van Meter, *Surface code quantum computing by lattice surgery*
(arXiv:1111.4022, §3) describe two merges of planar patches: the rough merge, whose seam
qubits start in `|0⟩` and are read in the `Z` basis at the split, measures `X̄ X̄`; the smooth
merge, whose seam qubits start in `|+⟩` and are read in the `X` basis, measures `Z̄ Z̄`. The two
are exchanged by the transversal Hadamard gate, which swaps the `X` and `Z` checks.

`FTQCLean.FT.LatticeSurgerySeam` proves the seam projection identity of the rough merge. This
module states the identity once for any CSS code whose `X` vectors vanishing on a set of seam
sites split into the `X` vectors of two parts plus multiples of one joint string
(`CSSCode.seamProj_mulVec_cosetState_split`), recovers the rough identity as an instance
(`LatticeSurgery.seamProj_mulVec_roughMerge_cosetState'`), proves the smooth split
(`LatticeSurgery.smoothSplit_iff`: the `Z` vectors of `surfaceMergeCode m` vanishing on the seam
ancillas are the `Z` vectors of the two patches plus multiples of `Z̄₁ Z̄₂`), and obtains the
smooth seam identity in the Hadamard basis by applying the generic statement to the dual code
`(surfaceMergeCode m).dual` and conjugating by `H^{⊗n}`
(`LatticeSurgery.seamProjX_mulVec_smoothMerge`).

## Main declarations

* `CSSCode.splitGlue p₁ p₂ σ Ψ s`: the state that is `Ψ` on two parts and `|s⟩` on the seam.
* `CSSCode.seamProj_mulVec_cosetState_split`: the generic seam identity.
* `LatticeSurgery.vecMul_surfaceMergeHZ`, `LatticeSurgery.smoothSplit_iff`,
  `LatticeSurgery.smoothSplit_sub_iff`: the smooth split.
* `LatticeSurgery.seamProj_mulVec_smoothMerge_dual_cosetState`: the smooth seam identity for the
  coset states of `C_Z` in the computational basis.
* `LatticeSurgery.seamProjX_mulVec_smoothMerge`: **the smooth seam identity.** Reading the seam
  ancillas in the `X` basis (the projector `H P_s H†`) sends the Hadamard-basis codeword
  `H^{⊗n} |u + C_Z⟩` of the merged patch to
  `H^{⊗n} (|s⟩ ⊗ ∑_κ |w₁ + κ z̄_R + C_Z⟩ ⊗ |w₂ + κ z̄_L + C_Z⟩)`; the Hadamard-basis codewords
  span the code space of `surfaceMergeCode m` (`CSSCode.span_transversalH_cosetState_eq_codeSpace`).
-/

open Finset Matrix

namespace CSSCode

open LatticeSurgery

variable {ι ι₁ ι₂ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
  [Fintype ι₂] [DecidableEq ι₂]

open Classical in
/-- The state that is `Ψ` on the two parts `p₁`, `p₂` of a register and the product state `|s⟩`
on the seam sites `σ` (Horsman et al., arXiv:1111.4022, §3: after the split the merged code
state factors into the patches and the seam). -/
noncomputable def splitGlue (p₁ : ι₁ → ι) (p₂ : ι₂ → ι) (σ : A → ι)
    (Ψ : (ι₁ ⊕ ι₂ → F2) → ℂ) (s : A → F2) : (ι → F2) → ℂ :=
  fun y => if y ∘ σ = s then Ψ (Sum.elim (y ∘ p₁) (y ∘ p₂)) else 0

open Classical in
/-- **The generic seam identity.** Let `C` be a CSS code on a register with two parts `p₁`, `p₂`
and seam sites `σ`, and suppose the `X` vectors of `C` vanishing on the seam are exactly the sums
of `X` vectors of `C₁` and `C₂` on the parts and a multiple of the joint string `(ℓ₁, ℓ₂)`, in the
coset form `hsplit`, with `ℓ₁ ∉ C₁.C_X`. If `w` represents the coset `u + C_X`, then reading the
seam in the `Z` basis with outcome `s = w|_σ` sends `|u + C_X⟩` to
`|s⟩ ⊗ ∑_κ |w₁ + κ ℓ₁ + C₁⟩ ⊗ |w₂ + κ ℓ₂ + C₂⟩` (Horsman et al., arXiv:1111.4022, §3). -/
theorem seamProj_mulVec_cosetState_split (C : CSSCode ι) (C₁ : CSSCode ι₁) (C₂ : CSSCode ι₂)
    (p₁ : ι₁ → ι) (p₂ : ι₂ → ι) (σ : A → ι) (ℓ₁ : ι₁ → F2) (ℓ₂ : ι₂ → F2)
    (hℓ : ℓ₁ ∉ C₁.C_X)
    (hsplit : ∀ y w : ι → F2, (y - w ∈ C.C_X ∧ (y - w) ∘ σ = 0) ↔
      y ∘ σ = w ∘ σ ∧ ∃ κ : F2, y ∘ p₁ - (w ∘ p₁ + κ • ℓ₁) ∈ C₁.C_X ∧
        y ∘ p₂ - (w ∘ p₂ + κ • ℓ₂) ∈ C₂.C_X)
    (u w : ι → F2) (hw : w - u ∈ C.C_X) :
    seamProj σ (w ∘ σ) *ᵥ C.cosetState u =
      splitGlue p₁ p₂ σ (∑ κ : F2, tensorSum (C₁.cosetState (w ∘ p₁ + κ • ℓ₁))
        (C₂.cosetState (w ∘ p₂ + κ • ℓ₂))) (w ∘ σ) := by
  rw [seamProj_mulVec_cosetState _ _ _ u w hw rfl]
  funext y
  have huniv : (Finset.univ : Finset F2) = {0, 1} := by decide
  simp only [splitGlue, Finset.sum_apply, huniv,
    Finset.sum_pair (show (0 : F2) ≠ 1 by decide), tensorSum, Sum.elim_comp_inl,
    Sum.elim_comp_inr, cosetState, hsplit, zero_smul, add_zero, one_smul]
  by_cases hs : y ∘ σ = w ∘ σ
  · have key : ∀ a t x : ι₁ → F2, a - t ∈ C₁.C_X → a - (t + x) ∈ C₁.C_X → x ∈ C₁.C_X := by
      intro a t x h0 h1
      have := C₁.C_X.sub_mem h0 h1
      rwa [show a - t - (a - (t + x)) = x by abel] at this
    have hex : ∀ κ : F2, κ = 0 ∨ κ = 1 := by decide
    have e : ∀ P Q : F2 → Prop, (∃ κ : F2, P κ ∧ Q κ) ↔ ((P 0 ∧ Q 0) ∨ (P 1 ∧ Q 1)) := by
      intro P Q
      constructor
      · rintro ⟨κ, hκ⟩
        rcases hex κ with rfl | rfl
        · exact Or.inl hκ
        · exact Or.inr hκ
      · rintro (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
    simp only [hs, true_and, ite_true, e, zero_smul, add_zero, one_smul]
    by_cases h0 : y ∘ p₁ - w ∘ p₁ ∈ C₁.C_X <;>
    by_cases h1 : y ∘ p₁ - (w ∘ p₁ + ℓ₁) ∈ C₁.C_X
    · exact absurd (key _ _ _ h0 h1) hℓ
    all_goals
      by_cases h2 : y ∘ p₂ - w ∘ p₂ ∈ C₂.C_X <;>
      by_cases h3 : y ∘ p₂ - (w ∘ p₂ + ℓ₂) ∈ C₂.C_X <;>
      simp [h0, h1, h2, h3]
  · simp [hs]

end CSSCode

namespace LatticeSurgery

open CSSCode

variable (m : ℕ)

/-- The rough-merge state `seamGlue` is the generic `splitGlue` for the top patch, the bottom
patch and the seam row. -/
theorem seamGlue_eq_splitGlue :
    seamGlue m = splitGlue (embTop m) (embBot m) (seam m) := by
  funext Ψ s y
  simp only [seamGlue, splitGlue]
  congr

/-- **The rough seam identity as an instance of the generic one** (Horsman et al.,
arXiv:1111.4022, §3, Fig. 6): the same statement as `seamProj_mulVec_roughMerge_cosetState`,
obtained from `CSSCode.seamProj_mulVec_cosetState_split` and `roughSplit_sub_iff`. -/
theorem seamProj_mulVec_roughMerge_cosetState' (u w : RoughQubit m → F2)
    (hw : w - u ∈ (roughMergeCode m).C_X) :
    seamProj (seam m) (w ∘ seam m) *ᵥ (roughMergeCode m).cosetState u =
      seamGlue m (∑ κ : F2, tensorSum
        ((surfaceCode m).cosetState (w ∘ embTop m + κ • xRow m (Fin.last m)))
        ((surfaceCode m).cosetState (w ∘ embBot m + κ • xRow m 0))) (w ∘ seam m) := by
  rw [seamGlue_eq_splitGlue]
  exact seamProj_mulVec_cosetState_split _ _ _ _ _ _ _ _ (xRow_logical m (Fin.last m)).2
    (roughSplit_sub_iff m) u w hw

/-! ### The smooth split -/

/-- The `Z` string with values `g` along column `c₀` of `surfaceCode m`. -/
def colVec (c₀ : Fin (m + 1)) (g : Fin (m + 1) → F2) : SurfaceQubit m → F2 :=
  Sum.elim (fun p => if p.2 = c₀ then g p.1 else 0) 0

/-- **A combination of the `Z` checks of the smooth merge.** With coefficients `w₁`, `w₂` on the
faces of the two patches and `w₃` on the `m + 1` seam faces, the combination is
`w₁ H_Z + (w₃ along the right column)` on the left patch, `w₂ H_Z + (w₃ along the left column)`
on the right patch, and `w₃(i) + w₃(i + 1)` on the seam ancilla `i` (Horsman et al.,
arXiv:1111.4022, §3; the check matrix `surfaceMergeHZ`). -/
theorem vecMul_surfaceMergeHZ (w₁ w₂ : Fin (m + 1) × Fin m → F2) (w₃ : Fin (m + 1) → F2) :
    Sum.elim (Sum.elim w₁ w₂) w₃ ᵥ* surfaceMergeHZ m =
      Sum.elim (Sum.elim (w₁ ᵥ* hgpHZ (openRepCheck m) (openRepCheck m) + colVec m (Fin.last m) w₃)
        (w₂ ᵥ* hgpHZ (openRepCheck m) (openRepCheck m) + colVec m 0 w₃))
        (fun i => w₃ i.castSucc + w₃ i.succ) := by
  funext q
  rcases q with ((⟨r', c⟩ | ⟨i', j'⟩) | (⟨r', c⟩ | ⟨i', j'⟩)) | i
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, colVec, ite_and]
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, colVec]
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, colVec, ite_and]
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, colVec]
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, surfaceMergeHZ, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]
    exact sum_mul_openRepCheck_row m w₃ i

/-- A constant string along the right column is a multiple of `Z̄_R`. -/
theorem colVec_last_const (κ : F2) :
    colVec m (Fin.last m) (fun _ => κ) = κ • surfaceZLogRight m := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · by_cases h : c = Fin.last m <;> simp [colVec, surfaceZLogRight, h]
  · simp [colVec, surfaceZLogRight]

/-- A constant string along the left column is a multiple of `Z̄_L`. -/
theorem colVec_zero_const (κ : F2) :
    colVec m 0 (fun _ => κ) = κ • surfaceZLogLeft m := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · by_cases h : c = 0 <;> simp [colVec, surfaceZLogLeft, h]
  · simp [colVec, surfaceZLogLeft]

/-- The joint logical `Z̄_R Z̄_L` of the smooth merge, extended by zero on the seam ancillas. -/
def smoothZZ : SurfaceMergeQubit m → F2 :=
  Sum.elim (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) 0

/-- **The smooth split** (Horsman et al., arXiv:1111.4022, §3; Gottesman, §17.3.3). Measuring
`X` on the seam ancillas keeps exactly the `Z`-type stabilizers of the merged patch that vanish
on the ancillas, and these are the sums of a `Z` stabilizer of each patch and possibly
`Z̄_R Z̄_L`. -/
theorem smoothSplit_iff (v : SurfaceMergeQubit m → F2) :
    (v ∈ (surfaceMergeCode m).C_Z ∧ v ∘ Sum.inr = 0) ↔
      ∃ z₁ ∈ (surfaceCode m).C_Z, ∃ z₂ ∈ (surfaceCode m).C_Z, ∃ κ : F2,
        v = Sum.elim (Sum.elim z₁ z₂) 0 + κ • smoothZZ m := by
  have hCZ : ∀ x, x ∈ (surfaceCode m).C_Z ↔
      ∃ w, w ᵥ* hgpHZ (openRepCheck m) (openRepCheck m) = x := fun x => by
    rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  have hM : ∀ x, x ∈ (surfaceMergeCode m).C_Z ↔ ∃ w, w ᵥ* surfaceMergeHZ m = x := fun x => by
    rw [surfaceMergeCode, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
  have hZZ : ∀ κ : F2, κ • smoothZZ m =
      Sum.elim (Sum.elim (colVec m (Fin.last m) fun _ => κ) (colVec m 0 fun _ => κ)) 0 := by
    intro κ
    rw [colVec_last_const, colVec_zero_const, smoothZZ]
    funext q
    rcases q with (q | q) | q <;> simp
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨w, rfl⟩ := (hM _).1 hv
    have hw : w = Sum.elim (Sum.elim (w ∘ Sum.inl ∘ Sum.inl) (w ∘ Sum.inl ∘ Sum.inr))
        (w ∘ Sum.inr) := by
      funext q; rcases q with (q | q) | q <;> rfl
    rw [hw, vecMul_surfaceMergeHZ] at hs ⊢
    have hstep : ∀ i : Fin m, w (Sum.inr i.castSucc) = w (Sum.inr i.succ) := by
      intro i
      have h := congrFun hs i
      exact CharTwo.add_eq_zero.mp h
    have hconst : ∀ c : Fin (m + 1), w (Sum.inr c) = w (Sum.inr 0) := by
      intro c
      induction c using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← hstep j, ih]
    have hw₃ : (w ∘ Sum.inr : Fin (m + 1) → F2) = fun _ => w (Sum.inr 0) := funext hconst
    refine ⟨(w ∘ Sum.inl ∘ Sum.inl) ᵥ* hgpHZ (openRepCheck m) (openRepCheck m),
      (hCZ _).2 ⟨_, rfl⟩, (w ∘ Sum.inl ∘ Sum.inr) ᵥ* hgpHZ (openRepCheck m) (openRepCheck m),
      (hCZ _).2 ⟨_, rfl⟩, w (Sum.inr 0), ?_⟩
    rw [hZZ, hw₃]
    funext q
    rcases q with (q | q) | q
    · rfl
    · rfl
    · simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply, add_zero]
      exact CharTwo.add_self_eq_zero _
  · rintro ⟨z₁, hz₁, z₂, hz₂, κ, rfl⟩
    obtain ⟨w₁, rfl⟩ := (hCZ _).1 hz₁
    obtain ⟨w₂, rfl⟩ := (hCZ _).1 hz₂
    have heq : Sum.elim (Sum.elim w₁ w₂) (fun _ => κ) ᵥ* surfaceMergeHZ m =
        Sum.elim (Sum.elim (w₁ ᵥ* hgpHZ (openRepCheck m) (openRepCheck m))
          (w₂ ᵥ* hgpHZ (openRepCheck m) (openRepCheck m))) 0 + κ • smoothZZ m := by
      rw [vecMul_surfaceMergeHZ, hZZ]
      funext q
      rcases q with (q | q) | q
      · rfl
      · rfl
      · simp [CharTwo.add_self_eq_zero]
    refine ⟨(hM _).2 ⟨_, heq⟩, ?_⟩
    funext i
    simp [smoothZZ]

/-- **The smooth split in coset form.** A difference `y - w` is a `Z` vector of the merged patch
vanishing on the seam ancillas if and only if `y` and `w` agree on the ancillas and, for one `κ`,
the two patches of `y` lie in the `C_Z` cosets of the patches of `w + κ Z̄_R Z̄_L`
(Horsman et al., arXiv:1111.4022, §3). -/
theorem smoothSplit_sub_iff (y w : SurfaceMergeQubit m → F2) :
    (y - w ∈ (surfaceMergeCode m).C_Z ∧ (y - w) ∘ Sum.inr = 0) ↔
      y ∘ Sum.inr = w ∘ Sum.inr ∧ ∃ κ : F2,
        y ∘ (Sum.inl ∘ Sum.inl) - (w ∘ (Sum.inl ∘ Sum.inl) + κ • surfaceZLogRight m) ∈
          (surfaceCode m).C_Z ∧
        y ∘ (Sum.inl ∘ Sum.inr) - (w ∘ (Sum.inl ∘ Sum.inr) + κ • surfaceZLogLeft m) ∈
          (surfaceCode m).C_Z := by
  rw [smoothSplit_iff]
  have hseam : (y - w) ∘ Sum.inr = 0 ↔ y ∘ Sum.inr = w ∘ Sum.inr := by
    constructor
    · intro h; funext i; exact sub_eq_zero.mp (congrFun h i)
    · intro h; funext i
      have := congrFun h i
      simp only [Function.comp_apply] at this
      simp [this]
  constructor
  · rintro ⟨z₁, hz₁, z₂, hz₂, κ, h⟩
    have h3 := congrArg (· ∘ Sum.inr) h
    have h1 := congrArg (· ∘ (Sum.inl ∘ Sum.inl)) h
    have h2 := congrArg (· ∘ (Sum.inl ∘ Sum.inr)) h
    refine ⟨hseam.1 ?_, κ, ?_, ?_⟩
    · funext i; simpa [smoothZZ] using congrFun h3 i
    · have : y ∘ (Sum.inl ∘ Sum.inl) - (w ∘ (Sum.inl ∘ Sum.inl) + κ • surfaceZLogRight m) =
          z₁ := by
        funext q
        have := congrFun h1 q
        simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Sum.elim_inl, smoothZZ] at this ⊢
        rw [sub_add_eq_sub_sub, this]; ring
      rwa [this]
    · have : y ∘ (Sum.inl ∘ Sum.inr) - (w ∘ (Sum.inl ∘ Sum.inr) + κ • surfaceZLogLeft m) =
          z₂ := by
        funext q
        have := congrFun h2 q
        simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          Sum.elim_inl, Sum.elim_inr, smoothZZ] at this ⊢
        rw [sub_add_eq_sub_sub, this]; ring
      rwa [this]
  · rintro ⟨hs, κ, h1, h2⟩
    refine ⟨_, h1, _, h2, κ, ?_⟩
    funext q
    rcases q with (q | q) | q
    · simp [smoothZZ]; ring
    · simp [smoothZZ]; ring
    · have := congrFun hs q
      simp only [Function.comp_apply] at this
      simp [smoothZZ, this]

/-- `Z̄_R` is not a `Z` stabilizer of the patch: it anticommutes with `X̄`. -/
theorem surfaceZLogRight_notMem_C_Z : surfaceZLogRight m ∉ (surfaceCode m).C_Z := by
  intro h
  have h0 := LinearCode.mem_dual.1 (surfaceXLog_mem_dual_C_Z m) _ h
  rw [dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogRight] at h0
  exact one_ne_zero h0

/-! ### The smooth seam identity -/

/-- **The smooth seam identity for the `Z`-coset states** (Horsman et al., arXiv:1111.4022, §3).
For the dual code `(surfaceMergeCode m).dual` (whose `X` vectors are the `Z` vectors of the
smooth merge), if `w` represents `u + C_Z` then reading the seam ancillas in the `Z` basis with
outcome `s = w|_anc` gives `|s⟩ ⊗ ∑_κ |w₁ + κ Z̄_R + C_Z⟩ ⊗ |w₂ + κ Z̄_L + C_Z⟩`. This is
`CSSCode.seamProj_mulVec_cosetState_split` with `smoothSplit_sub_iff`; its Hadamard transform is
the smooth seam identity `seamProjX_mulVec_smoothMerge`. -/
theorem seamProj_mulVec_smoothMerge_dual_cosetState (u w : SurfaceMergeQubit m → F2)
    (hw : w - u ∈ (surfaceMergeCode m).C_Z) :
    seamProj Sum.inr (w ∘ Sum.inr) *ᵥ (surfaceMergeCode m).dual.cosetState u =
      splitGlue (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr
        (∑ κ : F2, tensorSum
          ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inl) + κ • surfaceZLogRight m))
          ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inr) + κ • surfaceZLogLeft m)))
        (w ∘ Sum.inr) :=
  seamProj_mulVec_cosetState_split (surfaceMergeCode m).dual (surfaceCode m).dual
    (surfaceCode m).dual _ _ _ _ _ (surfaceZLogRight_notMem_C_Z m) (smoothSplit_sub_iff m) u w hw

/-- The projector of the outcome `s` of the measurement of the seam ancillas of the smooth
merge in the `X` basis: `H^{⊗n} P_s H^{⊗n}†` (Horsman et al., arXiv:1111.4022, §3). -/
noncomputable def seamProjX (s : Fin m → F2) :
    Matrix (SurfaceMergeQubit m → F2) (SurfaceMergeQubit m → F2) ℂ :=
  Clifford.transversalH (SurfaceMergeQubit m) * seamProj Sum.inr s *
    (Clifford.transversalH (SurfaceMergeQubit m))ᴴ

/-- **The smooth seam identity** (Horsman et al., arXiv:1111.4022, §3; Gottesman, §17.3.3). The
Hadamard-basis codewords `H^{⊗n} |u + C_Z⟩` (`u` commuting with the `X` checks) span the code
space of the smooth merge `surfaceMergeCode m`
(`CSSCode.span_transversalH_cosetState_eq_codeSpace`). For a representative `w` of `u + C_Z`,
reading the seam ancillas in the `X` basis with outcome `s = w|_anc` sends this codeword to
`H^{⊗n} (|s⟩ ⊗ ∑_κ |w₁ + κ Z̄_R + C_Z⟩ ⊗ |w₂ + κ Z̄_L + C_Z⟩)`: the seam in the `X` basis state
`H^{⊗m}|s⟩` and the two patches in the `Z̄_R Z̄_L`-symmetrized product of Hadamard-basis patch
codewords. It is the Hadamard dual of `seamProj_mulVec_roughMerge_cosetState`, both being
instances of `CSSCode.seamProj_mulVec_cosetState_split`. -/
theorem seamProjX_mulVec_smoothMerge (u w : SurfaceMergeQubit m → F2)
    (hw : w - u ∈ (surfaceMergeCode m).C_Z) :
    seamProjX m (w ∘ Sum.inr) *ᵥ
        (Clifford.transversalH (SurfaceMergeQubit m) *ᵥ (surfaceMergeCode m).dual.cosetState u) =
      Clifford.transversalH (SurfaceMergeQubit m) *ᵥ
        splitGlue (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr
          (∑ κ : F2, tensorSum
            ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inl) + κ • surfaceZLogRight m))
            ((surfaceCode m).dual.cosetState (w ∘ (Sum.inl ∘ Sum.inr) + κ • surfaceZLogLeft m)))
          (w ∘ Sum.inr) := by
  have hU := Clifford.transversalH_mem_unitaryGroup (ι := SurfaceMergeQubit m)
  rw [seamProjX, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').1 hU, Matrix.mul_one,
    ← Matrix.mulVec_mulVec,
    seamProj_mulVec_smoothMerge_dual_cosetState m u w hw]

end LatticeSurgery
