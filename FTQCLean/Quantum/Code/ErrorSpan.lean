/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalDimension

/-!
# Lifting logical actions through an arbitrary family of errors

Take the span of the images of a code under a family of linear maps.
If a logical action commutes with the compressed Gram matrices of these
maps, it has a canonical extension to this span. The extension acts on
the original codeword in each error image, even when the images overlap.
A transition on the output commutes with this extension after compression
if all its blocks between the images commute with the initial action.

This argument uses the same matrix elements as the Knill–Laflamme
criterion (Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Theorems 2.7 and 2.9) and the correctable observables criterion
of Bény, Kempf and Kribs, arXiv:0705.1574, Theorem 11. For the action
on error images compare Vy, Wang and Jacobs, arXiv:1210.8007, Eq. (1).
No orthogonal error basis is needed.
-/

open Matrix Module

namespace QCode

variable {n m : Type*} [Fintype n] {Q : QCode n} {D : Set (Matrix m n ℂ)}

/-- The coherent span of the erroneous codewords. The error family
may be infinite and its maps need not preserve the ambient dimension. -/
def errorSpan (Q : QCode n) (D : Set (Matrix m n ℂ)) : QCode m :=
  Submodule.span ℂ {v | ∃ E ∈ D, ∃ u ∈ Q, v = E *ᵥ u}

theorem mem_errorSpan {E : Matrix m n ℂ} (he : E ∈ D) {v : n → ℂ} (hv : v ∈ Q) :
    E *ᵥ v ∈ Q.errorSpan D :=
  Submodule.subset_span ⟨E, he, v, hv, rfl⟩

variable [Fintype m] [DecidableEq n]

/-- Pulling back by all error maps separates vectors in their image span. -/
theorem errorSpan_ext {v w : m → ℂ} (hv : v ∈ Q.errorSpan D) (hw : w ∈ Q.errorSpan D)
    (h : ∀ E ∈ D, Q.projMatrix *ᵥ (Eᴴ *ᵥ v) = Q.projMatrix *ᵥ (Eᴴ *ᵥ w)) : v = w := by
  refine eq_of_forall_star_dotProduct_eq hv hw fun z hz => ?_
  induction hz using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨E, he, u, hu, rfl⟩ := hm
    rw [← star_dotProduct_conjTranspose_mulVec, ← star_dotProduct_conjTranspose_mulVec,
      ← Q.star_dotProduct_projMatrix_mulVec hu, h E he, Q.star_dotProduct_projMatrix_mulVec hu]
  | zero => rw [star_zero, zero_dotProduct, zero_dotProduct]
  | add _ _ _ _ h₁ h₂ => rw [star_add, add_dotProduct, add_dotProduct, h₁, h₂]
  | smul _ _ _ ih => rw [star_smul, smul_dotProduct, smul_dotProduct, ih]

variable [DecidableEq m]

theorem pull_errorSpan {E : Matrix m n ℂ} (he : E ∈ D) (Q : QCode n) (v : m → ℂ) :
    Q.projMatrix *ᵥ (Eᴴ *ᵥ ((Q.errorSpan D).projMatrix *ᵥ v)) =
      Q.projMatrix *ᵥ (Eᴴ *ᵥ v) := by
  refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem _) (Q.projMatrix_mulVec_mem _)
    fun u hu => ?_
  rw [Q.star_dotProduct_projMatrix_mulVec hu, Q.star_dotProduct_projMatrix_mulVec hu,
    star_dotProduct_conjTranspose_mulVec, star_dotProduct_conjTranspose_mulVec E,
    (Q.errorSpan D).star_dotProduct_projMatrix_mulVec (mem_errorSpan he hu)]

/-- A matrix on the output space extending `B` through every error
image and vanishing on the orthogonal complement of the image span.
The pullback equation and range condition determine it uniquely. -/
structure ErrorLift (Q : QCode n) (D : Set (Matrix m n ℂ)) (B : Matrix n n ℂ)
    (C : Matrix m m ℂ) : Prop where
  mem : ∀ v, C *ᵥ v ∈ Q.errorSpan D
  pull : ∀ E ∈ D, ∀ v, Q.projMatrix *ᵥ (Eᴴ *ᵥ (C *ᵥ v)) =
    B *ᵥ (Q.projMatrix *ᵥ (Eᴴ *ᵥ v))

variable {B : Matrix n n ℂ} {C H : Matrix m m ℂ}

omit [DecidableEq m] in
theorem ErrorLift.unique {C' : Matrix m m ℂ} (h : ErrorLift Q D B C)
    (h' : ErrorLift Q D B C') : C = C' := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => errorSpan_ext (h.mem _) (h'.mem _) fun E he => ?_
  exact (h.pull E he v).trans (h'.pull E he v).symm

omit [DecidableEq m] in
theorem mulVec_mem_of_commute_projMatrix (hb : Commute B Q.projMatrix)
    {u : n → ℂ} (hu : u ∈ Q) : B *ᵥ u ∈ Q := by
  rw [← Submodule.projMatrix_mulVec_eq_self_iff, mulVec_mulVec, ← hb.eq,
    ← mulVec_mulVec, Q.projMatrix_mulVec_of_mem hu]

/-- Move a logical operator across a compressed observable on a codeword. -/
theorem commute_on_compression (hb : Commute B Q.projMatrix) {M : Matrix n n ℂ}
    (h : Commute B (Q.projMatrix * M * Q.projMatrix)) {v : n → ℂ} (hv : v ∈ Q) :
    B *ᵥ (Q.projMatrix *ᵥ (M *ᵥ v)) = Q.projMatrix *ᵥ (M *ᵥ (B *ᵥ v)) := by
  have hB := Q.projMatrix_mulVec_of_mem (mulVec_mem_of_commute_projMatrix hb hv)
  simpa only [← mulVec_mulVec, hB, Q.projMatrix_mulVec_of_mem hv] using
    congrArg (fun M => M *ᵥ v) h.eq

omit [DecidableEq m] in
/-- Commutation with every compressed Gram block is sufficient for
simultaneous extension. The proof descends a linear map through all
linear dependencies among the error images. -/
theorem exists_errorLift (hb : Commute B Q.projMatrix)
    (hg : ∀ E ∈ D, ∀ F ∈ D, Commute B (Q.projMatrix * (Eᴴ * F) * Q.projMatrix)) :
    ∃ C, ErrorLift Q D B C := by
  classical
  have aux (v : m → ℂ) (hv : v ∈ Q.errorSpan D) :
      ∃ w ∈ Q.errorSpan D, ∀ E ∈ D, Q.projMatrix *ᵥ (Eᴴ *ᵥ w) =
        B *ᵥ (Q.projMatrix *ᵥ (Eᴴ *ᵥ v)) := by
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨F, hf, u, hu, rfl⟩ := hm
      refine ⟨_, mem_errorSpan hf (mulVec_mem_of_commute_projMatrix hb hu), fun E he => ?_⟩
      simpa only [← mulVec_mulVec] using (commute_on_compression hb (hg E he F hf) hu).symm
    | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ => by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨u, hu, he⟩ := h₁
      obtain ⟨w, hw, hf⟩ := h₂
      exact ⟨u + w, Submodule.add_mem _ hu hw, fun E hE => by
        simp only [mulVec_add, he E hE, hf E hE]⟩
    | smul c _ _ ih =>
      obtain ⟨u, hu, he⟩ := ih
      exact ⟨c • u, Submodule.smul_mem _ _ hu, fun E hE => by
        simp only [mulVec_smul, he E hE]⟩
  choose f hf h using fun v => aux _ ((Q.errorSpan D).projMatrix_mulVec_mem v)
  have he (v : m → ℂ) (E : Matrix m n ℂ) (hE : E ∈ D) :
      Q.projMatrix *ᵥ (Eᴴ *ᵥ f v) = B *ᵥ (Q.projMatrix *ᵥ (Eᴴ *ᵥ v)) :=
    (h v E hE).trans (by rw [pull_errorSpan hE])
  let L : (m → ℂ) →ₗ[ℂ] (m → ℂ) := {
    toFun := f
    map_add' := fun v w => errorSpan_ext (hf _) (Submodule.add_mem _ (hf v) (hf w))
      fun E hE => by simp only [mulVec_add, he _ E hE]
    map_smul' := fun c v => errorSpan_ext (hf _) (Submodule.smul_mem _ c (hf v))
      fun E hE => by simp only [mulVec_smul, he _ E hE, RingHom.id_apply] }
  exact ⟨L.toMatrix', fun v => by rw [LinearMap.toMatrix'_mulVec]; exact hf _,
    fun E hE v => by rw [LinearMap.toMatrix'_mulVec]; exact he v E hE⟩

omit [DecidableEq m] in
/-- The lift applies the initial operator directly to the codeword. -/
theorem ErrorLift.apply (h : ErrorLift Q D B C) (hb : Commute B Q.projMatrix)
    (hg : ∀ E ∈ D, ∀ F ∈ D, Commute B (Q.projMatrix * (Eᴴ * F) * Q.projMatrix))
    {F : Matrix m n ℂ} (hf : F ∈ D) {u : n → ℂ} (hu : u ∈ Q) :
    C *ᵥ (F *ᵥ u) = F *ᵥ (B *ᵥ u) := by
  refine errorSpan_ext (h.mem _) (mem_errorSpan hf
    (mulVec_mem_of_commute_projMatrix hb hu)) fun E he => ?_
  rw [h.pull E he]
  simpa only [← mulVec_mulVec] using commute_on_compression hb (hg E he F hf) hu

/-- Intertwining after compression is tested by all pairs of original errors. -/
theorem ErrorLift.commute (h : ErrorLift Q D B C) (hb : Commute B Q.projMatrix)
    (hg : ∀ E ∈ D, ∀ F ∈ D, Commute B (Q.projMatrix * (Eᴴ * F) * Q.projMatrix))
    (hh : ∀ E ∈ D, ∀ F ∈ D, Commute B (Q.projMatrix * (Eᴴ * H * F) * Q.projMatrix)) :
    Commute C ((Q.errorSpan D).projMatrix * H * (Q.errorSpan D).projMatrix) := by
  let N := Q.errorSpan D
  have hfix (v : m → ℂ) : C *ᵥ (N.projMatrix *ᵥ v) = C *ᵥ v := by
    refine errorSpan_ext (h.mem _) (h.mem _) fun E he => ?_
    rw [h.pull E he, h.pull E he, pull_errorSpan he]
  have aux (v : m → ℂ) (hv : v ∈ N) :
      C *ᵥ (N.projMatrix *ᵥ (H *ᵥ v)) = N.projMatrix *ᵥ (H *ᵥ (C *ᵥ v)) := by
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨F, hf, u, hu, rfl⟩ := hm
      refine errorSpan_ext (h.mem _) (N.projMatrix_mulVec_mem _) fun E he => ?_
      rw [h.pull E he, pull_errorSpan he, pull_errorSpan he, h.apply hb hg hf hu]
      simpa only [← mulVec_mulVec] using commute_on_compression hb (hh E he F hf) hu
    | zero => simp only [mulVec_zero]
    | add _ _ _ _ hx hy => simp only [mulVec_add, hx, hy]
    | smul _ _ _ hx => simp only [mulVec_smul, hx]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  simp only [mulVecLin_apply, ← mulVec_mulVec]
  rw [aux _ (N.projMatrix_mulVec_mem v), hfix, Submodule.projMatrix_mulVec_of_mem _ (h.mem v)]

/-- **Logical dimension through arbitrary error images.**
Only commutation of pulled-back blocks is required. Degenerate errors,
overlapping images and non-isometric maps are allowed. -/
theorem LogicalDimensionGE.errorSpan {K : ℕ} {L : Set (Matrix n n ℂ)} (h : Q.LogicalDimensionGE L K)
    {T : Set (Matrix m m ℂ)} (h1 : 1 ∈ T)
    (hc : ∀ H ∈ T, ∀ E ∈ D, ∀ F ∈ D, ∀ B ∈ L,
      Commute B (Q.projMatrix * (Eᴴ * H * F) * Q.projMatrix)) :
    (Q.errorSpan D).LogicalDimensionGE
      {C | ∀ H ∈ T, Commute C ((Q.errorSpan D).projMatrix * H * (Q.errorSpan D).projMatrix)} K := by
  refine ⟨fun C hC => ?_, ?_⟩
  · simpa only [Matrix.mul_one, Submodule.projMatrix_mul_self] using hC 1 h1
  intro V hv hn hi
  obtain ⟨v, hV, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hh : ∃ E ∈ D, Q.projMatrix *ᵥ (Eᴴ *ᵥ v) ≠ 0 := by
    by_contra! hh
    exact hne (errorSpan_ext (hv hV) (Submodule.zero_mem _) fun E he => by
      rw [hh E he, mulVec_zero, mulVec_zero])
  obtain ⟨E, he, hh⟩ := hh
  let R := Q.projMatrix * Eᴴ
  let U := V.map R.mulVecLin
  have hu : U ≤ Q := by
    rintro _ ⟨u, _, rfl⟩
    rw [mulVecLin_apply, show R = _ from rfl, ← mulVec_mulVec]
    exact Q.projMatrix_mulVec_mem _
  have hnu : U ≠ ⊥ := by
    intro hz
    have hm : R *ᵥ v ∈ U := ⟨v, hV, rfl⟩
    rw [hz, Submodule.mem_bot] at hm
    exact hh ((mulVec_mulVec _ _ _).trans hm)
  refine (h.dim U hu hnu ?_).trans (Submodule.finrank_map_le _ _)
  rintro B hb _ ⟨u, hu, rfl⟩
  have hg : ∀ F ∈ D, ∀ G ∈ D, Commute B (Q.projMatrix * (Fᴴ * G) * Q.projMatrix) :=
    fun F hf G hG => by simpa only [Matrix.mul_one] using hc 1 h1 F hf G hG B hb
  obtain ⟨C, hC⟩ := exists_errorLift (h.commute B hb) hg
  have hmem : C *ᵥ u ∈ V := hi C (fun H hH =>
    hC.commute (h.commute B hb) hg (fun F hf G hG => hc H hH F hf G hG B hb)) u hu
  refine ⟨_, hmem, ?_⟩
  simp only [mulVecLin_apply, R, ← mulVec_mulVec, hC.pull E he]

end QCode
