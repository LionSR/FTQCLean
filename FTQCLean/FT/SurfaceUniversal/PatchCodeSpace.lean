/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.RealPrep
import FTQCLean.FT.SurfaceUniversal.RealSurgery
import FTQCLean.FT.SurfaceUniversal.Cnot

/-!
# Operators on patches and the code space

Two general facts about the register of patches, used by every gadget of the library.

* `sum_vecNormSq_cut`, `cut_onPatch`: a register vector is cut along the words of the other
  patches into vectors of one patch, on which an operator of that patch acts;
  `sum_vecNormSq_onPatch`: a family complete on one patch is complete on the register.
* `zph_xSynProj_shift_synProj_mem`, `memoryStepXZ_op_mem`, `MergeRecords.step_op_mem`,
  `PrepRecords.step_op_mem`: the perfect last readouts and the corrections of consistent decoders
  leave every state of two patches in their code space, so the operators of the merge-and-split,
  of the noisy memory and of the reset preserve the code space.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Sections 17.3.2 to 17.3.5.
-/

open Finset Matrix PatchRegister

namespace FrameDem

variable {P Q O : Type*} [Fintype P] [Fintype Q] [Fintype O] [DecidableEq Q]
  {A : Matrix Q P F2} {T : ℕ}

/-- **Every record ending in a syndrome is the record of a fault history**: the flips of the
noisy rounds and a data error `e` before the perfect readout, with `A e` the last round. -/
theorem exists_detect_eq (r : Fin (T + 2) → Q → F2) {e : P → F2}
    (he : A *ᵥ e = r (Fin.last (T + 1))) :
    ∃ f : Fault P Q T → F2,
      detMat A T *ᵥ f = detect T r ∧ A *ᵥ final f = r (Fin.last (T + 1)) := by
  classical
  let f : Fault P Q T → F2 :=
    Sum.elim (fun jq => if jq.1 = Fin.last (T + 1) then e jq.2 else 0)
      (fun jc => r jc.1.castSucc jc.2)
  have hdata (j : Fin (T + 2)) : data f j = if j = Fin.last (T + 1) then e else 0 := by
    funext q
    by_cases hj : j = Fin.last (T + 1) <;> simp [data, f, hj]
  have hfinal : final f = e := by
    simp [final, hdata]
  refine ⟨f, ?_, by rw [hfinal, he]⟩
  rw [← detect_record]
  congr 1
  funext i c
  by_cases hi : i = Fin.last (T + 1)
  · subst hi
    simp [record, acc_last, hfinal, he, flipE]
  · have hlt : i.val < T + 1 := by
      have h1 := i.isLt
      have h2 : i.val ≠ T + 1 := fun h => hi (Fin.ext h)
      omega
    have hacc : acc f i = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j ≠ Fin.last (T + 1) := by
        rintro rfl
        exact hi (le_antisymm (Fin.le_last i) (Finset.mem_filter.1 hj).2)
      simp [hdata, hj']
    simp [record, hacc, flipE, hlt, flip, f]

/-- Two fault histories with the same detectors have the same final syndrome. -/
theorem mulVec_final_eq_of_detMat {f g : Fault P Q T → F2}
    (h : detMat A T *ᵥ g = detMat A T *ᵥ f) : A *ᵥ final g = A *ᵥ final f := by
  funext c
  rw [syndrome_final, syndrome_final, h]

/-- **A consistent decoder reproduces the perfect readout**: on a record whose last round is a
syndrome of `A`, the frame of the decoder's estimate has that syndrome. -/
theorem mulVec_final_decode {Lo : Matrix O P F2} {dec : Decoder (problem A Lo T)}
    (hdec : dec.IsConsistent) (r : Fin (T + 2) → Q → F2) {e : P → F2}
    (he : A *ᵥ e = r (Fin.last (T + 1))) :
    A *ᵥ final (dec.decode (detect T r)) = r (Fin.last (T + 1)) := by
  obtain ⟨f, hf, hfin⟩ := exists_detect_eq r he
  rw [← hfin, ← hf]
  exact mulVec_final_eq_of_detMat (hdec f)

end FrameDem

namespace PatchRegister

variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {i j : Fin n}

/-- **A two-patch operator preserving the two-patch code preserves the register code** when it
acts on two distinct patches. -/
theorem lift_mulVec_mem {S1 : StabCode α} (hij : i ≠ j)
    {A : Matrix (α ⊕ α → F2) (α ⊕ α → F2) ℂ}
    (hA : ∀ ψ ∈ (StabCode.sumBlock S1 S1).codeSpace, A *ᵥ ψ ∈ (StabCode.sumBlock S1 S1).codeSpace)
    {Ψ : Reg n α → ℂ} (hΨ : Ψ ∈ regCode n S1) : lift i j A *ᵥ Ψ ∈ regCode n S1 :=
  (liftStep (Ω := Unit) S1 hij ⟨fun _ => A, fun _ => A, fun _ => True, fun _ => True,
    fun _ h _ => absurd trivial h, fun _ => hA⟩).maps () Ψ hΨ

end PatchRegister

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Time
  LatticeSurgery.Seam.Time.Detector

section Cut

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Summed over the words of the other patches, the squared norms of the cuts of a register
vector at the patch `k` add up to its squared norm. -/
theorem sum_vecNormSq_cut (k : Fin n) (Ψ : Reg n α → ℂ) :
    ∑ z : {z : Reg n α // getP k z = 0}, vecNormSq (fun y => Ψ (setP k z.val y)) =
      vecNormSq Ψ := by
  let e : {z : Reg n α // getP k z = 0} × (α → F2) ≃ Reg n α :=
    { toFun := fun p => setP k p.1.val p.2
      invFun := fun X => (⟨setP k X 0, getP_setP X 0⟩, getP k X)
      left_inv := fun p => Prod.ext (Subtype.ext
          (show setP k (setP k p.1.val p.2) 0 = p.1.val by
            rw [setP_setP]
            exact (congrArg (setP k p.1.val) p.1.property.symm).trans (setP_getP k _)))
        (getP_setP _ _)
      right_inv := fun X => by simp only [setP_setP, setP_getP] }
  simp only [vecNormSq]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Cutting a register vector at the patch `k` commutes with an operator on that patch. -/
theorem cut_onPatch (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) (Ψ : Reg n α → ℂ)
    (z : Reg n α) :
    (fun y => (onPatch k B *ᵥ Ψ) (setP k z y)) = B *ᵥ fun y => Ψ (setP k z y) := by
  funext y
  rw [onPatch_mulVec, getP_setP]
  simp only [setP_setP, Matrix.mulVec, dotProduct]

/-- The squared norm of a product state of the register is the product of the squared norms of
its factors. -/
theorem vecNormSq_prod (f : Fin n → (α → F2) → ℂ) :
    vecNormSq (fun X : Reg n α => ∏ l, f l (getP l X)) = ∏ l, vecNormSq (f l) := by
  apply Complex.ofReal_injective
  rw [vecNormSq_eq_dotProduct, PatchRegister.star_prod_dotProduct_prod, Complex.ofReal_prod]
  exact prod_congr rfl fun l _ => (vecNormSq_eq_dotProduct _).symm

/-- A product of code states of the patches is a code state of the register. -/
theorem prod_mem_regCode {S1 : StabCode α} (f : Fin n → (α → F2) → ℂ)
    (hf : ∀ l, f l ∈ S1.codeSpace) :
    (fun X : Reg n α => ∏ l, f l (getP l X)) ∈ regCode n S1 :=
  fun k g hg => PatchRegister.onPatch_mulVec_prod k _ (StabCode.mem_codeSpace.mp (hf k) g hg)

/-- **A family complete on one patch is complete on the register.** If the operators `B r` are
a complete Kraus family on one patch, their copies on the patch `k` of a register are a complete
Kraus family on the register. -/
theorem sum_vecNormSq_onPatch {R : Type} [Fintype R] (k : Fin n)
    (B : R → Matrix (α → F2) (α → F2) ℂ) (hB : ∀ φ, ∑ r, vecNormSq (B r *ᵥ φ) = vecNormSq φ)
    (Ψ : Reg n α → ℂ) : ∑ r, vecNormSq (onPatch k (B r) *ᵥ Ψ) = vecNormSq Ψ := by
  simp_rw [← sum_vecNormSq_cut k, cut_onPatch]
  rw [Finset.sum_comm]
  simp_rw [hB]

/-- **A norm-preserving operator on one patch preserves the norm on the register.** -/
theorem vecNormSq_onPatch_mulVec (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ)
    (hB : ∀ φ, vecNormSq (B *ᵥ φ) = vecNormSq φ) (Ψ : Reg n α → ℂ) :
    vecNormSq (onPatch k B *ᵥ Ψ) = vecNormSq Ψ := by
  simpa using sum_vecNormSq_onPatch k (fun _ : Unit => B) (by simpa using hB) Ψ

/-- An operator that multiplies every code state of a patch by `c` multiplies every code state of
the register by `c`. -/
theorem onPatch_mulVec_eq_smul {S1 : StabCode α} (k : Fin n)
    {B : Matrix (α → F2) (α → F2) ℂ} {c : ℂ} (hB : ∀ φ ∈ S1.codeSpace, B *ᵥ φ = c • φ)
    {Ψ : Reg n α → ℂ} (hΨ : Ψ ∈ regCode n S1) : onPatch k B *ᵥ Ψ = c • Ψ := by
  funext X
  have h := congrFun ((cut_onPatch k B Ψ X).trans (hB _ (patch_mem hΨ k X))) (getP k X)
  simpa only [setP_getP, Pi.smul_apply] using h

/-- An operator on one patch that preserves its code space preserves the code space of the
register. -/
theorem onPatch_mulVec_mem {S1 : StabCode α} (k : Fin n) {B : Matrix (α → F2) (α → F2) ℂ}
    (hB : ∀ φ ∈ S1.codeSpace, B *ᵥ φ ∈ S1.codeSpace) {Ψ : Reg n α → ℂ} (hΨ : Ψ ∈ regCode n S1) :
    onPatch k B *ᵥ Ψ ∈ regCode n S1 := by
  intro l g hg
  by_cases hl : l = k
  · subst hl
    funext X
    have h := congrFun ((cut_onPatch l (Pauli.toMatrix g) (onPatch l B *ᵥ Ψ) X).trans
      (congrArg (Pauli.toMatrix g *ᵥ ·) (cut_onPatch l B Ψ X))) (getP l X)
    have h' := congrFun (cut_onPatch l B Ψ X) (getP l X)
    rw [StabCode.mem_codeSpace.mp (hB _ (patch_mem hΨ l X)) g hg, ← h'] at h
    simpa only [setP_getP] using h
  · rw [onPatch_left (Ne.symm hl)]
    exact lift_mulVec_mem (Ne.symm hl) (fun ψ hψ => SurfaceUniversal.onL_mem hB hψ) hΨ l g hg

end Cut

/-! ### Perfect last readouts end in the code space -/

section CodeSpace

open ZFrame
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign)

variable {m T : ℕ}

/-- A product of the `X` checks of the two patches has no inherited syndrome. -/
theorem oldWord_mergePatchHX_transpose (g : SurfaceMergeXCheck m → F2) :
    Early.oldWord ((mergePatchHX m)ᵀ *ᵥ g) = 0 := by
  obtain ⟨h1, h2⟩ := (exists_mergePatchHX_iff _).1 ⟨g, rfl⟩
  rw [Early.oldWord_blocks, (SurfaceUniversal.mem_dual_iff_hgpHZ _).1 ((surfaceCode m).orth h1),
    (SurfaceUniversal.mem_dual_iff_hgpHZ _).1 ((surfaceCode m).orth h2)]
  funext j
  rcases j with j | j <;> rfl

/-- The projection onto an `X` syndrome keeps a state on the words without inherited
syndrome. -/
theorem xSynProj_mulVec_eq_zero {u : Early.Word m → ℂ}
    (hu : ∀ x, Early.oldWord x ≠ 0 → u x = 0) (r : SurfaceMergeXCheck m → F2) {x : Early.Word m}
    (hx : Early.oldWord x ≠ 0) : (xSynProj r *ᵥ u) x = 0 := by
  rw [xSynProj, xMeas, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply]
  refine (smul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ => ?_))
  rw [Matrix.smul_mulVec, Pi.smul_apply, shift_apply, hu, smul_zero]
  have h0 := oldWord_mergePatchHX_transpose (m := m) g
  simp only [Early.oldWord] at h0 hx ⊢
  rwa [Matrix.mulVec_add, h0, add_zero]

/-- A `Z` stabilizer of the two patches fixes every state on the words without inherited
syndrome. -/
theorem zph_mulVec_of_oldWord {z : Early.Word m} (h1 : z ∘ Sum.inl ∈ (surfaceCode m).C_Z)
    (h2 : z ∘ Sum.inr ∈ (surfaceCode m).C_Z) {φ : Early.Word m → ℂ}
    (hφ : ∀ x, Early.oldWord x ≠ 0 → φ x = 0) : zph z *ᵥ φ = φ := by
  funext x
  rw [zph_eq, Matrix.mulVec_diagonal]
  by_cases hx : Early.oldWord x = 0
  · have hb := Early.oldWord_blocks x
    rw [hx] at hb
    have hL : x ∘ Sum.inl ∈ (surfaceCode m).C_Z.dual :=
      (SurfaceUniversal.mem_dual_iff_hgpHZ _).2 (by simpa using (congrArg (· ∘ Sum.inl) hb).symm)
    have hR : x ∘ Sum.inr ∈ (surfaceCode m).C_Z.dual :=
      (SurfaceUniversal.mem_dual_iff_hgpHZ _).2 (by simpa using (congrArg (· ∘ Sum.inr) hb).symm)
    have h0 : z ⬝ᵥ x = 0 := by
      have e : z ⬝ᵥ x = (z ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := by
        simp [dotProduct, Fintype.sum_sum_type]
      rw [e, LinearCode.mem_dual.mp hL _ h1, LinearCode.mem_dual.mp hR _ h2, add_zero]
    rw [h0]
    simp [bitSign]
  · rw [hφ x hx, mul_zero]

/-- The projection onto an inherited syndrome that no word has vanishes. -/
theorem synProj_eq_zero {w : Early.OldWord m} (h : ¬ ∃ a, Early.oldWord a = w) :
    synProj w = 0 := by
  rw [synProj, ← diagonal_zero]
  congr 1
  funext x
  rw [ite_eq_right_iff]
  exact fun hx => absurd ⟨x, hx⟩ h

/-- The projection onto an `X` outcome that is not a syndrome vanishes. -/
theorem xSynProj_eq_zero {wx : SurfaceMergeXCheck m → F2}
    (h : ¬ ∃ b, mergePatchHX m *ᵥ b = wx) : xSynProj wx = 0 := by
  obtain ⟨g₀, h0, h1⟩ := exists_of_not_syndrome (mergePatchHX m) (w := wx)
    fun ⟨a, ha⟩ => h ⟨a, ha.symm⟩
  have e := CodeGrowth.shift_row_mul_xMeas (mergePatchHX m) wx g₀
  rw [h0, h1] at e
  have hs : bitSign (1 : F2) = -1 := by simp [bitSign, show (1 : F2).val = 1 from rfl]
  have h1' : shift (0 : Patches m → F2) = 1 := by simp [shift]
  rw [h1', Matrix.one_mul, hs, neg_one_smul] at e
  have h2 : (2 : ℂ) • xMeas (mergePatchHX m) wx = 0 := by
    rw [two_smul]
    nth_rewrite 1 [e]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **Perfect readouts with corrections of the read syndromes end in the code space.** For any
state `v`: the projection onto the inherited syndrome `w`, an `X` correction `a` with syndrome
`w` (when `w` is a syndrome), the projection onto the `X` syndrome `wx` and a `Z` correction `b`
with syndrome `wx` (when `wx` is a syndrome) give a code state of the two patches. -/
theorem zph_xSynProj_shift_synProj_mem (v : Early.Word m → ℂ) {a : Early.Word m}
    {w : Early.OldWord m} (ha : (∃ e, Early.oldWord e = w) → Early.oldWord a = w)
    {b : Early.Word m} {wx : SurfaceMergeXCheck m → F2}
    (hb : (∃ e, mergePatchHX m *ᵥ e = wx) → mergePatchHX m *ᵥ b = wx) :
    zph b *ᵥ (xSynProj wx *ᵥ (shift a *ᵥ (synProj w *ᵥ v))) ∈ (incoming m).codeSpace := by
  by_cases hw : ∃ e, Early.oldWord e = w
  swap
  · rw [synProj_eq_zero hw, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  by_cases hwx : ∃ e, mergePatchHX m *ᵥ e = wx
  swap
  · rw [xSynProj_eq_zero hwx, Matrix.zero_mulVec, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  have ha' := ha hw
  have hb' := hb hwx
  set u := shift a *ᵥ (synProj w *ᵥ v)
  have hu : ∀ x, Early.oldWord x ≠ 0 → u x = 0 := by
    intro x hx
    have hne : Early.oldWord (x + a) ≠ w := by
      intro hxa
      apply hx
      simp only [Early.oldWord] at hxa ha' ⊢
      rwa [Matrix.mulVec_add, ha', add_eq_right] at hxa
    simp only [u]
    rw [shift_apply, synProj, Matrix.mulVec_diagonal]
    simp [hne]
  have hφ : ∀ x, Early.oldWord x ≠ 0 → (zph b *ᵥ (xSynProj wx *ᵥ u)) x = 0 := by
    intro x hx
    rw [zph_eq, Matrix.mulVec_diagonal, xSynProj_mulVec_eq_zero hu wx hx, mul_zero]
  rw [StabCode.mem_codeSpace]
  intro P hP
  obtain ⟨g₁, h₁, g₂, h₂, rfl⟩ := StabCode.mem_sumBlock.1 hP
  have h1 := CSSCode.mem_toStabCode.1 h₁
  have h2 := CSSCode.mem_toStabCode.1 h₂
  have hph : (GenPauli.tensor (g₁, g₂)).phase = 0 := by
    rw [GenPauli.tensor_phase, h1.2.2, h2.2.2, add_zero]
  obtain ⟨g, hg⟩ := (exists_mergePatchHX_iff (GenPauli.tensor (g₁, g₂)).x).2
    ⟨by simpa using h1.1, by simpa using h2.1⟩
  rw [SurfaceDual.toMatrix_eq_ofX_mul_ofZ _ hph, ← Matrix.mulVec_mulVec]
  change shift _ *ᵥ (zph _ *ᵥ _) = _
  rw [zph_mulVec_of_oldWord (by simpa using h1.2.1) (by simpa using h2.2.1) hφ, ← hg,
    shift_zph_mulVec, Matrix.mulVec_mulVec (M := shift _), xSynProj, CodeGrowth.shift_row_mul_xMeas,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hb', sign_sq, one_smul]

/-- **The frame correction of a consistent decoder has the measured syndrome**, when it is a
syndrome. -/
theorem oldWord_frameCorrection {dec : Decoder (outProblem m T)} (hdec : dec.IsConsistent)
    (o : Tape m T) {w : Early.OldWord m} (hw : ∃ a, Early.oldWord a = w) :
    Early.oldWord (frameCorrection dec o w) = w := by
  classical
  obtain ⟨a, ha⟩ := hw
  have hlast : frameRecord o w (Fin.last (T + 1)) = w := by simp [frameRecord]
  obtain ⟨f, hf, hfin⟩ := FrameDem.exists_detect_eq (A := capH m) (frameRecord o w) (e := a)
    (by rw [capH_mulVec, ha, hlast])
  let x : Slot m T → F2 := Function.extend (frameEmb m T) f 0
  have hx : x ∘ frameEmb m T = f := funext fun s => (frameEmb m T).injective.extend_apply _ _ s
  have h := hdec x
  rw [outProblem_H_mulVec, outProblem_H_mulVec, hx] at h
  rw [frameCorrection, frameDetect, ← hf, ← final_comp_frameEmb, ← capH_mulVec,
    FrameDem.mulVec_final_eq_of_detMat h, hfin, hlast]

/-- **The `Z` correction of a consistent decoder has the measured `X` syndrome**, when it is a
syndrome. -/
theorem mergePatchHX_zCorrection {decZ : Decoder (splitProblem m T)}
    (hdecZ : decZ.IsConsistent) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    {wx : SurfaceMergeXCheck m → F2} (hwx : ∃ b, mergePatchHX m *ᵥ b = wx) :
    mergePatchHX m *ᵥ zCorrection decZ xo wx = wx := by
  obtain ⟨b, hb⟩ := hwx
  have hlast : zRecord xo wx (Fin.last (T + 1)) = wx := by simp [zRecord]
  rw [zCorrection, mergePatchHX_splitResidual, zDetect,
    FrameDem.mulVec_final_decode hdecZ _ (e := Sum.elim b 0), hlast]
  rw [mergeHX_mulVec, hlast]
  simp [hb]

/-- The `X` correction of the memory decoder has the measured syndrome, when it is a
syndrome. -/
theorem oldWord_final_memRecord {dec : Decoder (memProblem m T)} (hdec : dec.IsConsistent)
    (o : Fin (T + 1) → Early.OldWord m) {w : Early.OldWord m} (hw : ∃ a, Early.oldWord a = w) :
    Early.oldWord (FrameDem.final (dec.decode (FrameDem.detect T (memRecord o w)))) = w := by
  obtain ⟨a, ha⟩ := hw
  have hlast : memRecord o w (Fin.last (T + 1)) = w := by simp [memRecord]
  rw [← capH_mulVec, FrameDem.mulVec_final_decode hdec _ (e := a), hlast]
  rw [capH_mulVec, ha, hlast]

/-- The `Z` correction of the memory decoder has the measured `X` syndrome, when it is a
syndrome. -/
theorem mergePatchHX_final_zDetect {decZ : Decoder (memZProblem m T)}
    (hdecZ : decZ.IsConsistent) (xo : Fin (T + 1) → SurfaceMergeXCheck m → F2)
    {wx : SurfaceMergeXCheck m → F2} (hwx : ∃ b, mergePatchHX m *ᵥ b = wx) :
    mergePatchHX m *ᵥ FrameDem.final (decZ.decode (zDetect xo wx)) = wx := by
  obtain ⟨b, hb⟩ := hwx
  have hlast : zRecord xo wx (Fin.last (T + 1)) = wx := by simp [zRecord]
  rw [zDetect, FrameDem.mulVec_final_decode hdecZ _ (e := b), hlast]
  rw [hb, hlast]

variable {Ω : Type*}

/-- **The merge-and-split ends in the code space**: with a consistent `X`-frame decoder, every
operator of the merge-and-split maps every state of the two patches to a code state. -/
theorem mergeSplitStep_op_mem (alg : Selection) {dec : Decoder (outProblem m T)}
    (hdec : dec.IsConsistent) (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (ψ : Early.Word m → ℂ) :
    (mergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).op ω *ᵥ ψ ∈
      (incoming m).codeSpace := by
  change (zFrameKraus decZ (xo ω) (wx ω) * (frameKraus dec (o ω) (w ω) * _)) *ᵥ ψ ∈ _
  rw [zFrameKraus, frameKraus]
  simp only [← Matrix.mulVec_mulVec]
  exact zph_xSynProj_shift_synProj_mem _ (oldWord_frameCorrection hdec _)
    (mergePatchHX_zCorrection hZ _)

/-- **The rough merge-and-split ends in the code space**, with a consistent `X`-frame
decoder. -/
theorem roughMergeSplitStep_op_mem (alg : Selection) {dec : Decoder (outProblem m T)}
    (hdec : dec.IsConsistent) (decZ : Decoder (splitProblem m T)) (hZ : decZ.IsConsistent)
    (loc : Ω → Finset (Slot m T)) (zloc : Ω → Finset (SplitSlot m T)) (o : Ω → Tape m T)
    (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2) (t : Ω → Fin m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (ψ : Early.Word m → ℂ) :
    (roughMergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).op ω *ᵥ ψ ∈
      (incoming m).codeSpace := by
  change (SurfaceDual.dual m * (mergeSplitStep alg dec decZ hZ loc zloc o xo t w wx).op ω *
    SurfaceDual.dual m) *ᵥ ψ ∈ _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact SurfaceDual.dual_mem_codeSpace (mergeSplitStep_op_mem alg hdec decZ hZ loc zloc o xo t w
    wx ω _)

/-- **Noisy memory ends in the code space**: with consistent decoders, every operator of a
memory step maps every state of the two patches to a code state. -/
theorem memoryStepXZ_op_mem {dec : Decoder (memProblem m T)} (hdec : dec.IsConsistent)
    {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2) (ω : Ω)
    (ψ : Early.Word m → ℂ) :
    (memoryStepXZ dec decZ loc zloc o xo w wx).op ω *ᵥ ψ ∈ (incoming m).codeSpace := by
  change (zMemKraus decZ (xo ω) (wx ω) * (memKraus dec (o ω) (w ω) * _)) *ᵥ ψ ∈ _
  rw [zMemKraus, memKraus]
  simp only [← Matrix.mulVec_mulVec]
  exact zph_xSynProj_shift_synProj_mem _ (oldWord_final_memRecord hdec _)
    (mergePatchHX_final_zDetect hdecZ _)

/-- The prepared patch is a code state, whatever the faults, with consistent decoders. -/
theorem prepZero_mem {dec : Decoder (memProblem m T)} (hdec : dec.IsConsistent)
    {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) :
    prepZero dec decZ loc zloc o xo w wx r ω ∈ (surfaceCode m).toStabCode.codeSpace :=
  (SurfaceUniversal.mem_sumBlock_iff.1
    (memoryStepXZ_op_mem hdec hdecZ loc zloc o xo w wx ω _)).1 (r ω)

/-- A one-patch operator whose outputs are multiples of a code state preserves the code space
of the two patches. -/
theorem onL_vecMulVec_mem {χ : (SurfaceQubit m → F2) → ℂ}
    (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace) (y : SurfaceQubit m → F2)
    (M : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ) {ψ : Early.Word m → ℂ}
    (hψ : ψ ∈ (incoming m).codeSpace) :
    PatchRegister.onL (vecMulVec χ (Pi.single y 1) * M) *ᵥ ψ ∈ (incoming m).codeSpace :=
  SurfaceUniversal.onL_mem (fun φ _ => by
    rw [← Matrix.mulVec_mulVec, SurfaceUniversal.vecMulVec_single_mulVec]
    exact Submodule.smul_mem _ _ hχ) hψ

/-- **A reset to `|0̄⟩` preserves the code space** of the two patches, with consistent decoders
of the preparation. -/
theorem prepZeroStep_op_mem (rdec : Decoder (SurfaceUniversal.readProblem m))
    (hrdec : rdec.IsConsistent)
    {dec : Decoder (memProblem m T)} (hdec : dec.IsConsistent)
    {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (rloc : Ω → Finset (SurfaceQubit m)) (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) {ψ : Early.Word m → ℂ}
    (hψ : ψ ∈ (incoming m).codeSpace) :
    (prepZeroStep rdec hrdec dec hdecZ rloc y loc zloc o xo w wx r).op ω *ᵥ ψ ∈
      (incoming m).codeSpace :=
  onL_vecMulVec_mem (prepZero_mem hdec hdecZ loc zloc o xo w wx r ω) _ _ hψ

/-- **A reset to `|+̄⟩` preserves the code space** of the two patches, with consistent decoders
of the preparation. -/
theorem prepPlusStep_op_mem (rdec : Decoder (SurfaceUniversal.readProblem m))
    (hrdec : rdec.IsConsistent)
    {dec : Decoder (memProblem m T)} (hdec : dec.IsConsistent)
    {decZ : Decoder (memZProblem m T)} (hdecZ : decZ.IsConsistent)
    (rloc : Ω → Finset (SurfaceQubit m)) (y : Ω → SurfaceQubit m → F2)
    (loc : Ω → Finset (MemSlot m T)) (zloc : Ω → Finset (MemZSlot m T))
    (o : Ω → Fin (T + 1) → Early.OldWord m) (xo : Ω → Fin (T + 1) → SurfaceMergeXCheck m → F2)
    (w : Ω → Early.OldWord m) (wx : Ω → SurfaceMergeXCheck m → F2)
    (r : Ω → SurfaceQubit m → F2) (ω : Ω) {ψ : Early.Word m → ℂ}
    (hψ : ψ ∈ (incoming m).codeSpace) :
    (prepPlusStep rdec hrdec dec hdecZ rloc y loc zloc o xo w wx r).op ω *ᵥ ψ ∈
      (incoming m).codeSpace :=
  onL_vecMulVec_mem (SurfaceUniversal.hadT_mem (prepZero_mem hdec hdecZ loc zloc o xo w wx r ω))
    _ _ hψ

/-- Every operator of the merge-and-split of the library maps every state of the two patches
to a code state. -/
theorem MergeRecords.step_op_mem {d : ℕ} (R : MergeRecords d) (rough : Bool) (alg : Selection)
    (θ : Finset (MergeSlot d) × R.Rec) (ψ : Early.Word (d - 1) → ℂ) :
    (R.step rough alg).op θ *ᵥ ψ ∈ (incoming (d - 1)).codeSpace := by
  cases rough
  · exact mergeSplitStep_op_mem alg (DistProblem.isMinWeight_minWeightDecoder _).1 _
      (splitProblem_minWeight_consistent _ _) _ _ _ _ _ _ _ θ ψ
  · exact roughMergeSplitStep_op_mem alg (DistProblem.isMinWeight_minWeightDecoder _).1 _
      (splitProblem_minWeight_consistent _ _) _ _ _ _ _ _ _ θ ψ

/-- Every operator of the reset of the library preserves the code space of the two patches. -/
theorem PrepRecords.step_op_mem {d : ℕ} (R : PrepRecords d) (plus : Bool)
    (θ : Finset (PrepSlot d) × R.Rec) {ψ : Early.Word (d - 1) → ℂ}
    (hψ : ψ ∈ (incoming (d - 1)).codeSpace) :
    (R.step plus).op θ *ᵥ ψ ∈ (incoming (d - 1)).codeSpace := by
  cases plus
  · exact prepZeroStep_op_mem _ (readProblem_minWeight_consistent _)
      (DistProblem.isMinWeight_minWeightDecoder _).1
      (DistProblem.isMinWeight_minWeightDecoder _).1 _ _ _ _ _ _ _ _ _ θ hψ
  · exact prepPlusStep_op_mem _ (readProblem_minWeight_consistent _)
      (DistProblem.isMinWeight_minWeightDecoder _).1
      (DistProblem.isMinWeight_minWeightDecoder _).1 _ _ _ _ _ _ _ _ _ θ hψ

/-- **The gadget of a patch gadget preserves the register code** if the operators of its step
preserve the code space of the two patches. -/
theorem PatchGadget.toGadget_op_mulVec_mem {n m : ℕ} {p β : ℝ} {W : Type} [Fintype W]
    (g : PatchGadget n m p β) (enc : (W → ℂ) →ₗ[ℂ] (SurfReg n m → ℂ)) (K : F2 → Matrix W W ℂ)
    (hmem : ∀ φ, enc φ ∈ surfRegCode n m)
    (hact : ∀ θ, ¬ g.bad θ → ∃ c : ℂ, ∀ φ : W → ℂ,
      g.pair.lift.ideal θ *ᵥ enc φ = c • enc (K (g.bit θ.2) *ᵥ φ))
    (hop : ∀ θ, ∀ ψ ∈ (incoming m).codeSpace, g.pair.step.op θ *ᵥ ψ ∈ (incoming m).codeSpace)
    (F : Finset g.Slot) (r : g.Rec) {Ψ : SurfReg n m → ℂ} (hΨ : Ψ ∈ surfRegCode n m) :
    (g.toGadget enc K hmem hact).op F r *ᵥ Ψ ∈ surfRegCode n m := by
  change (((Real.sqrt g.mass : ℝ) : ℂ)⁻¹ •
    PatchRegister.lift g.pair.i g.pair.j (g.pair.step.op (F, r))) *ᵥ Ψ ∈ _
  rw [Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (PatchRegister.lift_mulVec_mem g.pair.ne (hop _) hΨ)

end CodeSpace

end SurfaceComputation
