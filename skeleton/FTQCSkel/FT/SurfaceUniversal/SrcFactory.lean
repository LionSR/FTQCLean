/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.SurfaceUniversal.SrcLeaf
import FTQCSkel.FT.SurfaceUniversal.SrcProg15
import FTQCSkel.FT.SurfaceUniversal.SrcProg7

/-!
# The factories of `|T⟩` and `|Y⟩`, and the library they complete

Protocol 17.7 (Section 17.3.5): raw states grown to the full patch (`leafSource`) feed rounds
of distillation, each round run by the gadgets of the library on its own patches. This file
assembles the factories and the library.

* `CliffLib`: the part of a `Library` that does not need sources (the records of the
  merge-and-split and of the reset, the selection rule, the conditions on the constants);
  `CliffLib.gadget` runs every Clifford instruction, with weight `uniformBound c Δ p d`.
* `zph_xSynProj_shift_synProj_mem`, `MergeRecords.step_op_mem`, `PrepRecords.step_op_mem`: the
  perfect last readouts and the corrections of consistent decoders leave every state of two
  patches in their code space, so the gadgets preserve the register code (`gadget_maps`).
* `roundT`, `roundY`: the physical rounds of the logical 15-to-1 and 7-to-1 rounds.
* `yFactory k`, `tFactory k`: the factories of level `k`; a node of level `k + 1` takes its
  inputs from factories of level `k` (the `|Y⟩` inputs of the 15-to-1 round from the `|Y⟩`
  factory). Both have weight `factoryBound 30 3 3 ε₀ δ k` with `ε₀ = injWeight 0 p` and
  `δ = (|prog₁₅| + |prog₇|) · uniformBound c Δ p d`: a node fails when a candidate has a failed
  round or three bad inputs out of at most thirty, or every candidate has a failed round or a
  bad input.
* `SrcFactory.sources`, `SrcFactory.library`: the Hadamard from a one-patch Hadamard gadget
  (the remaining hypothesis), the resets to `|T⟩` and `|Y⟩` from the factories of level `r`.

The distance is `d = K + 2` (growth starts from the distance-2 patch).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7, eq. (17.13)).
-/

open Finset Matrix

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
  have e := shift_row_mul_xMeas' (mergePatchHX m) wx g₀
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
    shift_zph_mulVec, Matrix.mulVec_mulVec (M := shift _), xSynProj, shift_row_mul_xMeas',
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

/-- **The library without sources** at distance `d`: the selection rule, complete records of
the merge-and-split and of the reset, and the conditions on the constants. -/
structure CliffLib (d : ℕ) (c : ℝ) (Δ : ℕ) (p : ℝ) where
  /-- The rule selecting the outcome of a merge from its tape. -/
  alg : Selection
  /-- The records of the merge-and-split. -/
  merge : MergeRecords d
  /-- The mass of the merge-and-split. -/
  mergeMass : ℝ
  /-- The mass of the merge-and-split is positive. -/
  mergeMass_pos : 0 < mergeMass
  /-- The records of the merge-and-split are complete. -/
  merge_complete : merge.IsComplete mergeMass
  /-- The records of the reset. -/
  prep : PrepRecords d
  /-- The mass of the reset. -/
  prepMass : ℝ
  /-- The mass of the reset is positive. -/
  prepMass_pos : 0 < prepMass
  /-- The records of the reset are complete. -/
  prep_complete : prep.IsComplete prepMass
  /-- The distance is positive. -/
  hd : 1 ≤ d
  /-- The degree bound of the decoding problems. -/
  hΔ : 10 ≤ Δ
  /-- The constant of the uniform bound. -/
  hc : 36 ≤ c
  /-- The strength of the noise is nonnegative. -/
  hp : 0 ≤ p
  /-- The noise is below the threshold of the cluster bound. -/
  hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1

/-- A library without sources exists for every selection rule. -/
theorem nonempty_cliffLib {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (alg : Selection) (hd : 1 ≤ d)
    (hΔ : 10 ≤ Δ) (hc : 36 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Nonempty (CliffLib d c Δ p) := by
  obtain ⟨M, mm, hmm, hM⟩ := MergeRecords.exists_isComplete d
  obtain ⟨Q, qm, hqm, hQ⟩ := PrepRecords.exists_isComplete d
  exact ⟨⟨alg, M, mm, hmm, hM, Q, qm, hqm, hQ, hd, hΔ, hc, hp, hr⟩⟩

namespace CliffLib

variable {d : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ}

/-- The uniform bound is nonnegative. -/
theorem uniformBound_nonneg (C : CliffLib d c Δ p) : 0 ≤ uniformBound c Δ p d := by
  have hc0 : (0 : ℝ) ≤ c := by linarith [C.hc]
  unfold uniformBound
  exact clusterBound_nonneg (by positivity) C.hr

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The gadget of a Clifford instruction**: as in `Library.gadgetOf`, without sources. -/
noncomputable def gadget (C : CliffLib d c Δ p) :
    ∀ I : LInstr κ, I.IsCliff → Gadget (regEnc (d - 1)) I.kraus p (uniformBound c Δ p d)
  | .skip, _ => Gadget.trivial (by simp [LInstr.kraus]) C.uniformBound_nonneg
  | .had _, h => False.elim h
  | .mzz x y, _ =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mzz_self h) C.uniformBound_nonneg
    else MergeRecords.mzzGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x y h
  | .mxx x y, _ =>
    if h : x = y then Gadget.trivial (LInstr.kraus_mxx_self h) C.uniformBound_nonneg
    else MergeRecords.mxxGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x y h
  | .mz x, _ => MergeRecords.mzGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x
  | .mx x, _ => MergeRecords.mxGadget C.mergeMass_pos C.merge_complete C.hd C.hΔ C.hc C.hp C.hr
      C.alg x
  | .prep x .zero, _ => PrepRecords.prepZeroGadget C.prepMass_pos C.prep_complete C.hd C.hΔ C.hc
      C.hp C.hr x
  | .prep x .plus, _ => PrepRecords.prepPlusGadget C.prepMass_pos C.prep_complete C.hd C.hΔ C.hc
      C.hp C.hr x
  | .prep _ .magicT, h => False.elim h
  | .prep _ .stateY, h => False.elim h

/-- **The gadgets of the library preserve the code space of the register**: every one ends
with perfect readouts and the corrections of consistent decoders. -/
theorem gadget_maps (C : CliffLib d c Δ p) (I : LInstr κ) (hI : I.IsCliff)
    (F : Finset (C.gadget I hI).Slot)
    (r : (C.gadget I hI).Rec) (Ψ : SurfReg (nPatch κ) (d - 1) → ℂ)
    (hΨ : Ψ ∈ surfRegCode (nPatch κ) (d - 1)) :
    (C.gadget I hI).op F r *ᵥ Ψ ∈ surfRegCode (nPatch κ) (d - 1) := by
  have hM (rough : Bool) θ ψ (_ : ψ ∈ (incoming (d - 1)).codeSpace) :=
    C.merge.step_op_mem rough C.alg θ ψ
  have hP (plus : Bool) θ ψ (hψ : ψ ∈ (incoming (d - 1)).codeSpace) :=
    C.prep.step_op_mem plus θ hψ
  revert F r Ψ
  cases I with
  | skip =>
    intro F r Ψ hΨ
    rwa [show (C.gadget .skip hI).op F r = 1 from rfl, Matrix.one_mulVec]
  | had x => exact hI.elim
  | mzz x y =>
    rw [gadget]
    by_cases h : x = y
    · rw [dite_eq_left h]
      intro F r Ψ hΨ
      rwa [show (Gadget.trivial (LInstr.kraus_mzz_self h) C.uniformBound_nonneg).op F r = 1
        from rfl, Matrix.one_mulVec]
    · rw [dite_eq_right h]
      intro F r Ψ hΨ
      exact PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM false) F r hΨ
  | mxx x y =>
    rw [gadget]
    by_cases h : x = y
    · rw [dite_eq_left h]
      intro F r Ψ hΨ
      rwa [show (Gadget.trivial (LInstr.kraus_mxx_self h) C.uniformBound_nonneg).op F r = 1
        from rfl, Matrix.one_mulVec]
    · rw [dite_eq_right h]
      intro F r Ψ hΨ
      exact PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM true) F r hΨ
  | mz x =>
    rw [gadget]
    exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM false) F r hΨ
  | mx x =>
    rw [gadget]
    exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hM true) F r hΨ
  | prep x s =>
    cases s with
    | zero =>
      rw [gadget]
      exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hP false) F r hΨ
    | plus =>
      rw [gadget]
      exact fun F r Ψ hΨ => PatchGadget.toGadget_op_mulVec_mem _ _ _ _ _ (hP true) F r hΨ
    | magicT => exact hI.elim
    | stateY => exact hI.elim

/-- The readout bound of a patch is at most the uniform bound. -/
theorem readout_le (C : CliffLib d c Δ p) :
    clusterBound (Fintype.card (SurfaceQubit (d - 1))) 6 (d - 1 + 1) p ≤
      uniformBound c Δ p d := by
  have hS : (Fintype.card (SurfaceQubit (d - 1)) : ℝ) ≤ c * (d : ℝ) ^ 3 := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := C.hd; omega⟩
    rw [card_surfaceQubit, Nat.add_sub_cancel]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (k + 1 : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ 36 * ((k : ℝ) + 1) ^ 3 := by
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))]
    exact h2.trans (mul_le_mul_of_nonneg_right C.hc (by positivity))
  exact clusterBound_mono (Nat.cast_nonneg _) hS (by norm_num) (by linarith [C.hΔ]) C.hd
    (by omega) C.hr

/-- The noise is below the threshold of the readout. -/
theorem hr6 (C : CliffLib d c Δ p) : 2 * Real.exp 1 * 6 * Real.sqrt p < 1 := by
  have hΔ : (6 : ℝ) ≤ Δ := by exact_mod_cast (show 6 ≤ Δ by linarith [C.hΔ])
  exact lt_of_le_of_lt (by gcongr) C.hr

end CliffLib

/-- A round with a larger failure weight. -/
def RoundMap.weaken {m : ℕ} {J : Type} [Fintype J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
    {p δ δ' : ℝ} (R : RoundMap m J vin vout p δ) (h : δ ≤ δ') : RoundMap m J vin vout p δ' where
  Slot := R.Slot
  Rec := R.Rec
  out := R.out
  accept := R.accept
  complete := R.complete
  mem := R.mem
  fails := R.fails
  witnessed := R.witnessed.mono subset_rfl (fun _ hω => hω) h
  good := R.good
  reject := R.reject

/-- **One step of the factory recursion with at most thirty inputs** is bounded by the next
level of `factoryBound 30 3 3`. -/
theorem node_step_le {n : ℕ} (hn : n ≤ 30) {ε₀ δ : ℝ} (hε : 0 ≤ ε₀) (hδ : 0 ≤ δ) (k : ℕ) :
    3 * (δ + (n.choose 3 : ℕ) * factoryBound 30 3 3 ε₀ δ k ^ 3) +
        (δ + n * factoryBound 30 3 3 ε₀ δ k) ^ 3 ≤ factoryBound 30 3 3 ε₀ δ (k + 1) := by
  have hu := factoryBound_nonneg (n := 30) (t := 3) (K := 3) hε hδ k
  have h1 : ((n.choose 3 : ℕ) : ℝ) ≤ ((Nat.choose 30 3 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 3 hn
  have h2 : (n : ℝ) ≤ ((30 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [factoryBound]
  push_cast at h1 h2 ⊢
  gcongr

/-- The leaf weight is nonnegative. -/
theorem injWeight_zero_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ SurfaceDelivery.injWeight 0 p := by
  unfold SurfaceDelivery.injWeight
  positivity

namespace SrcFactory

variable (R15 : LogicalRound In15 vin15 PrepState.magicT.vec)
  (R7 : LogicalRound (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec)

/-- The weight of a round from the weight `U` of one gadget: `(|prog₁₅| + |prog₇|) U`. -/
noncomputable def δR (U : ℝ) : ℝ := (R15.prog.length + R7.prog.length) * U

/-- The level-`k` weight of the factories: `factoryBound 30 3 3 ε₀ (δR U) k`. -/
noncomputable def F (ε₀ U : ℝ) (k : ℕ) : ℝ := factoryBound 30 3 3 ε₀ (δR R15 R7 U) k

variable {K : ℕ} {c : ℝ} {Δ : ℕ} {p : ℝ} (C : CliffLib (K + 2) c Δ p)
  (hr20 : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4)

/-- The uniform bound of the library at distance `K + 2`. -/
noncomputable abbrev U : ℝ := uniformBound c Δ p (K + 2)

theorem δR_nonneg (C : CliffLib (K + 2) c Δ p) : 0 ≤ δR R15 R7 (uniformBound c Δ p (K + 2)) :=
  mul_nonneg (by positivity) C.uniformBound_nonneg

theorem F_nonneg (C : CliffLib (K + 2) c Δ p) (k : ℕ) :
    0 ≤ F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k :=
  factoryBound_nonneg (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k

/-- **The physical 15-to-1 round**, run by the gadgets of the library. -/
noncomputable def roundT : RoundMap (K + 1) In15 vin15 PrepState.magicT.vec p
    (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R15.toRoundMap (m := K + 1) (fun t => C.gadget _ (R15.cliff t))
    (fun t => C.gadget_maps _ (R15.cliff t)) C.uniformBound_nonneg).weaken
    (mul_le_mul_of_nonneg_right (by simp) C.uniformBound_nonneg)

/-- **The physical 7-to-1 round**, run by the gadgets of the library. -/
noncomputable def roundY :
    RoundMap (K + 1) (Fin 7) (fun _ => PrepState.stateY.vec) PrepState.stateY.vec p
      (δR R15 R7 (uniformBound c Δ p (K + 2))) :=
  (R7.toRoundMap (m := K + 1) (fun t => C.gadget _ (R7.cliff t))
    (fun t => C.gadget_maps _ (R7.cliff t)) C.uniformBound_nonneg).weaken
    (mul_le_mul_of_nonneg_right (by simp) C.uniformBound_nonneg)

/-- The leaf of the factory of the state `s`: the grown raw state. -/
noncomputable def leaf (s : PrepState) :
    PatchSource (K + 1) s.vec p (SurfaceDelivery.injWeight 0 p) :=
  leafSource K s.vec s.vecNormSq_vec _ _
    (Classical.choose_spec (Classical.choose_spec (exists_rect_magic_eq (K + 1) s.vec))) C.hp hr20

/-- **The factory of `|Y⟩` of level `k`.** -/
noncomputable def yFactory : (k : ℕ) → PatchSource (K + 1) PrepState.stateY.vec p
    (F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k)
  | 0 => (leaf C hr20 .stateY).weaken (le_of_eq (by simp [F, factoryBound]))
  | k + 1 => ((roundY R15 R7 C).node (fun _ _ => yFactory k) C.hp (δR_nonneg R15 R7 C)
      (F_nonneg R15 R7 C k)).weaken
      (node_step_le (by simp) (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k)

/-- **The factory of `|T⟩` of level `k`**: its nodes take fifteen inputs from the factory of
`|T⟩` and fifteen from the factory of `|Y⟩` of the level below. -/
noncomputable def tFactory : (k : ℕ) → PatchSource (K + 1) PrepState.magicT.vec p
    (F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) k)
  | 0 => (leaf C hr20 .magicT).weaken (le_of_eq (by simp [F, factoryBound]))
  | k + 1 => ((roundT R15 R7 C).node
      (fun _ j => match j with
        | .inl _ => tFactory k
        | .inr _ => yFactory R15 R7 C hr20 k) C.hp (δR_nonneg R15 R7 C)
      (F_nonneg R15 R7 C k)).weaken
      (node_step_le (by simp) (injWeight_zero_nonneg C.hp) (δR_nonneg R15 R7 C) k)

/-- The failure weight of the library: `cH + 1` uniform bounds (the Hadamard, the readout of a
reset) and the factory of level `r`. -/
noncomputable def weight (cH ε₀ U : ℝ) (r : ℕ) : ℝ := (cH + 1) * U + F R15 R7 ε₀ U r

include C in
/-- The weights of the sources are at most the weight of the library. -/
theorem weight_ge {cH : ℝ} (hcH : 0 ≤ cH) (r : ℕ) :
    cH * uniformBound c Δ p (K + 2) ≤
      weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r ∧
      clusterBound (Fintype.card (SurfaceQubit (K + 1))) 6 (K + 1 + 1) p +
          F R15 R7 (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ≤
        weight R15 R7 cH (SurfaceDelivery.injWeight 0 p) (uniformBound c Δ p (K + 2)) r ∧
      uniformBound c Δ p (K + 2) ≤
        weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r := by
  have hU := C.uniformBound_nonneg
  have hF := F_nonneg R15 R7 C r
  have hR : clusterBound (Fintype.card (SurfaceQubit (K + 1))) 6 (K + 1 + 1) p ≤
      uniformBound c Δ p (K + 2) := C.readout_le
  unfold weight
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

variable {cH : ℝ} (H : PatchHad (K + 1) p (cH * uniformBound c Δ p (K + 2)))

/-- **The sources**: the Hadamard from the one-patch Hadamard gadget `H`, the resets to `|T⟩`
and `|Y⟩` from the factories of level `r`. -/
noncomputable def sources (hcH : 0 ≤ cH) (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Sources κ (K + 2) p
      (weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r) where
  had x := (H.toGadget x).weaken (weight_ge R15 R7 C hcH r).1
  magicT x := ((tFactory R15 R7 C hr20 r).toGadget .magicT x C.hp C.hr6).weaken
    (weight_ge R15 R7 C hcH r).2.1
  stateY x := ((yFactory R15 R7 C hr20 r).toGadget .stateY x C.hp C.hr6).weaken
    (weight_ge R15 R7 C hcH r).2.1

/-- **The library with its sources constructed**, except the Hadamard gadget `H`. -/
noncomputable def library (hcH : 0 ≤ cH) (r : ℕ) {κ : Type} [Fintype κ] [DecidableEq κ] :
    Library κ (K + 2) c Δ p
      (weight R15 R7 cH (SurfaceDelivery.injWeight 0 p)
        (uniformBound c Δ p (K + 2)) r) where
  alg := C.alg
  merge := C.merge
  mergeMass := C.mergeMass
  mergeMass_pos := C.mergeMass_pos
  merge_complete := C.merge_complete
  prep := C.prep
  prepMass := C.prepMass
  prepMass_pos := C.prepMass_pos
  prep_complete := C.prep_complete
  sources := sources R15 R7 C hr20 H hcH r
  hd := C.hd
  hΔ := C.hΔ
  hc := C.hc
  hp := C.hp
  hr := C.hr
  hβ := (weight_ge R15 R7 C hcH r).2.2

end SrcFactory

end SurfaceComputation
