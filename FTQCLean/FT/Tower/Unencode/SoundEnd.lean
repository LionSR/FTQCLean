/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.FrameReduction

/-!
# The blocks at the end of an encoded circuit

The frame covariance of one level of encoding (`Gadgets.hframe_of_isFT`) speaks about the
decoded record only: the effective frame of a block is controlled when the next location on its
qubit has a good truncated exRec. A block that is never used again, an output block of the
encoded circuit, has no next location. Before it is unencoded (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5, the decoding of
an output block), its effective frame must still decode to the logical frame of the error of the
unencoded circuit. This file proves that, under the hypotheses of the frame covariance, for every
unmeasured qubit whose last location has a good truncated exRec.

The extended rectangle of the last location `L` on the qubit `q` contains the trailing error
correction of the block of `q` (it is part of the rectangle of `L`), and no later exRec contains
it, since no later location acts on `q`; so the faults of the leading error corrections, the gate
fragment and this trailing error correction number at most `t` (`Gadgets.count_le_final`, the
analogue of `Gadgets.count_le` for a trailing error correction with no next location). The gate
fragment leaves the blocks within that many errors of a logical frame whose logical frame is the
error of `C` before `L` carried by the operation of `L` (`Gadgets.exists_mid_of_good`, the two
cases of `Gadgets.corrU_eq_zero`), and ECRP and ECCP carry it through the trailing error
correction.

## Main statements

* `FTQCLean.Tower.Gadgets.count_le_final`: the fault count of a good truncated exRec with its
  final trailing error correction.
* `FTQCLean.Tower.Gadgets.exists_decodes_effAfter_end`: at the end of `compile C`, the effective
  frame of the block of an unmeasured qubit whose locations have good truncated exRecs decodes,
  within `t` errors, to a logical frame whose logical coordinates are the error `lam` of `C` on
  that qubit.
* `FTQCLean.Tower.Gadgets.lam_order_eq_outFrame`: that error is the final error of `C` with the
  input error `vIn` and the faults `faults₀` of the frame covariance.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

/-! ### The fault count with a final trailing error correction -/

section Count

variable {G : Gadgets} {Out : Type} {C : Circ Out}
  (F₁ : G.EncLoc C → Symp (G.EncQ C) F2) {Φ : Finset (G.EncLoc C)}

open Classical in
/-- **The fault count of a good truncated exRec with a final trailing error correction**
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5 and §9; Gottesman, Procedure 14.1): if the
truncated exRec of `L` has at most `t` faults and no later location acts on the qubit of its
`j`-th output block, the faults of its leading error corrections, its gate fragment and the
trailing error correction of that block number at most `t`. -/
theorem count_le_final {t : ℕ} (hΦ : ∀ x ∉ Φ, F₁ x = 0) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (j : Fin (C.frag.op L).kind.outArity)
    (hlast : ∀ L', ecQ L j ∈ (C.frag.op L').support → L' = L ∨ L' ∈ C.frag.pre L) :
    ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
      cnt F₁ (G.ecOn C L (ecQ L j)) ≤ t := by
  obtain ⟨B, hB⟩ := C.frag.order_eq_pre L
  have hnd : (C.frag.pre L ++ L :: B).Nodup := hB ▸ C.frag.nodup
  have hLB : L ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hAB : ∀ x ∈ C.frag.pre L, x ∉ B := fun x hx hxB =>
    (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_cons_of_mem _ hxB) rfl
  have hD : #(Φ ∩ (G.exRec C L \ (_root_.FT.truncBad (G.exRec C) t B Φ).biUnion (G.exRec C)))
      ≤ t := by
    have h : L ∉ _root_.FT.truncBad (G.exRec C) t (L :: B) Φ := by
      have := hL
      change L ∉ _root_.FT.truncBad _ _ C.frag.order Φ at this
      rwa [hB, FT.mem_truncBad_append (C.frag.not_mem_pre L)] at this
    rw [FT.mem_truncBad_cons] at h
    push Not at h
    have := h.1 rfl
    omega
  set S₁ := univ.biUnion fun i => (G.lead C L ((C.frag.op L).qubit i)).filter (F₁ · ≠ 0)
  set S₂ := (gateSet (G := G) L).filter (F₁ · ≠ 0)
  set S₃ := (G.ecOn C L (ecQ L j)).filter (F₁ · ≠ 0)
  have h₁ : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) = #S₁ := by
    rw [card_biUnion]
    · rfl
    intro i _ i' _ hii'
    refine disjoint_left.2 fun x hx hx' => hii' ?_
    obtain ⟨L₀, -, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    obtain ⟨L₀', -, hx'⟩ := mem_lead.1 (mem_filter.1 hx').1
    exact (C.frag.op L).qubit.injective (block_eq_of_mem_ecOn hx hx').2
  have hfst₁ : ∀ x ∈ S₁, x.1 ∈ C.frag.pre L := by
    intro x hx
    obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
    rw [fst_of_mem_ecOn hx]
    exact (C.frag.prev_eq_some hL₀).1
  have hS₂ : ∀ x ∈ S₂, x.1 = L ∧ ¬x.2.isRight := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
    exact ⟨rfl, by simp⟩
  have hd₁₂ : Disjoint S₁ S₂ := disjoint_left.2 fun x hx hx' =>
    C.frag.not_mem_pre L ((hS₂ x hx').1 ▸ hfst₁ x hx)
  have hd₁₃ : Disjoint S₁ S₃ := disjoint_left.2 fun x hx hx' =>
    C.frag.not_mem_pre L (fst_of_mem_ecOn (mem_filter.1 hx').1 ▸ hfst₁ x hx)
  have hd₂₃ : Disjoint S₂ S₃ := disjoint_left.2 fun x hx hx' =>
    (hS₂ x hx).2 (isRight_of_mem_ecOn (mem_filter.1 hx').1)
  have hsub : S₁ ∪ S₂ ∪ S₃ ⊆
      Φ ∩ (G.exRec C L \ (_root_.FT.truncBad (G.exRec C) t B Φ).biUnion (G.exRec C)) := by
    intro x hx
    have hF : F₁ x ≠ 0 := by
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx; exact (mem_filter.1 hx).2
        · exact (mem_filter.1 hx).2
      · exact (mem_filter.1 hx).2
    refine mem_inter.2 ⟨by_contra fun h => hF (hΦ x h), mem_sdiff.2 ⟨?_, fun hm => ?_⟩⟩
    · rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
          exact mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, (mem_filter.1 hx).1⟩)
        · obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_filter.1 hx).1
          exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      · obtain ⟨p, -, rfl⟩ := mem_ecOn.1 (mem_filter.1 hx).1
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · obtain ⟨L', hL', hx'⟩ := mem_biUnion.1 hm
      have hL'B : L' ∈ B := List.mem_toFinset.1 (_root_.FT.truncBad_subset _ _ _ _ hL')
      have hLL' : L ≠ L' := fun h => hLB (h ▸ hL'B)
      rcases mem_union.1 hx' with hx' | hx'
      · obtain ⟨r, -, rfl⟩ := mem_image.1 hx'
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · exact hAB _ (hfst₁ _ hx) hL'B
          · exact hLL' (hS₂ _ hx).1.symm
        · exact hLL' (fst_of_mem_ecOn (mem_filter.1 hx).1).symm
      · obtain ⟨i', -, hx'⟩ := mem_biUnion.1 hx'
        obtain ⟨L₀', hL₀', hx'⟩ := mem_lead.1 hx'
        have hq' : (C.frag.op L').qubit i' ∈ (C.frag.op L').support :=
          mem_map_of_mem _ (mem_univ _)
        rcases mem_union.1 hx with hx | hx
        · rcases mem_union.1 hx with hx | hx
          · obtain ⟨i, -, hx⟩ := mem_biUnion.1 hx
            obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 (mem_filter.1 hx).1
            obtain ⟨rfl, hqq⟩ := block_eq_of_mem_ecOn hx hx'
            rw [← hqq] at hL₀' hq'
            exact hLL' (C.frag.prev_inj (mem_map_of_mem _ (mem_univ _)) hq' hL₀ hL₀')
          · exact (hS₂ x hx).2 (isRight_of_mem_ecOn hx')
        · obtain ⟨-, hqq⟩ := block_eq_of_mem_ecOn (mem_filter.1 hx).1 hx'
          rw [← hqq] at hq'
          rcases hlast L' hq' with h | h
          · exact hLL' h.symm
          · exact hAB _ h hL'B
  calc ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) +
        cnt F₁ (G.ecOn C L (ecQ L j))
      = #(S₁ ∪ S₂ ∪ S₃) := by
        rw [h₁, card_union_of_disjoint (disjoint_union_left.2 ⟨hd₁₃, hd₂₃⟩),
          card_union_of_disjoint hd₁₂]
        rfl
    _ ≤ t := (card_le_card hsub).trans hD

end Count

/-! ### The blocks at the end -/

section End

variable {G : Gadgets} {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
  {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
  {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
  {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
  {lx lz : Symp G.B F2 →ₗ[F2] F2} {Out : Type} {C : Circ Out}
  {F₁ : G.EncLoc C → Symp (G.EncQ C) F2} {Φ : Finset (G.EncLoc C)}

/-- Locations that do not act on `q` do not change the error `lam` on `q`. -/
theorem lam_append_of_notMem (Bad : Finset C.Loc) (v : Symp C.Q F2) (pre : List C.Loc)
    {q : C.Q} : ∀ (B : List C.Loc), (∀ L ∈ B, q ∉ (C.frag.op L).support) →
      lam V t lx lz F₁ Bad v (pre ++ B) (.inl q) = lam V t lx lz F₁ Bad v pre (.inl q) ∧
        lam V t lx lz F₁ Bad v (pre ++ B) (.inr q) = lam V t lx lz F₁ Bad v pre (.inr q)
  | [], _ => by simp
  | L :: B, hB => by
    have h := lam_append_of_notMem Bad v (pre ++ [L]) B fun L' hL' =>
      hB L' (List.mem_cons_of_mem _ hL')
    rw [List.append_assoc, List.singleton_append] at h
    rw [h.1, h.2, lam_append]
    have hq := hB L List.mem_cons_self
    have hact := Op.act_apply_of_notMem (C.frag.op L) hq (lam V t lx lz F₁ Bad v pre)
    have hpush := Op.push_apply_of_notMem (C.frag.op L)
      (corrU V t lx lz F₁ Bad L (lam V t lx lz F₁ Bad v pre)) hq
    refine ⟨?_, ?_⟩
    · rw [Pi.add_apply, hact.1]; exact (congrArg _ hpush.1).trans (add_zero _)
    · rw [Pi.add_apply, hact.2]; exact (congrArg _ hpush.2).trans (add_zero _)

/-- Rectangles of locations that do not act on `q` do not change the effective frame of the
block of `q`. -/
theorem effAfter_append_of_notMem (pre : List C.Loc) {q : C.Q} :
    ∀ (B : List C.Loc), (∀ L ∈ B, q ∉ (C.frag.op L).support) →
      effAfter F₁ (pre ++ B) q = effAfter F₁ pre q
  | [], _ => by simp
  | L :: B, hB => by
    have h := effAfter_append_of_notMem (pre ++ [L]) B fun L' hL' =>
      hB L' (List.mem_cons_of_mem _ hL')
    rw [List.append_assoc, List.singleton_append] at h
    rw [h, effAfter_append]
    have hq := hB L List.mem_cons_self
    exact Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hq (hi ▸ mem_map_of_mem _ (mem_univ i))

open Classical in
/-- **The gate fragment of a good rectangle** that is not a measurement leaves its blocks within
the faults of its leading error corrections and of its gate fragment of a logical frame whose
logical frame is the error of `C` before it carried by its operation (the two cases of the proof
of `Gadgets.corrU_eq_zero`). -/
theorem exists_mid_of_good (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) {L : C.Loc}
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
    (hm : ¬(C.frag.op L).kind.IsMeas)
    (hcnt : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) ≤ t) :
    ∃ m ∈ Symp.dual (blockHat _ V),
      (∀ i, Decodes V (∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L))
        (blockFrame (G.gateEff _ (effIn F₁ L) (gateFaults F₁ L)) i) (blockFrame m i)) ∧
      logFrame lx lz m = (Op.loc _).act (Symp.comap (C.frag.op L).qubit
        (lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
          (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) (preLoc L))) := by
  set Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ with hBad
  set v := vIn V lx lz T F₁ Bad
  have hgate := nFaults_gateFaults_le (F₁ := F₁) L
  by_cases hp : (C.frag.op L).kind.IsPrep
  · -- a preparation
    have hzero : ∀ i, lam V t lx lz F₁ Bad v (preLoc L) (.inl ((C.frag.op L).qubit i)) =
          v (.inl ((C.frag.op L).qubit i)) ∧
        lam V t lx lz F₁ Bad v (preLoc L) (.inr ((C.frag.op L).qubit i)) =
          v (.inr ((C.frag.op L).qubit i)) ∧
        effAfter F₁ (preLoc L) ((C.frag.op L).qubit i) = 0 := by
      intro i
      have hinv := (invariant (lx := lx) (lz := lz) hFT hF hΦ v (C.frag.order.idxOf L)
        ((C.frag.op L).qubit i)).1
      rw [← preLoc_eq_take] at hinv
      exact hinv ((hC _).prev_eq_none_of_isPrep hp (mem_map_of_mem _ (mem_univ i)))
    have heff : effIn F₁ L = 0 := by
      funext s
      rcases s with ⟨j, b⟩ | ⟨j, b⟩
      · change Symp.x (effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)) b = 0
        rw [(hzero j).2.2]; rfl
      · change Symp.z (effAfter F₁ (preLoc L) ((C.frag.op L).qubit j)) b = 0
        rw [(hzero j).2.2]; rfl
    have hcomap : Symp.comap (C.frag.op L).qubit (lam V t lx lz F₁ Bad v (preLoc L)) =
        uPrep V lx lz T F₁ L := by
      rw [← comap_vIn hC hp hL]
      funext s
      rcases s with j | j
      · exact (hzero j).1
      · exact (hzero j).2.1
    have hfa : (G.gate _).nFaults (gateFaults F₁ L) ≤ t := by omega
    obtain ⟨f, hf, hmf⟩ := PrepGadget.decodes_of_isPPP_of_isPCP (blockHat_le_dual hlog.iso)
      (hlog.T_ge _ hp) (hlog.T_le _ hp) (distGE_blockHat hd) (hFT.prep _ hp).1
      (hFT.prep _ hp).2 ⟨gateFaults F₁ L, adm_gateFaults hF L⟩ hfa
    rw [add_zero] at hmf
    have hex : ∃ m ∈ T _, Decodes (blockHat _ V) ((G.gate _).nFaults (gateFaults F₁ L))
        (G.gateEff _ 0 (gateFaults F₁ L)) m :=
      ⟨_, hmf, f, hf, by convert Submodule.zero_mem _; exact ZModModule.add_self _⟩
    have hmP : mPrep V T F₁ L ∈ T _ ∧ Decodes (blockHat _ V)
        ((G.gate _).nFaults (gateFaults F₁ L)) (G.gateEff _ 0 (gateFaults F₁ L))
        (mPrep V T F₁ L) := by
      unfold mPrep
      split_ifs
      exact hex.choose_spec
    have hu : (Op.loc _).act (uPrep V lx lz T F₁ L) = logFrame lx lz (mPrep V T F₁ L) := by
      have hex' := hlog.T_logical _ hp _ hmP.1
      unfold uPrep
      split_ifs
      exact hex'.choose_spec.2
    refine ⟨mPrep V T F₁ L, hlog.T_le _ hp hmP.1, fun i => ?_, ?_⟩
    · exact (decodes_blockFrame (heff ▸ hmP.2) i).mono (by omega)
    · rw [hcomap, hu]
  · -- a gate
    obtain ⟨m₀, hm₀d, hm₀, hm₀b, hlog₀⟩ := input_gather hFT hd hlog hF hΦ hC v hL hp
    have hrs : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) +
        (G.gate _).nFaults (gateFaults F₁ L) ≤ t := by omega
    have hmid := (hFT.gate _ hm hp).2.decodes (hFT.gate _ hm hp).1 hlog.iso hd
      (fun l hl j => mem_dual_blockHat.1 (hlog.w_dual _ hm hp l (mem_dual_blockHat.2 hl)) j)
      (fun j => mem_dual_blockHat.1 hm₀d j) hm₀b
      (φ := ⟨gateFaults F₁ L, adm_gateFaults hF L⟩) hrs
    refine ⟨w _ m₀, hlog.w_dual _ hm hp _ hm₀d, fun i => (hmid i).mono ?_, ?_⟩
    · change _ + (G.gate _).nFaults (gateFaults F₁ L) ≤ _
      omega
    · rw [hlog.w_logical _ hm hp _ hm₀d, hlog₀]

open Classical in
/-- **The block of the last location on a qubit**: if `L` is the last location acting on `q`,
is not a measurement, and has a good truncated exRec, then at the end of `compile C` the
effective frame of the block of `q` decodes, within the faults of the trailing error correction
of that block, to a logical frame whose logical coordinates are the error `lam` of `C` on `q`
(Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5 and §9). -/
theorem exists_decodes_effAfter_last (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : ∀ q, C.frag.QubitWF q) {q : C.Q} {L : C.Loc} (hqL : q ∈ (C.frag.op L).support)
    (hlast : ∀ L', q ∈ (C.frag.op L').support → L' = L ∨ L' ∈ C.frag.pre L)
    (hm : ¬(C.frag.op L).kind.IsMeas)
    (hL : L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ) :
    ∃ l ∈ Symp.dual V, Decodes V t (effAfter F₁ C.frag.order q) l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
        (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) C.frag.order
          (.inl q) = lx l ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
        (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) C.frag.order
          (.inr q) = lz l := by
  set Bad := _root_.FT.truncBad (G.exRec C) t C.frag.order Φ with hBad
  set v := vIn V lx lz T F₁ Bad
  set Λ := lam V t lx lz F₁ Bad v (preLoc L)
  obtain ⟨B, hB⟩ := C.frag.order_eq_pre L
  have hnd : (C.frag.pre L ++ L :: B).Nodup := hB ▸ C.frag.nodup
  have hLB : L ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  have hAB : ∀ x ∈ C.frag.pre L, x ∉ B := fun x hx hxB =>
    (List.nodup_append.1 hnd).2.2 _ hx _ (List.mem_cons_of_mem _ hxB) rfl
  have hBq : ∀ L' ∈ B, q ∉ (C.frag.op L').support := fun L' hL' hq' => by
    rcases hlast L' hq' with h | h
    · exact hLB (h ▸ hL')
    · exact hAB _ h hL'
  have hord : C.frag.order = (preLoc L ++ [L]) ++ B := by
    rw [hB, List.append_assoc, List.singleton_append]
  obtain ⟨i, -, hi⟩ := mem_map.1 hqL
  have hlt : i.val < (C.frag.op L).kind.outArity := by
    simp only [Kind.outArity, hm, ↓reduceIte]; exact i.isLt
  set j : Fin (C.frag.op L).kind.outArity := ⟨i, hlt⟩
  have hj : ecQ L j = q := (congrArg _ (Fin.ext rfl)).trans hi
  have hij : Fin.castLE (Kind.outArity_le_arity _) j = i := Fin.ext rfl
  -- the count
  have hcnt := count_le_final F₁ hΦ hL j (fun L' h => hlast L' (hj ▸ h))
  have hcnt' : ∑ i, cnt F₁ (G.lead C L ((C.frag.op L).qubit i)) + cnt F₁ (gateSet L) ≤ t := by
    omega
  obtain ⟨m, hmd, hmid, hlogm⟩ := exists_mid_of_good hFT hd hlog hF hΦ hC hL hm hcnt'
  -- the trailing error correction
  have hfa := nFaults_ecFaults_le (F₁ := F₁) L j
  have hdec := hFT.ec.decodes hlog.iso hd (mem_dual_blockHat.1 hmd i)
    (hij ▸ hmid (Fin.castLE (Kind.outArity_le_arity _) j))
    (φ := ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩)
    (le_trans (Nat.add_le_add_left hfa _) (by omega))
  have hE : effAfter F₁ C.frag.order q = effOut F₁ L i := by
    rw [hord, effAfter_append_of_notMem _ B hBq, effAfter_append, ← hi]
    exact (C.frag.op L).qubit.injective.extend_apply _ _ _
  have hout : effOut F₁ L i = G.ecGadget.out (blockFrame (G.gateEff _ (effIn F₁ L)
      (gateFaults F₁ L)) i) ⟨ecFaults F₁ L j, adm_ecFaults hF L j⟩ := by
    rw [← hij]; exact effOut_eq_ecGadget hF j
  -- the error of `C` on `q`
  have hcorr : corrU V t lx lz F₁ Bad L Λ = 0 := corrU_eq_zero hFT hd hlog hF hΦ hC hL
  have hlamq : lam V t lx lz F₁ Bad v C.frag.order (.inl q) =
        Symp.x ((C.frag.op L).act Λ) q ∧
      lam V t lx lz F₁ Bad v C.frag.order (.inr q) = Symp.z ((C.frag.op L).act Λ) q := by
    rw [hord]
    obtain ⟨h1, h2⟩ := lam_append_of_notMem (V := V) (t := t) (lx := lx) (lz := lz)
      (F₁ := F₁) Bad v (preLoc L ++ [L]) B hBq
    rw [h1, h2, lam_append]
    have hc : corr V t lx lz F₁ Bad L Λ = 0 := by
      change (C.frag.op L).push _ = 0
      rw [hcorr, Op.push_zero]
    rw [hc, add_zero]
    exact ⟨rfl, rfl⟩
  have hcomap := Op.comap_act_map (Op.loc (C.frag.op L).kind) (C.frag.op L).qubit Λ
  rw [← hcomap] at hlogm
  refine ⟨blockFrame m i, mem_dual_blockHat.1 hmd i, ?_, ?_, ?_⟩
  · rw [hE, hout]
    exact hdec.mono (hfa.trans (by omega))
  · rw [hlamq.1, ← hi]
    exact (congrFun (congrArg Symp.x hlogm) i).symm
  · rw [hlamq.2, ← hi]
    exact (congrFun (congrArg Symp.z hlogm) i).symm

/-- **A block that no location touches** keeps the input error and the trivial effective
frame. -/
theorem lam_effAfter_of_untouched (hFT : G.IsFT t V w T ideal)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (v : Symp C.Q F2) {q : C.Q} (hq : ∀ L, q ∉ (C.frag.op L).support) :
    lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v C.frag.order (.inl q) =
        v (.inl q) ∧
      lam V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) v C.frag.order
        (.inr q) = v (.inr q) ∧ effAfter F₁ C.frag.order q = 0 := by
  have hinv := (invariant (lx := lx) (lz := lz) hFT hF hΦ v C.frag.order.length q).1
  rw [List.take_length] at hinv
  refine hinv ?_
  unfold lastOn
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  exact fun L _ => by simpa using hq L

/-- The error `lam` after all the locations of `C` is the final error of `C` with the input error
`v` and the faults `faults₀`. -/
theorem lam_order_eq_outFrame (Bad : Finset C.Loc) (v : Symp C.Q F2) :
    lam V t lx lz F₁ Bad v C.frag.order =
      C.frag.outFrame v (faults₀ V t lx lz F₁ Bad v) := by
  have key : ∀ n, (C.frag.order.take n).foldl (errStep C.frag.op (faults₀ V t lx lz F₁ Bad v)) v =
      lam V t lx lz F₁ Bad v (C.frag.order.take n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      by_cases hn : n < C.frag.order.length
      · have htw := List.takeWhile_ne_getElem C.frag.nodup hn
        rw [take_succ_order hn, List.foldl_append, ih, lam_append, List.foldl_cons,
          List.foldl_nil, errStep, faults₀]
        exact congrArg (fun p => _ + corr V t lx lz F₁ Bad _ (lam V t lx lz F₁ Bad v p)) htw
      · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := C.frag.order)
          (by omega : C.frag.order.length ≤ n)]
  have := key C.frag.order.length
  rw [List.take_length] at this
  rw [Frag.outFrame_eq, this]

open Classical in
/-- **The blocks at the end of an encoded circuit** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5 and §9; Gottesman `1310.2984v3`, Section 6, the input of the decoding of
an output block). Under the hypotheses of the frame covariance (`Gadgets.hframe_of_isFT`), let
`q` be a qubit of `C` that no measurement acts on and whose locations have good truncated
exRecs. Then at the end of `compile C` the effective frame of the block of `q` decodes, within
`t` errors, to a logical frame whose logical coordinates are the final error of `C` on `q`, with
the `Z`-type input error `vIn` and the faults `faults₀` of the frame covariance. -/
theorem exists_decodes_effAfter_end (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz)
    (hF : ∀ x, Symp.support (F₁ x) ⊆ (G.encOp C x).support) (hΦ : ∀ x ∉ Φ, F₁ x = 0)
    (hC : C.frag.WellFormed) {q : C.Q}
    (hq : ∀ L, q ∈ (C.frag.op L).support → ¬(C.frag.op L).kind.IsMeas ∧
      L ∉ _root_.FT.truncBad (G.exRec C) t C.frag.order Φ) :
    ∃ l ∈ Symp.dual V, Decodes V t (effAfter F₁ C.frag.order q) l ∧
      Symp.x (C.frag.outFrame (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ))
        (faults₀ V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
          (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)))) q = lx l ∧
      Symp.z (C.frag.outFrame (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ))
        (faults₀ V t lx lz F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)
          (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)))) q = lz l := by
  have hCq := (Frag.wellFormed_iff _).1 hC
  rw [← lam_order_eq_outFrame]
  by_cases hex : ∃ L, q ∈ (C.frag.op L).support
  · -- the last location on `q`
    obtain ⟨L, hLmem, hLmax⟩ := (univ.filter fun L => q ∈ (C.frag.op L).support).exists_max_image
      (fun L => C.frag.order.idxOf L) (let ⟨L, hL⟩ := hex; ⟨L, mem_filter.2 ⟨mem_univ _, hL⟩⟩)
    have hqL := (mem_filter.1 hLmem).2
    have hlast : ∀ L', q ∈ (C.frag.op L').support → L' = L ∨ L' ∈ C.frag.pre L := by
      intro L' hL'
      by_cases he : L' = L
      · exact Or.inl he
      · refine Or.inr ?_
        have hle := hLmax L' (mem_filter.2 ⟨mem_univ _, hL'⟩)
        have hne : C.frag.order.idxOf L' ≠ C.frag.order.idxOf L := fun h =>
          he (List.idxOf_inj (C.frag.mem_order _) |>.1 h)
        change L' ∈ preLoc L
        rw [preLoc_eq_take, List.mem_take_iff_idxOf_lt (C.frag.mem_order _)]
        omega
    exact exists_decodes_effAfter_last hFT hd hlog hF hΦ hCq hqL hlast (hq L hqL).1 (hq L hqL).2
  · -- an untouched qubit
    push Not at hex
    obtain ⟨h1, h2, h3⟩ := lam_effAfter_of_untouched (V := V) (lx := lx) (lz := lz) hFT hF hΦ
      (vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ)) hex
    have hv : ∀ c : C.Q ⊕ C.Q, (c = .inl q ∨ c = .inr q) →
        vIn V lx lz T F₁ (_root_.FT.truncBad (G.exRec C) t C.frag.order Φ) c = 0 := by
      rintro c hc
      rw [vIn, Finset.sum_apply]
      refine Finset.sum_eq_zero fun L _ => ?_
      split_ifs
      · rcases hc with rfl | rfl
        · exact (Op.push_apply_of_notMem _ _ (hex L)).1
        · exact (Op.push_apply_of_notMem _ _ (hex L)).2
      · rfl
    refine ⟨0, (Symp.dual V).zero_mem, ?_, ?_, ?_⟩
    · rw [h3]; exact (decodes_self 0).mono (Nat.zero_le _)
    · rw [map_zero, ← hv _ (Or.inl rfl)]; exact h1
    · rw [map_zero, ← hv _ (Or.inr rfl)]; exact h2

end End

end Gadgets

end FTQCLean.Tower
