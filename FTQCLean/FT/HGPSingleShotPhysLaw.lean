/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysControllerOut
import FTQCLean.FT.Tower.PhysIdealTape
import FTQCLean.FT.HGPSingleShotTeleportPrep

/-!
# The controller and the engine of the physical circuit of the single-shot engine

For the physical circuit of one run of the single-shot engine on the hypergraph-product code
`hgp H H` (`SingleShotBlocks.Phys.Spec`, `FTQCLean.FT.Tower.PhysCircuit`), driven by the
classical controller `Spec.physOut`, this file reads the controller's output on every run as the
corrected output of the engine (`SingleShotCSS.teleOut`, `Spec.physOut_record_eq_teleOut`). The
engine's inputs are the noiseless Bell records and final points of the tape, and the error vectors
of the fault pattern. It also pushes the adversary's kernel on the cell faults to the engine's
choice of sector errors (`Spec.engKernel`), which reads the faults of the cells only. These are
steps of the bound of Gottesman `arXiv:1310.2984v3`, Theorem 1, on the composite circuit in which
the outputs of the faulted towers are the pairs (`Spec.tvDist_towerLawIn_le`,
`FTQCLean.FT.HGPSingleShotTowerLawIn`).

## Main definitions

* `Spec.engErr`: the engine's sector errors of a fault pattern without its injected flips.
* `Spec.engChoice`: the engine's choice of the adversary from its faults on the faulty cells.
* `Spec.engKernel`: the adversary's kernel pushed to the engine.
* `Spec.ctrl`: the controller's final read-outs at given points.
* `Spec.ctrlF`: the controller's frames after the gates and its final read-outs.

## Main statements

* `Spec.idealRec_record_zero`, `Spec.bellRecP_record_zero`: the record without faults has the
  facts that the controller uses, and its Bell records are those of the noiseless run.
* `Spec.physOut_record_eq_teleOut`: on every run, the controller's final read-out of a block
  live at the end is the engine's corrected output.
* `Spec.physFrame_record`: on every run, the controller's frame after a gate is the frame kept
  from the noiseless Bell records plus the engine's decoded Bell outcomes.
* `Spec.engErr_congr`, `Spec.engSample_eq`: the engine's sector errors read only the faults of
  the cells. The tower residuals therefore do not enter the engine's choice.
* `Spec.sum_kernel_map`, `Spec.sum_engKernel`: summing against the joint noise with the choice
  replaced by the engine's choice is summing against the pushed kernel, a probability kernel.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit SingleShotBlocks

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-! ### The record of the circuit without faults on all labels -/

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record of the circuit without faults, read on all labels**: on every label it is the
record of the run of the program on all labels, in the picture of its basis, with the tape
extended by `false` (a label outside the program reads `false` on both sides). -/
theorem ext_record_zero (ω : (E.circ rdo).L → Bool) (l : E.Lab) :
    CSSLine.ext ((E.circ rdo).record 0 ω) l = if E.basis l then
      (run (fun l => !E.basis l) E.prog 0 (CSSLine.ext ω) 0).r l
    else (run E.basis E.prog 0 (CSSLine.ext ω) 0).r l := by
  by_cases h : l ∈ E.labs
  · have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) l = (E.circ rdo).record 0 ω ⟨l, h⟩ := by
      simp [CSSLine.ext, h]
    exact e1.trans (E.record_circ_noFault rdo ω ⟨l, h⟩)
  · have hn : l ∉ E.prog.map Prod.fst := fun hl => h (List.mem_toFinset.2 hl)
    have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) l = false := by simp [CSSLine.ext, h]
    rw [e1, run_r_of_notMem _ _ _ _ _ hn, run_r_of_notMem _ _ _ _ _ hn]
    split_ifs <;> rfl

/-- **The two descriptions of the ideal Bell records agree**: the Bell records read by the
controller from the record of the circuit without faults (`Spec.bellRecP`) are the Bell records
of the run without faults (`Spec.physBellRec`) on the extended tape. -/
theorem bellRecP_record_zero (ω : (E.circ rdo).L → Bool) :
    E.bellRecP (CSSLine.ext ((E.circ rdo).record 0 ω)) = E.physBellRec (CSSLine.ext ω) := by
  funext k
  simp only [bellRecP, physBellRec]
  congr 1
  · funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_measTime_anc₁]
    rfl
  · funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_measTime_data]
    rfl

/-- **The two descriptions of the ideal final records agree**: the final read-out of a block read
by the controller from the record of the circuit without faults, in both components and reduced
to the part read in the final basis of the block, is the final record of the run without faults
(`Spec.physFinalRec`) on the extended tape. -/
theorem rawR_record_zero_last (ω : (E.circ rdo).L → Bool) (i : Fin B) :
    basisPart (E.finalBasis i)
        (Symp.mk (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i))
          (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i))) =
      E.physFinalRec (CSSLine.ext ω) i := by
  unfold physFinalRec
  cases hb : E.finalBasis i
  · simp only [basisPart_false, Symp.x_mk, Bool.false_eq_true, ↓reduceIte]
    congr 1
    funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_last, hb]
    rfl
  · simp only [basisPart_true, Symp.z_mk, ↓reduceIte]
    congr 1
    funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_last, hb]
    rfl

/-! ### The facts on the record without faults used by the controller -/

/-- **The record without faults has the facts used by the controller** (Gottesman
`arXiv:1310.2984v3`, §§5–6: without faults the blocks hold code states): the syndromes of live
blocks vanish and the Bell read-outs have zero syndrome, when the pairs injected in one round act
on disjoint blocks, `HX HZᵀ = 0`, the codes of the pairs have no syndrome on either block, and
the data block of every gate is live when the gate starts. -/
theorem idealRec_record_zero (hd : E.DataLive) (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree)
    (ω : (E.circ rdo).L → Bool) : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω)) where
  syn t i a hl := by
    by_cases h : E.cellA t i a (lastStep E.xFirst.two_le) ∈ E.labs
    · have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) (E.cellA t i a (lastStep E.xFirst.two_le)) =
          (E.circ rdo).record 0 ω ⟨_, h⟩ := by
        simp [CSSLine.ext, h]
      exact e1.trans (E.record_circ_syn hcomm hc rdo ω t hl a ⟨_, h⟩ rfl)
    · simp [CSSLine.ext, h]
  bellX k := by
    have hck := E.cnotAt_of_dataLive hd k
    have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
        (E.chain.measTime k, (E.chain.gate k).anc₁) =
        Symp.x (E.physBellRec (CSSLine.ext ω) k) := by
      rw [← E.bellRecP_record_zero rdo ω]
      rfl
    rw [hr, eq_add_add_F2 (Symp.x (E.physBellRec (CSSLine.ext ω) k))
      (Symp.x (E.idealPt (CSSLine.ext ω) (E.chain.start + E.chain.period * k + 1)
        (E.chain.gate k).anc₁)),
      Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).1, zero_add]
    refine E.mulVec_HX_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
    exact E.bellRec_anc_add_mem (CSSLine.ext ω) hck
  bellZ k := by
    have hck := E.cnotAt_of_dataLive hd k
    have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
        (E.chain.measTime k, (E.chain.gate k).data) =
        Symp.z (E.physBellRec (CSSLine.ext ω) k) := by
      rw [← E.bellRecP_record_zero rdo ω]
      rfl
    rw [hr, eq_add_add_F2 (Symp.z (E.physBellRec (CSSLine.ext ω) k))
      (Symp.z (E.idealPt (CSSLine.ext ω) (E.chain.start + E.chain.period * k + 1)
        (E.chain.gate k).data)),
      Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).2, zero_add]
    refine E.mulVec_HZ_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
    exact E.bellRec_data_add_mem hcomm (CSSLine.ext ω) hck

/-- **The final read-out without faults of a block live at the end and measured in the `Z` basis
has zero syndrome.** -/
theorem mulVec_rawR_record_zero_last (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree)
    (ω : (E.circ rdo).L → Bool) {i : Fin B} (hi : E.EndLive i) (hb : E.finalBasis i = false) :
    E.HX *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) = 0 := by
  have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) =
      Symp.x (E.physFinalRec (CSSLine.ext ω) i) := by
    rw [← E.rawR_record_zero_last rdo ω i, hb, basisPart_false, Symp.x_mk, Symp.x_mk]
  have hm := E.finalRec_add_mem (CSSLine.ext ω) hi hb
  rw [hr, eq_add_add_F2 (Symp.x (E.physFinalRec (CSSLine.ext ω) i))
    (Symp.x (E.idealPt (CSSLine.ext ω) (T - 1) i)),
    Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).1, zero_add]
  refine E.mulVec_HX_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
  simpa only [physFinalRec, hb, Bool.false_eq_true, ↓reduceIte, Symp.x_mk] using hm

/-- **The final read-out without faults of a block live at the end and measured in the `X` basis
has zero syndrome.** -/
theorem mulVec_rawR_record_zero_lastZ (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0)
    (hc : E.PairSynFree)
    (ω : (E.circ rdo).L → Bool) {i : Fin B} (hi : E.EndLive i) (hb : E.finalBasis i = true) :
    E.HZ *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) = 0 := by
  have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) =
      Symp.z (E.physFinalRec (CSSLine.ext ω) i) := by
    rw [← E.rawR_record_zero_last rdo ω i, hb, basisPart_true, Symp.z_mk, Symp.z_mk]
  have hm := E.finalRecZ_add_mem hcomm (CSSLine.ext ω) hi hb
  rw [hr, eq_add_add_F2 (Symp.z (E.physFinalRec (CSSLine.ext ω) i))
    (Symp.z (E.idealPt (CSSLine.ext ω) (T - 1) i)),
    Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).2, zero_add]
  refine E.mulVec_HZ_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
  simpa only [physFinalRec, hb, ↓reduceIte, Symp.z_mk] using hm

/-! ### The labels of the encoding networks -/

/-- **The preparations of the encoding networks occur in the program** when there is a round. -/
theorem lEP_mem_labs (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.lEP c o ∈ E.labs := by
  have hr := E.pairRound_lt c
  have hm : E.lEP c o ∈
      (encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.val)).map Prod.fst := by
    rw [map_fst_encProg]
    exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.2 (mem_univ _)))
  obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
  rw [← hy1]
  refine E.mem_labs ?_
  simp only [prog, roundsUpTo, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨E.pairRound c, hr, ?_⟩)
  rw [dite_eq_left hr]
  simp only [roundProg, injSeg, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, ?_⟩))))
  rw [ite_eq_left rfl]
  exact List.mem_append_left _ hy

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-! ### The hypergraph-product code -/

/-- The stabilizer group of the blocks is that of `hgp H H`. -/
theorem stab_eq_hgpSympStab (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) :
    E.stab = hgpSympStab H := by
  rw [stab, hHX, hHZ]

/-- The checks of `hgp H H` commute: `HX HZᵀ = 0`. -/
theorem hcomm_of_hgp (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) :
    ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0 := by
  intro c c'
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) c) c'
  rw [hHX, hHZ]
  simpa [Matrix.mul_apply] using h

/-- **The halves of the points of a pair code without syndrome have zero syndrome** for
`hgp H H`. -/
theorem hgpSympCheck_half_of_pairSynFree (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hc : E.PairSynFree) (c : Fin (Nt + Ni)) {y : Symp (Qb κ ι ⊕ Qb κ ι) F2}
    (hy : y ∈ BlockCSS.cssPhase (E.code c)) :
    hgpSympCheck H *ᵥ halfL y = 0 ∧ hgpSympCheck H *ᵥ halfR y = 0 := by
  obtain ⟨hx, hz⟩ := BlockCSS.mem_cssPhase.1 hy
  obtain ⟨h1, h2⟩ := (hc c).1 _ hx
  obtain ⟨h3, h4⟩ := (hc c).2 _ hz
  rw [hHX] at h1 h2
  rw [hHZ] at h3 h4
  refine ⟨?_, ?_⟩
  · rw [hgpSympCheck, CircuitMemory.sumCheck_mulVec]
    have e1 : (halfL y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inl = fun q => Symp.x y (.inl q) :=
      funext fun q => x_halfL y q
    have e2 : (halfL y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inr = fun q => Symp.z y (.inl q) :=
      funext fun q => z_halfL y q
    rw [e1, e2, h1, h3, Sum.elim_zero_zero]
  · rw [hgpSympCheck, CircuitMemory.sumCheck_mulVec]
    have e1 : (halfR y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inl = fun q => Symp.x y (.inr q) :=
      funext fun q => x_halfR y q
    have e2 : (halfR y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inr = fun q => Symp.z y (.inr q) :=
      funext fun q => z_halfR y q
    rw [e1, e2, h2, h4, Sum.elim_zero_zero]

/-! ### The controller on the record, through the tape quantities -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's output on the record of the physical circuit is the corrected output of
the engine with the tape quantities** (Gottesman `arXiv:1310.2984v3`, §§5–6): with a fault
pattern `F` without faults on the encoding networks and a tape `ω`, the controller's final
read-out of a block live at the end is `SingleShotCSS.teleOut` of the error vectors `errX F`,
`errZ F` with the noiseless Bell records `idealRec` and the noiseless final points `idealRun` of
the tape quantities `tapeInit`, `tapeAncL`, `tapeAncR` of the extended tape, read by `rd` after
the part read in the final basis of the block (`basisPart`), for frame maps preserving the
stabilizers and a read-out vanishing on them. -/
theorem physOut_record_eq_teleOut (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓ : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    {i : Fin B} (hi : E.EndLive i) :
    E.physOut decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd (CSSLine.ext ((E.circ rdo).record F ω))
        (Fin.last T, i) =
      teleOut H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ Γ
        (rd ∘ₗ basisPart (E.finalBasis i)) 0
        (E.chain.idealRec TeleChain.linkSymp (E.tapeInit (CSSLine.ext ω))
          (E.tapeAncL (CSSLine.ext ω)) (E.tapeAncR (CSSLine.ext ω)))
        (fun m => E.chain.idealRun TeleChain.linkSymp (E.tapeInit (CSSLine.ext ω))
          (E.tapeAncR (CSSLine.ext ω)) Nt m.2)
        (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F)) (Fin.last T, i) := by
  have hcomm := E.hcomm_of_hgp hHX hHZ
  have hS := E.stab_eq_hgpSympStab hHX hHZ
  rw [E.physOut_record hHX hHZ hd hL rdo F hF ω decS decS₁ Γ rd
    (E.idealRec_record_zero rdo hd hcomm hc ω) hi
    (E.mulVec_rawR_record_zero_last rdo hcomm hc ω hi)
    (E.mulVec_rawR_record_zero_lastZ rdo hcomm hc ω hi)]
  refine teleOut_congr H E.chain _ _ decS decS₁ Γ _ 0 E.stab
    (E.stab.comap (basisPart (E.finalBasis i)))
    (fun k s hs => by rw [hS] at hs ⊢; exact hΓ k s hs)
    (fun e F hF i => TeleChain.linkSymp_mem_sumStab _ _ e F hF i)
    (fun s hs => E.basisPart_mem_stab _ hs)
    (fun s hs => hrd (basisPart _ s) (by rw [← hS]; exact hs)) (fun k => ?_) _ _ ?_
  · rw [E.bellRecP_record_zero rdo ω]
    exact E.physBellRec_add_idealRec_mem hL hcomm _ (E.cnotAt_of_dataLive hd k)
  · rw [Submodule.mem_comap, map_add, E.rawR_record_zero_last rdo ω i]
    exact E.physFinalRec_add_idealRun_mem hL hcomm _ hi

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's frame after a gate on the record of the physical circuit, through the
tape quantities** (Gottesman `arXiv:1310.2984v3`, §§5–6): with a fault pattern `F` without faults
on the encoding networks and a tape `ω`, the controller's frame on the output block of gate `k`
right after gate `k` (`physFrame`), read by `rd`, is the frame kept from the noiseless Bell records
`idealRec` of the tape quantities plus the engine's decoded Bell outcomes `sympMeasDec` of the
error vectors `errX F`, `errZ F`, for frame maps preserving the stabilizers and a read-out
vanishing on them. -/
theorem physFrame_record (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hL : E.LinkLive) (hc : E.PairSynFree) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓ : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (k : Fin Nt) :
    E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd
        (CSSLine.ext ((E.circ rdo).record F ω)) k =
      rd (E.chain.frameRun TeleChain.linkSymp Γ 0
        (E.chain.idealRec TeleChain.linkSymp (E.tapeInit (CSSLine.ext ω))
            (E.tapeAncL (CSSLine.ext ω)) (E.tapeAncR (CSSLine.ext ω)) + fun k =>
          sympMeasDec H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁
            (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F))
            (E.chain.measTime k, (E.chain.gate k).anc₁)
            (E.chain.measTime k, (E.chain.gate k).data)) (k + 1) (E.chain.gate k).anc₂) := by
  have hcomm := E.hcomm_of_hgp hHX hHZ
  have hS := E.stab_eq_hgpSympStab hHX hHZ
  unfold physFrame ctrlFrame
  rw [E.bellDec_record hHX hHZ hd hL rdo F hF ω decS decS₁
    (E.idealRec_record_zero rdo hd hcomm hc ω)]
  set c' := E.bellRecP (CSSLine.ext ((E.circ rdo).record 0 ω))
  set c := E.chain.idealRec TeleChain.linkSymp (E.tapeInit (CSSLine.ext ω))
    (E.tapeAncL (CSSLine.ext ω)) (E.tapeAncR (CSSLine.ext ω))
  set D : Fin Nt → Symp (Qb κ ι) F2 := fun k =>
    sympMeasDec H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁
      (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F))
      (E.chain.measTime k, (E.chain.gate k).anc₁) (E.chain.measTime k, (E.chain.gate k).data)
  have hcs : ∀ k, c' k + c k ∈ E.stab := fun k => by
    simp only [c', c]
    rw [E.bellRecP_record_zero rdo ω]
    exact E.physBellRec_add_idealRec_mem hL hcomm _ (E.cnotAt_of_dataLive hd k)
  have hcc : c' + D = (c + D) + (c' + c) := funext fun k => by
    simp only [Pi.add_apply]
    conv_lhs => rw [f2_eq_add_add (c' k) (c k)]
    abel
  have he := E.chain.frameRun_zero_mem TeleChain.linkSymp E.stab
    (fun e F hF i => TeleChain.linkSymp_mem_sumStab _ _ e F hF i) Γ
    (fun k s hs => by rw [hS] at hs ⊢; exact hΓ k s hs) (c' + c) hcs (k + 1) (E.chain.gate k).anc₂
  rw [hS] at he
  rw [hcc, E.chain.frameRun_add TeleChain.linkSymp TeleChain.linkSymp_add, map_add,
    hrd _ he, add_zero]

/-! ### The tape quantities -/

/-- The tape quantities read only the labels of the circuit: the points of the pairs on the
tape extended from the labels of the circuit are those on the tape. -/
theorem pairPt_ext (ω : E.Lab → Bool) (c : Fin (Nt + Ni)) :
    E.pairPt (CSSLine.ext fun l : E.labs => ω l) c = E.pairPt ω c := by
  unfold pairPt
  congr 1
  funext o
  simp [CSSLine.ext, E.lEP_mem_labs c o]

end SingleShotBlocks.Phys.Spec

/-! ### The engine's sector errors read the faults of the cells only -/

namespace SingleShotBlocks.Phys.Spec

open ComposableFT ConstantOverheadJointNoise SingleShotCSS

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-- **The engine's sector errors of a fault pattern** without its injected flips: the flips of
the counted locations, with the outcome flips of the checks, and the read-out flips, in the `X`
and in the `Z` picture. -/
noncomputable def engErr (F : E.Lab → Fault) :
    SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T :=
  ((E.cellE false F fun ic t => E.outFlip false F t ic.1 (.inl ic.2), E.readE false F),
    (E.cellE true F fun ic t => E.outFlip true F t ic.1 (.inr ic.2), E.readE true F))

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The engine's sector errors read the faults of the cells only**: two fault patterns that
agree on the engine cells and the read-out cells have the same sector errors without injection. -/
theorem engErr_congr {F G : E.Lab → Fault} (h : ∀ l, F (.inl l) = G (.inl l)) :
    E.engErr F = E.engErr G := by
  have hp : ∀ sec l, E.pfl sec F (.inl l) = E.pfl sec G (.inl l) := fun sec l => by
    simp only [pfl, h]
  have hs : ∀ sec t i x, E.pfl sec F (E.slotLab t i x) = E.pfl sec G (E.slotLab t i x) := by
    rintro sec t i (⟨a, j⟩ | ⟨q, j⟩) <;> exact hp _ _
  have hflip : ∀ sec t i q k, E.flipS sec F t i q k = E.flipS sec G t i q k := by
    intro sec t i q k
    simp only [flipS, gateFlip, stepFlip, dataFlip, wv, cellD, hp, hs]
  have hout : ∀ sec t i a, E.outFlip sec F t i a = E.outFlip sec G t i a := by
    intro sec t i a
    simp only [outFlip, cellA, hp]
  have hcell : ∀ sec {C : Type} (o : Fin B × C → CX ⊕ CZ),
      (E.cellE sec F fun ic t => E.outFlip sec F t ic.1 (o ic)) =
        E.cellE sec G fun ic t => E.outFlip sec G t ic.1 (o ic) := by
    intro sec C o
    funext x
    rcases x with ⟨⟨i, q⟩, k, t⟩ | ⟨ic, t⟩ | _ <;> simp only [cellE, hflip, hout]
  have hread : ∀ sec, E.readE sec F = E.readE sec G := fun sec => funext fun r => by
    simp only [readE, lR, hp]
  simp only [engErr, hcell, hread]

section Sample

variable {Ot : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Ot (Q ⊕ Q))
  (n : Fin (Nt + Ni) → ℕ)

/-- **The engine's choice of the adversary**: the sector errors without injection of the faults
`Fe` on the faulty cells of `Ψ`, no fault elsewhere. -/
noncomputable def engChoice (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (Fe : E.Cells → Fault) :
    SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T :=
  E.engErr (CSSLine.ext (E.circFault (E.faultOf (fun l => if l ∈ Ψ.toLeft then Fe l else 0) 0)))

/-- **The induced engine sample reads the fault set and the cell faults only**: the tower
residuals of a sample do not enter the engine's choice. -/
theorem engSample_eq (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.engSample X n ω = ((ω.1.1, (E.engChoice X n ω.1.1 ω.1.2.1, ω.1.2.2)), ω.2) := by
  have h := E.engErr_congr (F := CSSLine.ext (E.physFault X n ω))
    (G := CSSLine.ext (E.circFault
      (E.faultOf (fun l => if l ∈ ω.1.1.toLeft then ω.1.2.1 l else 0) 0)))
    fun l => by rw [physFault, ext_circFault, ext_circFault]; rfl
  rw [engChoice, ← h]
  rfl

set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The adversary's kernel on the engine**: the kernel `κP` on the cell faults pushed to the
engine's choice. -/
noncomputable def engKernel
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ)
    (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) :
    (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) ×
      TowerChoice (steaneTowers X n) → ℝ :=
  pushforward (fun x => (E.engChoice X n Ψ x.1, x.2)) (κP Ψ)

end Sample

end SingleShotBlocks.Phys.Spec

/-! ### Pushing the adversary's kernel to the engine -/

namespace SingleShotBlocks.Phys.Spec

open ComposableFT ConstantOverheadJointNoise SingleShotCSS

/-- Summing a function of a pushed coordinate against a weight is summing it against the
pushforward of the weight. -/
theorem sum_mul_comp_eq_sum_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (g : β → ℝ) :
    ∑ x, μ x * g (f x) = ∑ y, pushforward f μ y * g y := by
  simp only [pushforward, sum_mul]
  rw [← sum_fiberwise univ f fun x => μ x * g (f x)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- **Pushing a kernel along a map of the choice**: summing against a weight `w Ψ κ(Ψ, x) ρ(r)`
a function of the sample with the choice `x` replaced by `f Ψ x` is summing the function against
the weight with the kernel pushed along `f Ψ`. -/
theorem sum_kernel_map {A X X' R : Type*} [Fintype A] [Fintype X] [Fintype X'] [DecidableEq X']
    [Fintype R] (w : A → ℝ) (κ : A → X → ℝ) (ρ : R → ℝ) (f : A → X → X')
    (g : (A × X') × R → ℝ) :
    ∑ ω : (A × X) × R, w ω.1.1 * κ ω.1.1 ω.1.2 * ρ ω.2 * g ((ω.1.1, f ω.1.1 ω.1.2), ω.2) =
      ∑ ω : (A × X') × R, w ω.1.1 * pushforward (f ω.1.1) (κ ω.1.1) ω.1.2 * ρ ω.2 * g ω := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => ?_
  have e : ∀ (c : ℝ) (y : X'),
      ∑ r, w Ψ * c * ρ r * g ((Ψ, y), r) = c * ∑ r, w Ψ * ρ r * g ((Ψ, y), r) := fun c y => by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  simp only [e]
  exact sum_mul_comp_eq_sum_pushforward (f Ψ) (κ Ψ) fun y => ∑ r, w Ψ * ρ r * g ((Ψ, y), r)

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

set_option synthInstance.maxSize 4096 in
open Classical in
/-- The pushed kernel is a probability kernel. -/
theorem engKernel_nonneg
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ} (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) :
    ∀ Ψ x, 0 ≤ E.engKernel X n κP Ψ x :=
  fun Ψ _ => sum_nonneg fun x _ => hκ0 Ψ x

set_option synthInstance.maxSize 4096 in
open Classical in
/-- The pushed kernel has total weight one. -/
theorem sum_engKernel
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ} (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x)
    (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) :
    ∑ x, E.engKernel X n κP Ψ x = 1 :=
  (isProbDist_pushforward _ ⟨hκ0 Ψ, hκ1 Ψ⟩).sum_eq_one

set_option synthInstance.maxSize 4096 in
open Classical in
/-- **A sample of the engine of nonzero weight under the pushed kernel is induced by a sample of
nonzero weight**: it is the engine sample `Spec.engSample` of a sample of the joint noise of
nonzero weight under `κP`. -/
theorem exists_of_jointWeight_engKernel_ne_zero
    {w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ}
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ}
    {ω' : JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T)}
    (h : jointWeight w (E.engKernel X n κP) ω' ≠ 0) :
    ∃ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
      jointWeight w κP ω ≠ 0 ∧ E.engSample X n ω = ω' := by
  have hw : w ω'.1.1 ≠ 0 := fun h0 => h (by simp [jointWeight, h0])
  have hr : recWeight ω'.2 ≠ 0 := fun h0 => h (by simp [jointWeight, h0])
  have hk : E.engKernel X n κP ω'.1.1 ω'.1.2 ≠ 0 := fun h0 => h (by simp [jointWeight, h0])
  obtain ⟨x, hx, hκ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  refine ⟨((ω'.1.1, x), ω'.2), mul_ne_zero (mul_ne_zero hw hκ) hr, ?_⟩
  have hx' : (E.engChoice X n ω'.1.1 x.1, x.2) = ω'.1.2 := (mem_filter.1 hx).2
  exact (E.engSample_eq X n _).trans (congrArg (fun y => ((ω'.1.1, y), ω'.2)) hx')

end SingleShotBlocks.Phys.Spec

/-! ### The controller's final read-outs -/

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT ConstantOverheadJointNoise

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-- **The controller's final read-outs** at the read-out points `fin`: the classical output of
the controller (`physOut`) on a record, with the `Z` decoders `zDecS decS`, `zDecS₁ decS₁`. -/
def ctrl (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))
    (rec : E.Lab → Bool) : fin → O :=
  fun m => E.physOut decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd rec m.val

/-- **The controller's frames and final read-outs**: the frames `physFrame` on the output block of
every gate right after the gate, with the `Z` decoders `zDecS decS`, `zDecS₁ decS₁`, together
with the final read-outs `ctrl` at the read-out points `fin`. -/
def ctrlF (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))
    (rec : E.Lab → Bool) : (Fin Nt → O) × (fin → O) :=
  (fun k => E.physFrame decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd rec k,
    E.ctrl decS decS₁ Γ rd fin rec)

end SingleShotBlocks.Phys.Spec
