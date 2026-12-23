/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.BitRead
/-!
# One level reduction with any code of the qubits (Sections 13.5, 15.3.1)

The realizations of the compiled circuit `WSpec.ftB`, whose outcome is read from its bits, as
realizations of the fault-tolerant simulation of the circuit by the codes of its blocks. The
statements are those of `FTQCLean.FT.MFUniversal.TwoReal` and
`FTQCLean.FT.MFUniversal.FragReal`, for codes `BCode`: the code of a qubit is any code with a
unitary decoder.

## Main definitions

* `WSpec.gadKWB`, `WSpec.ecKWB`: the gadgets and the EC gadgets of a realization.
* `WSpec.simPWXFB`, `WSpec.simRealWXFB`: the fault-tolerant simulation and its realization.

## Main statements

* `WSpec.gadKW_admFB`, `WSpec.ecKW_admXFB`: correct gadgets give admissible realizations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 15.3.1 (pp. 286–290), Definitions 10.17, 10.18, Lemma 14.5,
Theorem 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : BCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ftB G Wc hG hdom).circuit.CohLocalRealization (Ws.ftB G Wc hG hdom).supp Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locRWB : ℕ → KFam ((W × X → F2) × (W × X → Eb)) :=
  r.toCohRealization.toShadow.locN

/-- The location numbered `start v + s` of the realization is the location of the slot `s`. -/
theorem locRW_posB (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) {m : ℕ}
    (hm : m = FTIx.start Ws.supp G.N G.M v + FTIx.slotE Ws.supp G.N G.M v s) :
    locRWB r m = r.loc (FTIx.pos Ws.supp G.N G.M v s) := by
  have hlt : m < Ws.ftN G + 2 := by
    rw [hm, ← FTIx.locEq_symm_val]
    exact (FTIx.pos Ws.supp G.N G.M v s).isLt
  have hp : (⟨m, hlt⟩ : Fin (Ws.ftN G + 2)) = FTIx.pos Ws.supp G.N G.M v s :=
    Fin.ext (hm.trans (FTIx.locEq_symm_val _ _ _ v s).symm)
  rw [← hp]
  simp only [locRWB, StripCircuit.Realization.locN, hlt, dite_true]
  rfl

/-- **The gadget of the location `j`**: the composition of its `M + 1` locations, grouped by
block. -/
noncomputable def gadKWB (j : Fin (n + 2)) : KFam (W → (X → F2) × (X → Eb)) :=
  DepthOne.kReindex (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRWB r) (FTIx.start Ws.supp G.N G.M j) (G.M + 1))

/-- **The EC gadget of the link `k`**: the composition of its `N` locations, grouped by
block. -/
noncomputable def ecKWB (k : Ws.Lk) : KFam (W → (X → F2) × (X → Eb)) :=
  DepthOne.kReindex (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRWB r) (FTIx.ecStart Ws.supp G.N G.M k) G.N)

/-- The gadget of a location is trace preserving. -/
theorem isTP_gadKWB (j : Fin (n + 2)) : (gadKWB r j).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

/-- The EC gadget of a link is trace preserving. -/
theorem isTP_ecKWB (k : Ws.Lk) : (ecKWB r k).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

variable {t : ℕ}

/-- The location of the realization at a slot acts on the wires of the location of the slot. -/
theorem isBlockLocal_loc_posWB (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (x : (r.loc (FTIx.pos Ws.supp G.N G.M v s)).idx) :
    IsBlockLocal ((r.loc (FTIx.pos Ws.supp G.N G.M v s)).op x) (Ws.slotKind G v s).supp := by
  rw [← ftKind_posW]
  exact r.loc_local _ x

/-- The location of the realization at a slot outside the fault path is a coherently ideal
location of the location of the slot. -/
theorem cohIdealOn_loc_posWB (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (hs : FTIx.pos Ws.supp G.N G.M v s ∉ F') :
    KFam.CohIdealOn (Ws.slotKind G v s).fam (r.loc (FTIx.pos Ws.supp G.N G.M v s)) := by
  rw [← ftKind_posW]
  exact r.loc_ideal _ hs

/-- **The decoded initial state of the syndromes and environments**: trivial syndromes, the
environments in the initial state of the realization. -/
noncomputable def sigma0WB : Matrix (W → Rb × (X → Eb)) (W → Rb × (X → Eb)) ℂ :=
  (vecMulVec (Pi.single (fun w => (Ws.codesB Wc w).zero) (1 : ℂ))
      (star (Pi.single (fun w => (Ws.codesB Wc w).zero) (1 : ℂ))) ⊗ₖ r.env).submatrix
    (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)

/-- The initial state is positive semidefinite. -/
theorem sigma0W_psdB : (sigma0WB r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).submatrix _

/-- The initial state has trace one. -/
theorem sigma0W_traceB : (sigma0WB r).trace = 1 := by
  rw [sigma0WB, DepthOne.trace_submatrix_equiv, trace_kronecker, r.env_trace, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

/-- The filter of zero syndrome on any block fixes the decoded initial state. -/
theorem place1_filt_mul_sigma0WB (e : W × X → Eb) (w : W) :
    BlockCode.place1 w ((Wc.codeEB Ws.bit e w).filt 0) * sigma0WB r = sigma0WB r := by
  have hf : (Wc.codeEB Ws.bit e w).filt 0 =
      (Wc.code (Ws.bit w)).filt 0 ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ) :=
    rfl
  rw [hf, place1_kronecker_one_synEnvW, sigma0WB, submatrix_mul_equiv]
  refine congrArg (fun M : Matrix ((W → Rb) × (W × X → Eb)) ((W → Rb) × (W × X → Eb)) ℂ =>
    M.submatrix (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)) ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_vecMulVec, place1_mulVec_single w
    (fun c => (Ws.codesB Wc c).zero) ((Wc.code (Ws.bit w)).filt_zero 0)]

/-- **The gadget of every location acts on the blocks of its wires**, whatever its faults. -/
theorem suppOn_gadKWB (j : Fin (n + 2)) : SuppOn (gadKWB r j) (Ws.supp j) := fun a =>
  CompiledEC.isSupportedOn_gOp (T := (Ws.kind j).supp ×ˢ univ)
    (DepthOne.isBlockLocal_chain (locRWB r) _ (G.M + 1) (fun l hl => by
      rw [locRW_posB r j (Sum.inl ⟨l, hl⟩) (by rw [FTIx.slotE_inl])]
      exact fun x => Matrix.IsSupportedOn.mono (isBlockLocal_loc_posWB r j _ x)
        (hG.gad_supp _ (hdom j) l)) _ le_rfl a)
    fun x hx => (Finset.mem_product.1 hx).1

/-- **The gadget of every location none of whose fragile locations is faulty satisfies the
GPP and the GCP up to the labels**, with as many faults as faulty locations of the gadget. -/
theorem gadKW_admFB {fr : Set (WLoc W)} (hC : G.CorrectDFB Wc Ws.bit dom fr t) (e : W × X → Eb)
    (j : Fin (n + 2))
    (hd : Disjoint (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j) (Ws.fragOf G fr j))
    (a : (gadKWB r j).idx) :
    BlockCode.IsGaCoh (Wc.codeEB Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKWB r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  set Fs := gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j
  have hpos : ∀ l (hl : l ≤ G.M), locRWB r (FTIx.start Ws.supp G.N G.M j + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M j (Sum.inl ⟨l, Nat.lt_succ_of_le hl⟩)) :=
    fun l hl => locRW_posB r j _ (by rw [FTIx.slotE_inl])
  have hloc : ∀ l ≤ G.M, ∀ x, IsBlockLocal ((locRWB r (FTIx.start Ws.supp G.N G.M j + l)).op x)
      (G.gad (Ws.kind j) l).supp := fun l hl => by
    rw [hpos l hl]
    exact isBlockLocal_loc_posWB r j _
  -- a location of the gadget outside the faults is coherently ideal
  have hid : ∀ l (hl : l ≤ G.M), (⟨l, Nat.lt_succ_of_le hl⟩ : Fin (G.M + 1)) ∉ Fs →
      KFam.CohIdealOn (G.gad (Ws.kind j) l).fam
        (locRWB r (FTIx.start Ws.supp G.N G.M j + l)) := fun l hl hF => by
    rw [hpos l hl]
    refine cohIdealOn_loc_posWB r j _ fun hp => hF ?_
    simp only [Fs, gadFaults, mem_filter, mem_univ, true_and]
    have h := Finset.mem_map_of_mem (FTIx.emb Ws.supp G.N G.M) hp
    rwa [FTIx.emb_pos] at h
  by_cases hfr : Ws.kind j ∈ fr
  · -- a fragile location: its gadget has no fault
    have hF : Fs = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
      Finset.disjoint_left.1 hd ha (by rw [fragOf_of_mem hfr]; exact mem_univ a)
    rw [hF, card_empty]
    exact hC.gad0 (Ws.kind j) (hdom j) hfr e (locRWB r) (FTIx.start Ws.supp G.N G.M j) hloc
      (fun l hl => hid l hl (by rw [hF]; exact Finset.notMem_empty _)) a
  · have h := hC.gad (Ws.kind j) (hdom j) hfr e (locRWB r) (FTIx.start Ws.supp G.N G.M j)
      (Fs.map Fin.valEmbedding) hloc (fun l hl hF => hid l hl fun hp =>
        hF (Finset.mem_map.2 ⟨_, hp, rfl⟩)) a
    rwa [card_map] at h

/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_admXFB {fr : Set (WLoc W)} (hC : G.CorrectDFB Wc Ws.bit dom fr t) (e : W × X → Eb)
    (k : Ws.Lk) (a : (ecKWB r k).idx) :
    ∃ N', (ecKWB r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      BlockCode.IsECx (Wc.codeEB Ws.bit e) Ws.bit (Ws.lay.lblk k) t N'
        (ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k).card := by
  have hpos : ∀ l (hl : l < G.N), locRWB r (FTIx.ecStart Ws.supp G.N G.M k + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M (Ws.lay.W.prod k)
        (Sum.inr (FTIx.segIdx Ws.supp k, ⟨l, hl⟩))) :=
    fun l hl => locRW_posB r _ _ (by rw [FTIx.slotE_inr, FTIx.ecStart]; ring)
  set w := Ws.lay.lblk k
  set a0 := FTIx.ecStart Ws.supp G.N G.M k
  set g0 : W → (X → F2) × (X → Eb) := fun c => (0, fun x => e (c, x))
  set Fs := ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k
  have hloc : ∀ l (hl : l < G.N) x,
      IsBlockLocal ((locRWB r (a0 + l)).op x) ({w} ×ˢ (G.ec (Ws.bit w) l).supp) := by
    intro l hl
    rw [hpos l hl]
    intro x
    have h := isBlockLocal_loc_posWB r _ _ x
    rwa [slotKind_ecW, WLoc.supp_map, ← Finset.singleton_product] at h
  have hsupp : ∀ i < G.N, ∀ x, Matrix.IsSupportedOn (X := fun _ : W => (X → F2) × (X → Eb))
      (CompiledEC.gOp ((locRWB r (a0 + i)).op x)) {w} := fun i hi x =>
    CompiledEC.isSupportedOn_gOp (hloc i hi x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := CompiledEC.res_chain w g0 (locRWB r) a0 G.N hsupp G.N le_rfl a
  have hEC := hC.ec (Ws.bit w) (fun x => e (w, x)) (fun l => CompiledEC.resK w g0 (locRWB r l))
    a0 (Fs.map Fin.valEmbedding) (fun l hl x => CompiledEC.isBlockLocal_res_gOp (hloc l hl x) g0)
    (fun l hl hF => by
      rw [hpos l hl]
      refine cohIdealOn_resK w g0 (KFam.CohIdealOn.of_spanLE ?_ (WLoc.spanLE_map_liftK _ _))
      have h := cohIdealOn_loc_posWB r _ _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, hl⟩, by
        simp only [Fs, ecFaults, mem_filter, mem_univ, true_and]
        rw [← emb_pos_ecW]
        exact Finset.mem_map_of_mem _ hp, rfl⟩)
      rwa [slotKind_ecW] at h) p'
  rw [card_map] at hEC
  exact ⟨_, (CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 w) hres), hEC⟩

/-- **The fault-tolerant simulation `FT(C)` of the circuit by the two codes, with fragile
locations**: as `WSpec.simPWX`, the gadgets of the fragile locations `fr` being correct
without faults only. -/
noncomputable def simPWXFB (fr : Set (WLoc W)) (e : W × X → Eb) (t : ℕ) :
    MBSim Ws.circuit.shadow Ws.lay (fun _ : W => (X → F2) × (X → Eb)) (W → Rb × (X → Eb))
      (Fin G.N) (Fin (G.M + 1)) :=
  BlockCode.mbSimCohXF (Wc.codeEB Ws.bit e) Ws.bit Ws.circuit Ws.lay t (Fin G.N) (Fin (G.M + 1))
    (Ws.fragOf G fr) (sigma0WB r) (sigma0W_psdB r) (sigma0W_traceB r)

/-- **The realization of the noisy `FT(C)` with fragile locations given by a realization of
the compiled circuit** with block-local faults and coherently ideal locations. -/
noncomputable def simRealWXFB {fr : Set (WLoc W)} (hC : G.CorrectDFB Wc Ws.bit dom fr t)
    (e : W × X → Eb) :
    (simPWXFB r fr e t).Realization (F'.map (FTIx.emb Ws.supp G.N G.M)) where
  ec := ecKWB r
  gad := gadKWB r
  ec_adm k := ⟨isTP_ecKWB r k, ecKW_admXFB r hC e k⟩
  gad_adm j := ⟨isTP_gadKWB r j, suppOn_gadKWB r j, gadKW_admFB r hC e j⟩

end WSpec

end HilbertMB
