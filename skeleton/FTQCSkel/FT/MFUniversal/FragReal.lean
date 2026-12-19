/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadReal
import FTQCSkel.FT.MFUniversal.FragSim

/-!
# One level reduction with two codes and fragile locations (Sections 13.5, 15.3.1)

Gottesman, Section 15.3.1 (p. 288: magic state injection without measurement) with
Section 13.5: among the locations of a circuit with classical wires some are *fragile* (the
preparations of magic states). Their gadgets are only required to be correct when all their
locations are ideal up to operators diagonal in the bits they read (`WGad.CorrectDF`). The
compiled circuit and the circuit then form one level of a tower with fragile gadget locations
(`HilbertMB.CohLevelF`): a fragile location is bad as soon as one location of its gadget is
faulty, every other location when its extended rectangle has `t + 1` faults.

## Main definitions

* `WGad.CorrectDF`: the gadgets are correct, those of the fragile locations without faults.
* `WSpec.fragOf`: the fragile gadget locations of each location of the circuit.
* `WSpec.simPWXF`, `WSpec.simRealWXF`, `WSpec.cohLevelDF`.

## Main statements

* `WGad.CorrectD.correctDF`: correct gadgets are correct with any set of fragile locations.
* `WSpec.gadKW_admF`, `WSpec.out_simRealWXF`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 15.3.1 (pp. 286–290), Definitions 10.17, 10.18, Lemma 14.5,
Theorem 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WGad

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (G : WGad W X)

/-- **The gadgets are correct for the codes `Wc` with at most `t` faults, those of the
fragile locations `fr` without faults** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18
with Sections 13.5, 15.3.1): as `WGad.CorrectD` for the EC gadgets and for the gadgets of the
locations of `dom` outside `fr`; the chain of the locations of the gadget of a location of
`fr`, all of them ideal up to operators diagonal in the bits they read, satisfies the GPP and
the GCP up to the labels without fault. -/
structure CorrectDF {Rb : Type} [Fintype Rb] [DecidableEq Rb] (Wc : WCode X Rb) (bit : W → Bool)
    (dom fr : Set (WLoc W)) (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Wc.code b).envExt (X → Eb) e₀).IsECd t ((KFam.chain f a0 G.N).op p) F.card ∧
      (b = false →
        ((Wc.code b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card)
  gad : ∀ k ∈ dom, k ∉ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeE bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card
  gad0 : ∀ k ∈ dom, k ∈ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (Wc.codeE bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) 0

variable {G} in
/-- Gadgets correct with at most `t` faults are correct with any set of fragile locations. -/
theorem CorrectD.correctDF {Rb : Type} [Fintype Rb] [DecidableEq Rb] {Wc : WCode X Rb}
    {bit : W → Bool} {dom : Set (WLoc W)} {t : ℕ} (h : G.CorrectD Wc bit dom t)
    (fr : Set (WLoc W)) : G.CorrectDF Wc bit dom fr t where
  ec := h.ec
  gad k hk _ _ _ _ e f a0 F h1 h2 p := h.gad k hk e f a0 F h1 h2 p
  gad0 k hk _ _ _ _ e f a0 h1 h2 p := by
    simpa using h.gad k hk e f a0 ∅ h1 (fun l hl _ => h2 l hl) p

end WGad

namespace WSpec

section Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : WCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ft G Wc hG hdom).circuit.CohLocalRealization (Ws.ft G Wc hG hdom).supp Eb F')
  {t : ℕ}

variable (Ws G) in
open Classical in
/-- **The fragile gadget locations of the locations of a circuit**: all the locations of the
gadget of a fragile location, none of the gadget of another location. -/
noncomputable def fragOf (fr : Set (WLoc W)) (j : Fin (n + 2)) : Finset (Fin (G.M + 1)) :=
  if Ws.kind j ∈ fr then univ else ∅

omit [Fintype X] [DecidableEq X] in
/-- A location that is not fragile has no fragile gadget location. -/
theorem fragOf_of_notMem {fr : Set (WLoc W)} {j : Fin (n + 2)} (h : Ws.kind j ∉ fr) :
    Ws.fragOf G fr j = ∅ := by
  simp [fragOf, h]

omit [Fintype X] [DecidableEq X] in
/-- All the locations of the gadget of a fragile location are fragile. -/
theorem fragOf_of_mem {fr : Set (WLoc W)} {j : Fin (n + 2)} (h : Ws.kind j ∈ fr) :
    Ws.fragOf G fr j = univ := by
  simp [fragOf, h]

/-- **The gadget of every location acts on the blocks of its wires**, whatever its faults. -/
theorem suppOn_gadKW (j : Fin (n + 2)) : SuppOn (gadKW r j) (Ws.supp j) := fun a =>
  CompiledEC.isSupportedOn_gOp (T := (Ws.kind j).supp ×ˢ univ)
    (DepthOne.isBlockLocal_chain (locRW r) _ (G.M + 1) (fun l hl => by
      rw [locRW_pos r j (Sum.inl ⟨l, hl⟩) (by rw [FTIx.slotE_inl])]
      exact fun x => Matrix.IsSupportedOn.mono (isBlockLocal_loc_posW r j _ x)
        (hG.gad_supp _ (hdom j) l)) _ le_rfl a)
    fun x hx => (Finset.mem_product.1 hx).1

/-- **The gadget of every location none of whose fragile locations is faulty satisfies the
GPP and the GCP up to the labels**, with as many faults as faulty locations of the gadget. -/
theorem gadKW_admF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb)
    (j : Fin (n + 2))
    (hd : Disjoint (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j) (Ws.fragOf G fr j))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (Wc.codeE Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  set Fs := gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j
  have hpos : ∀ l (hl : l ≤ G.M), locRW r (FTIx.start Ws.supp G.N G.M j + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M j (Sum.inl ⟨l, Nat.lt_succ_of_le hl⟩)) :=
    fun l hl => locRW_pos r j _ (by rw [FTIx.slotE_inl])
  have hloc : ∀ l ≤ G.M, ∀ x, IsBlockLocal ((locRW r (FTIx.start Ws.supp G.N G.M j + l)).op x)
      (G.gad (Ws.kind j) l).supp := fun l hl => by
    rw [hpos l hl]
    exact isBlockLocal_loc_posW r j _
  -- a location of the gadget outside the faults is coherently ideal
  have hid : ∀ l (hl : l ≤ G.M), (⟨l, Nat.lt_succ_of_le hl⟩ : Fin (G.M + 1)) ∉ Fs →
      KFam.CohIdealOn (G.gad (Ws.kind j) l).fam
        (locRW r (FTIx.start Ws.supp G.N G.M j + l)) := fun l hl hF => by
    rw [hpos l hl]
    refine cohIdealOn_loc_posW r j _ fun hp => hF ?_
    simp only [Fs, gadFaults, mem_filter, mem_univ, true_and]
    have h := Finset.mem_map_of_mem (FTIx.emb Ws.supp G.N G.M) hp
    rwa [FTIx.emb_pos] at h
  by_cases hfr : Ws.kind j ∈ fr
  · -- a fragile location: its gadget has no fault
    have hF : Fs = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
      Finset.disjoint_left.1 hd ha (by rw [fragOf_of_mem hfr]; exact mem_univ a)
    rw [hF, card_empty]
    exact hC.gad0 (Ws.kind j) (hdom j) hfr e (locRW r) (FTIx.start Ws.supp G.N G.M j) hloc
      (fun l hl => hid l hl (by rw [hF]; exact Finset.notMem_empty _)) a
  · have h := hC.gad (Ws.kind j) (hdom j) hfr e (locRW r) (FTIx.start Ws.supp G.N G.M j)
      (Fs.map Fin.valEmbedding) hloc (fun l hl hF => hid l hl fun hp =>
        hF (Finset.mem_map.2 ⟨_, hp, rfl⟩)) a
    rwa [card_map] at h

/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_admXF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb)
    (k : Ws.Lk) (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      BlockCode.IsECx (Wc.codeE Ws.bit e) Ws.bit (Ws.lay.lblk k) t N'
        (ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k).card := by
  have hpos : ∀ l (hl : l < G.N), locRW r (FTIx.ecStart Ws.supp G.N G.M k + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M (Ws.lay.W.prod k)
        (Sum.inr (FTIx.segIdx Ws.supp k, ⟨l, hl⟩))) :=
    fun l hl => locRW_pos r _ _ (by rw [FTIx.slotE_inr, FTIx.ecStart]; ring)
  set w := Ws.lay.lblk k
  set a0 := FTIx.ecStart Ws.supp G.N G.M k
  set g0 : W → (X → F2) × (X → Eb) := fun c => (0, fun x => e (c, x))
  set Fs := ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k
  have hloc : ∀ l (hl : l < G.N) x,
      IsBlockLocal ((locRW r (a0 + l)).op x) ({w} ×ˢ (G.ec (Ws.bit w) l).supp) := by
    intro l hl
    rw [hpos l hl]
    intro x
    have h := isBlockLocal_loc_posW r _ _ x
    rwa [slotKind_ecW, WLoc.supp_map, ← Finset.singleton_product] at h
  have hsupp : ∀ i < G.N, ∀ x, Matrix.IsSupportedOn (X := fun _ : W => (X → F2) × (X → Eb))
      (CompiledEC.gOp ((locRW r (a0 + i)).op x)) {w} := fun i hi x =>
    CompiledEC.isSupportedOn_gOp (hloc i hi x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := CompiledEC.res_chain w g0 (locRW r) a0 G.N hsupp G.N le_rfl a
  have hEC := hC.ec (Ws.bit w) (fun x => e (w, x)) (fun l => CompiledEC.resK w g0 (locRW r l))
    a0 (Fs.map Fin.valEmbedding) (fun l hl x => CompiledEC.isBlockLocal_res_gOp (hloc l hl x) g0)
    (fun l hl hF => by
      rw [hpos l hl]
      refine cohIdealOn_resK w g0 (KFam.CohIdealOn.of_spanLE ?_ (WLoc.spanLE_map_liftK _ _))
      have h := cohIdealOn_loc_posW r _ _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, hl⟩, by
        simp only [Fs, ecFaults, mem_filter, mem_univ, true_and]
        rw [← emb_pos_ecW]
        exact Finset.mem_map_of_mem _ hp, rfl⟩)
      rwa [slotKind_ecW] at h) p'
  rw [card_map] at hEC
  exact ⟨_, (CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 w) hres), hEC⟩

/-- **The fault-tolerant simulation `FT(C)` of the circuit by the two codes, with fragile
locations**: as `WSpec.simPWX`, the gadgets of the fragile locations `fr` being correct
without faults only. -/
noncomputable def simPWXF (fr : Set (WLoc W)) (e : W × X → Eb) (t : ℕ) :
    MBSim Ws.circuit.shadow Ws.lay (fun _ : W => (X → F2) × (X → Eb)) (W → Rb × (X → Eb))
      (Fin G.N) (Fin (G.M + 1)) :=
  BlockCode.mbSimCohXF (Wc.codeE Ws.bit e) Ws.bit Ws.circuit Ws.lay t (Fin G.N) (Fin (G.M + 1))
    (Ws.fragOf G fr) (sigma0W r) (sigma0W_psd r) (sigma0W_trace r)

/-- **The realization of the noisy `FT(C)` with fragile locations given by a realization of
the compiled circuit** with block-local faults and coherently ideal locations. -/
noncomputable def simRealWXF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t)
    (e : W × X → Eb) :
    (simPWXF r fr e t).Realization (F'.map (FTIx.emb Ws.supp G.N G.M)) where
  ec := ecKW r
  gad := gadKW r
  ec_adm k := ⟨isTP_ecKW r k, ecKW_admXF r hC e k⟩
  gad_adm j := ⟨isTP_gadKW r j, suppOn_gadKW r j, gadKW_admF r hC e j⟩

/-- **The encoded initial state of `FT(C)` with fragile locations is the initial state of the
compiled circuit**, grouped by block. -/
theorem initState_simPWXF (fr : Set (WLoc W)) (e : W × X → Eb) (t : ℕ) :
    (simPWXF r fr e t).initState =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm :=
  initState_simPWX r e t

/-- **The state of `FT(C)` with fragile locations after the first `v` locations of the circuit
is the state of the compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealWXF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t)
    (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealWXF r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simPWXF]
    simp [FTIx.start, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simRealWXF hC e v (by omega)]
    have hcomm : (simRealWXF r hC e).Comm (MBSim.outL Ws.lay ⟨v, hlt⟩) :=
      (simRealWXF r hC e).comm_of_live (v := v + 1) fun k hk =>
        Ws.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simRealWXF r hC e).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
    change (KFam.listComp ((FTIx.outs Ws.supp ⟨v, hlt⟩).toList.map (ecKW r))).app
      ((gadKW r ⟨v, hlt⟩).app _) = _
    rw [gadKW_app]
    have hl := app_listComp_segLW r ⟨v, hlt⟩
      ((KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)).app
        (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)))
      (FTIx.cnt Ws.supp ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [FTIx.length_segL]), FTIx.segL, List.reverse_reverse]
      at hl
    rw [hl, FTIx.start_succ]
    have hlen : FTIx.lenN Ws.supp G.N G.M v = (G.M + 1) + G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩ := by
      simp [FTIx.lenN, hlt, FTIx.len, mul_comm]
    rw [hlen, state_addW, KFam.app_chain_add (locRW r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)
      _ (G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩)]

/-- **The outcome distribution of the noisy `FT(C)` with fragile locations is that of the
compiled circuit**: decoding the final state of `FT(C)` and reading out the logical wires is
reading out the wires of the next level and decoding every block classically. -/
theorem out_simRealWXF [DecidableEq Out] {fr : Set (WLoc W)}
    (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb) :
    (simRealWXF r hC e).out = r.toCohRealization.out := by
  funext o
  have hst := ftState_simRealWXF r hC e (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toCohRealization.toShadow.state (Ws.ftN G + 2)
  set g := CompiledEC.grp W X Eb
  set rdy : (W → (X → F2) × (X → Eb)) → W → F2 := fun y w => Wc.rd (Ws.bit w) (y w).1 with hrdy
  set f : (W → (X → F2) × (X → Eb)) → ℝ := fun y => (N (g.symm y) (g.symm y)).re with hf
  change ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) *
      (simRealWXF r hC e).ftState (n + 2) * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q)
      (x, q)).re =
    ∑ σ with Ws.read (fun w => Wc.rd (Ws.bit w) fun x => σ (w, x)) = o,
      ∑ e', (N (σ, e') (σ, e')).re
  rw [hst]
  have step1 : ∀ x, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) * N.submatrix g.symm g.symm *
      (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q)).re =
      ∑ y with rdy y = x, f y := by
    intro x
    rw [← Complex.re_sum, sum_fDec_codeE_conj_apply, Complex.re_sum]
    rfl
  calc ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) *
        N.submatrix g.symm g.symm * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q)).re
      = ∑ x with Ws.read x = o, ∑ y with rdy y = x, f y :=
        Finset.sum_congr rfl fun x _ => step1 x
    _ = ∑ y with Ws.read (rdy y) = o, f y := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun y => Ws.read (rdy y) = o)
          (t := univ.filter fun x => Ws.read x = o) (g := rdy)
          (fun y hy => by simpa using hy)]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
        have hx' := (mem_filter.1 hx).2
        exact ⟨fun h => ⟨h ▸ hx', h⟩, fun h => h.2⟩
    _ = ∑ p : (W × X → F2) × (W × X → Eb),
          if Ws.read (fun w => Wc.rd (Ws.bit w) fun x => p.1 (w, x)) = o then
            (N p p).re else 0 := by
        rw [Finset.sum_filter, ← g.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [hf, hrdy, Equiv.symm_apply_apply]
        rfl
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp

end Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (Ws : WSpec W n Out)
  (G : WGad W X) (Wc : WCode X Rb) {dom : Set (WLoc W)} (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit with two codes and the circuit form one level of a tower with
fragile gadget locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): every realization
of the compiled circuit with block-local faults confined to `F'`, the other locations ideal up
to operators diagonal in the data they read, has the outcome distribution of such a
realization of the circuit with faults confined to the locations whose exRec has more than
`t` faults or whose gadget, if the location is fragile, has a fault. -/
noncomputable def cohLevelDF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) :
    CohLevelF (Ws.ft G Wc hG hdom).circuit (Ws.ft G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  CohLevelF.ofWitness (FTIx.emb Ws.supp G.N G.M) (Ws.fragOf G fr) Ws.gateLocal fun {F'} r => by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.env_trace
    exact ⟨{ Y := (X → F2) × (X → r.Eb)
             Rb := Rb × (X → r.Eb)
             P := simPWXF r.real fr f t
             dec_local := fun _ _ hM => BlockCode.isBlockLocal_fDec_conj _ hM
             correct := BlockCode.mbSimCohXF_correctL _ _ (Layout.ofUses_fedOrFresh _)
               (place1_filt_mul_sigma0W r.real f) fun j u g =>
                 (Ws.kind j).clProj_mul_fam_mem_span (Ws.ok j) u g
             real := simRealWXF r.real hC f
             out_eq := out_simRealWXF r.real hC f }⟩

omit [Fintype Out] in
/-- The layout of the level with fragile locations is that of the compiled circuit. -/
theorem cohLevelDF_e {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) :
    (Ws.cohLevelDF G Wc hG hdom hC).e = FTIx.emb Ws.supp G.N G.M :=
  rfl

omit [Fintype Out] in
/-- The fragile gadget locations of the level are those of the fragile locations. -/
theorem cohLevelDF_frag {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) :
    (Ws.cohLevelDF G Wc hG hdom hC).frag = Ws.fragOf G fr :=
  rfl

end WSpec

end HilbertMB
