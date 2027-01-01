/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Real
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragSim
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
* `WSpec.simPWXF`, `WSpec.simRealWXF`: the simulation and its realization.
* `WSpec.cohLevelOf`: the level for any two codes and any readout of the compiled circuit that
  the decoder respects; `WSpec.cohLevelDF`: the level for two codes that can both be read.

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

/-- **The gadgets are correct for the codes `Cc` with at most `t` faults, those of the
fragile locations `fr` without faults** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18
with Sections 13.5, 15.3.1): as `WGad.CorrectD` for the EC gadgets and for the gadgets of the
locations of `dom` outside `fr`; the chain of the locations of the gadget of a location of
`fr`, all of them ideal up to operators diagonal in the bits they read, satisfies the GPP and
the GCP up to the labels without fault. -/
structure CorrectDF {Rb : Type} [Fintype Rb] [DecidableEq Rb]
    (Cc : Bool → BlockCode (X → F2) F2 Rb) (bit : W → Bool) (dom fr : Set (WLoc W))
    (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Cc b).envExt (X → Eb) e₀).IsECd t ((KFam.chain f a0 G.N).op p) F.card ∧
      (b = false →
        ((Cc b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card)
  gad : ∀ k ∈ dom, k ∉ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (envCodes Cc bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card
  gad0 : ∀ k ∈ dom, k ∈ fr → ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (envCodes Cc bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) 0

variable {G} in
/-- Gadgets correct with at most `t` faults are correct with any set of fragile locations. -/
theorem CorrectD.correctDF {Rb : Type} [Fintype Rb] [DecidableEq Rb] {R : Bool → Prop}
    {Wc : WCode X Rb R}
    {bit : W → Bool} {dom : Set (WLoc W)} {t : ℕ} (h : G.CorrectD Wc bit dom t)
    (fr : Set (WLoc W)) : G.CorrectDF Wc.code bit dom fr t where
  ec := h.ec
  gad k hk _ _ _ _ e f a0 F h1 h2 p := h.gad k hk e f a0 F h1 h2 p
  gad0 k hk _ _ _ _ e f a0 h1 h2 p := h.gad k hk e f a0 ∅ h1 (fun l hl _ => h2 l hl) p

end WGad

namespace WSpec

section Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X}
  {Cc : Bool → BlockCode (X → F2) F2 Rb} {rd : (W × X → F2) → Out}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ftOf G Cc rd hG hdom).circuit.CohLocalRealization
    (Ws.ftOf G Cc rd hG hdom).supp Eb F')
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
theorem gadKW_admF {fr : Set (WLoc W)} (hC : G.CorrectDF Cc Ws.bit dom fr t) (e : W × X → Eb)
    (j : Fin (n + 2))
    (hd : Disjoint (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j) (Ws.fragOf G fr j))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (envCodes Cc Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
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
    exact cohIdealOn_loc_posW r j _ fun hp => hF ((FTIx.mem_gadFaults_map _ _ _ F' j _).2 hp)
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
theorem ecKW_admXF {fr : Set (WLoc W)} (hC : G.CorrectDF Cc Ws.bit dom fr t) (e : W × X → Eb)
    (k : Ws.Lk) (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      BlockCode.IsECx (envCodes Cc Ws.bit e) Ws.bit (Ws.lay.lblk k) t N'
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
      have h := cohIdealOn_loc_posW r _ _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, hl⟩,
        (FTIx.mem_ecFaults_map _ _ _ F' k _).2 hp, rfl⟩)
      rwa [slotKind_ecW] at h) p'
  rw [card_map] at hEC
  exact ⟨_, (CompiledEC.eq_place1_res hs g0).trans (congrArg (BlockCode.place1 w) hres), hEC⟩

/-- **The fault-tolerant simulation `FT(C)` of the circuit by the two codes, with fragile
locations** (Gottesman, Lemma 14.5 with Sections 13.5, 15.3.1): the gadgets are correct up to
the labels, the EC gadgets of the bits up to phases, the gadgets of the fragile locations `fr`
without faults only. -/
noncomputable def simPWXF (fr : Set (WLoc W)) (e : W × X → Eb) (t : ℕ) :
    MBSim Ws.circuit.shadow Ws.lay (fun _ : W => (X → F2) × (X → Eb)) (W → Rb × (X → Eb))
      (Fin G.N) (Fin (G.M + 1)) :=
  BlockCode.mbSimCohXF (envCodes Cc Ws.bit e) Ws.bit Ws.circuit Ws.lay t (Fin G.N) (Fin (G.M + 1))
    (Ws.fragOf G fr) (sigma0W r) (sigma0W_psd r) (sigma0W_trace r)

/-- **The realization of the noisy `FT(C)` with fragile locations given by a realization of
the compiled circuit** with block-local faults and coherently ideal locations. -/
noncomputable def simRealWXF {fr : Set (WLoc W)} (hC : G.CorrectDF Cc Ws.bit dom fr t)
    (e : W × X → Eb) :
    (simPWXF r fr e t).Realization (F'.map (FTIx.emb Ws.supp G.N G.M)) where
  ec := ecKW r
  gad := gadKW r
  ec_adm k := ⟨isTP_ecKW r k, ecKW_admXF r hC e k⟩
  gad_adm j := ⟨isTP_gadKW r j, suppOn_gadKW r j, gadKW_admF r hC e j⟩

/-- **The state of `FT(C)` with fragile locations after the first `v` locations of the circuit
is the state of the compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealWXF {fr : Set (WLoc W)} (hC : G.CorrectDF Cc Ws.bit dom fr t)
    (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealWXF r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm :=
  FTIx.ftState_eq (locRW r) _ _ (conj_fDec_initState r e) (fun _ => rfl) fun _ => rfl

/-- **The outcome distribution of the noisy `FT(C)` with fragile locations is that of the
compiled circuit**, if the decoder of the blocks maps a basis state to logical basis states with
the outcome of the compiled circuit only: decoding the final state of `FT(C)` and reading out the
logical wires is reading out the wires of the next level. -/
theorem out_simRealWXF [DecidableEq Out] {fr : Set (WLoc W)}
    (hrd : ∀ (x : W → F2) (q : W → Rb) (σ : W × X → F2),
      (∀ w, (Cc (Ws.bit w)).D (x w, q w) (fun j => σ (w, j)) ≠ 0) → rd σ = Ws.read x)
    (hC : G.CorrectDF Cc Ws.bit dom fr t) (e : W × X → Eb) :
    (simRealWXF r hC e).out = r.toCohRealization.out := by
  rw [r.toCohRealization.out_eq_readout]
  funext o
  have hst := ftState_simRealWXF r hC e (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toCohRealization.toShadow.state (Ws.ftN G + 2)
  set g := CompiledEC.grp W X Eb
  change ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (envCodes Cc Ws.bit e) *
      (simRealWXF r hC e).ftState (n + 2) * (BlockCode.fDec (envCodes Cc Ws.bit e))ᴴ) (x, q)
      (x, q)).re = ∑ σ with rd σ = o, ∑ e', (N (σ, e') (σ, e')).re
  rw [hst]
  have h := congrArg Complex.re (sum_conj_read (BlockCode.fDec_isometry (envCodes Cc Ws.bit e))
    (read := Ws.read) (rd := fun y => rd fun p => (y p.1).1 p.2)
    (fun x q y h => hrd x (fun w => (q w).1) _ fun w =>
      left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 h w (mem_univ w)))
    (N.submatrix g.symm g.symm) o)
  simp only [Complex.re_sum] at h
  rw [h, Finset.sum_filter, ← g.sum_comp, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  have e1 : ∀ e' : W × X → Eb, (rd fun p => (g (σ, e') p.1).1 p.2) = rd σ := fun _ => rfl
  simp only [e1]
  split_ifs <;> simp

end Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (Ws : WSpec W n Out)
  (G : WGad W X) {dom : Set (WLoc W)} (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit and the circuit form one level of a tower with fragile gadget
locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5), for any codes `Cc` of a qubit and of
a bit and any readout `rd` of the compiled circuit that the decoder respects: every realization
of the compiled circuit with block-local faults confined to `F'`, the other locations ideal up
to operators diagonal in the data they read, has the outcome distribution of such a
realization of the circuit with faults confined to the locations whose exRec has more than
`t` faults or whose gadget, if the location is fragile, has a fault. -/
noncomputable def cohLevelOf (Cc : Bool → BlockCode (X → F2) F2 Rb) (rd : (W × X → F2) → Out)
    {fr : Set (WLoc W)}
    (hrd : ∀ (x : W → F2) (q : W → Rb) (σ : W × X → F2),
      (∀ w, (Cc (Ws.bit w)).D (x w, q w) (fun j => σ (w, j)) ≠ 0) → rd σ = Ws.read x)
    (hC : G.CorrectDF Cc Ws.bit dom fr t) :
    CohLevelF (Ws.ftOf G Cc rd hG hdom).isClassical (Ws.ftOf G Cc rd hG hdom).supp Ws.isClassical
      Ws.lay t (Fin G.N) (Fin (G.M + 1)) :=
  CohLevelF.ofWitness _ _ (FTIx.emb Ws.supp G.N G.M) (Ws.fragOf G fr) Ws.gateLocal fun {F'} r => by
    obtain ⟨f⟩ := Matrix.nonempty_of_trace_eq_one _ r.real.env_trace
    exact ⟨{ Y := (X → F2) × (X → r.Eb)
             Rb := Rb × (X → r.Eb)
             P := simPWXF r.real fr f t
             dec_local := fun _ _ hM => BlockCode.isBlockLocal_fDec_conj _ hM
             correct := BlockCode.mbSimCohXF_correctL _ _ (Layout.ofUses_fedOrFresh _)
               (place1_filt_mul_sigma0W r.real f) fun j u g =>
                 (Ws.kind j).clProj_mul_fam_mem_span (Ws.ok j) u g
             real := simRealWXF r.real hC f
             out_eq := out_simRealWXF r.real hrd hC f }⟩

/-- **The compiled circuit with two codes and the circuit form one level of a tower with
fragile gadget locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): `WSpec.cohLevelOf`
for two codes and a circuit whose outcome depends only on the wires of the types whose code can be
decoded from a readout in the computational basis (`WCode.Read`). -/
noncomputable def cohLevelDFB {R : Bool → Prop} (Wc : WCode X Rb R) {fr : Set (WLoc W)}
    (hb : Ws.ReadsOn Wc.Read) (hC : G.CorrectDF Wc.code Ws.bit dom fr t) :
    CohLevelF (Ws.ft G Wc hG hdom).isClassical (Ws.ft G Wc hG hdom).supp Ws.isClassical Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  Ws.cohLevelOf G hG hdom Wc.code _ (fun _ _ _ h => hb _ _ fun w hw => hw _ _ _ (h w)) hC

/-- **The compiled circuit with two codes and the circuit form one level of a tower with
fragile gadget locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): `WSpec.cohLevelOf`
for two codes that can both be decoded from a readout in the computational basis. -/
noncomputable def cohLevelDF (Wc : WCode X Rb) {fr : Set (WLoc W)}
    (hC : G.CorrectDF Wc.code Ws.bit dom fr t) :
    CohLevelF (Ws.ft G Wc hG hdom).isClassical (Ws.ft G Wc hG hdom).supp Ws.isClassical Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  Ws.cohLevelDFB G hG hdom Wc
    (fun _ _ h => congrArg Ws.read (funext fun w => h w (Wc.reads _ trivial))) hC

end WSpec

end HilbertMB
