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

-- SKEL unit=g15.mx_real size=M route=chain of block-local ops (isBlockLocal_loc_posW, gad_supp)
/-- **The gadget of every location acts on the blocks of its wires**, whatever its faults. -/
theorem suppOn_gadKW (j : Fin (n + 2)) : SuppOn (gadKW r j) (Ws.supp j) := by
  sorry

-- SKEL unit=g15.mx_real size=M route=as gadKW_admD; fragile kind: no fault in the gadget, gad0
/-- **The gadget of every location none of whose fragile locations is faulty satisfies the
GPP and the GCP up to the labels**, with as many faults as faulty locations of the gadget. -/
theorem gadKW_admF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb)
    (j : Fin (n + 2))
    (hd : Disjoint (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j) (Ws.fragOf G fr j))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (Wc.codeE Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  sorry

-- SKEL unit=g15.mx_real size=S route=copy of ecKW_admX, which uses the clause ec only
/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_admXF {fr : Set (WLoc W)} (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb)
    (k : Ws.Lk) (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      BlockCode.IsECx (Wc.codeE Ws.bit e) Ws.bit (Ws.lay.lblk k) t N'
        (ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k).card := by
  sorry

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

-- SKEL unit=g15.mx_real size=M route=copy of initState_simPWX, ftState_simRealWX, out_simRealWX
/-- **The outcome distribution of the noisy `FT(C)` with fragile locations is that of the
compiled circuit**: decoding the final state of `FT(C)` and reading out the logical wires is
reading out the wires of the next level and decoding every block classically. -/
theorem out_simRealWXF [DecidableEq Out] {fr : Set (WLoc W)}
    (hC : G.CorrectDF Wc Ws.bit dom fr t) (e : W × X → Eb) :
    (simRealWXF r hC e).out = r.toCohRealization.out := by
  sorry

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
