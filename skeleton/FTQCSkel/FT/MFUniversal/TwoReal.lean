/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.TwoCompile
import FTQCSkel.FT.MFUniversal.TwoExRec

/-!
# Realizations of the compiled circuit with two codes as realizations of `FT(C)`

A realization of the compiled circuit `WSpec.ft` with block-local faults and coherently ideal
locations (Gottesman, Section 15.3.1) is a realization of the simulation `FT(C)` of the
circuit by the two codes (`BlockCode.mbSimCoh`): the gadget of a location is the composition
of its `M + 1` locations, the EC gadget of a link the composition of its `N` locations; by the
correctness of the gadgets (`WGad.Correct`) they satisfy the gadget properties up to the
labels, with as many faults as faulty locations.

## Main definitions

* `WSpec.gadKW`, `WSpec.ecKW`: the gadgets as compositions of locations, grouped by block.
* `WSpec.sigma0W`: the decoded initial state of the syndromes and environments.
* `WSpec.simPW`, `WSpec.simRealW`: the simulation and its realization.

## Main statements

* `WSpec.gadKW_adm`, `WSpec.ecKW_adm`: the gadget properties of the compositions.
* `WSpec.place1_filt_mul_sigma0W`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.5, 10.6, 10.10, 10.11, 10.17,
10.18, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : WCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ft G Wc hG hdom).circuit.CohLocalRealization (Ws.ft G Wc hG hdom).supp Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locRW : ℕ → KFam ((W × X → F2) × (W × X → Eb)) :=
  r.toCohRealization.toShadow.locN

-- SKEL unit=g15.mt_real size=S route=as locRG_posG: locEq_symm_val, locN at an index below ftN + 2
/-- The location numbered `start v + s` of the realization is the location of the slot `s`. -/
theorem locRW_pos (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) {m : ℕ}
    (hm : m = FTIx.start Ws.supp G.N G.M v + FTIx.slotE Ws.supp G.N G.M v s) :
    locRW r m = r.loc (FTIx.pos Ws.supp G.N G.M v s) := by
  sorry

/-- **The gadget of the location `j`**: the composition of its `M + 1` locations, grouped by
block. -/
noncomputable def gadKW (j : Fin (n + 2)) : KFam (W → (X → F2) × (X → Eb)) :=
  DepthOne.kReindex (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M j) (G.M + 1))

/-- **The EC gadget of the link `k`**: the composition of its `N` locations, grouped by
block. -/
noncomputable def ecKW (k : Ws.Lk) : KFam (W → (X → F2) × (X → Eb)) :=
  DepthOne.kReindex (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRW r) (FTIx.ecStart Ws.supp G.N G.M k) G.N)

theorem isTP_gadKW (j : Fin (n + 2)) : (gadKW r j).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

theorem isTP_ecKW (k : Ws.Lk) : (ecKW r k).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

variable {t : ℕ}

-- SKEL unit=g15.mt_real size=L route=hC.gad at a0 = start j, F the faulty slots; emb_pos
/-- **The gadget of every location satisfies the GPP and the GCP up to the labels** for the
codes of the wires with the environments in the syndrome registers, with as many faults as
faulty locations of the gadget. -/
theorem gadKW_adm (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) (j : Fin (n + 2))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (Wc.codeE Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  sorry

-- SKEL unit=g15.mt_real size=L route=as ecKG_adm: res_chain, resK, spanLE_map_liftK, hC.ec
/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_adm (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) (k : Ws.Lk)
    (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      (Wc.codeE Ws.bit e (Ws.lay.lblk k)).IsECb t N'
        (ecFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) k).card := by
  sorry

variable (W X Rb Eb) in
/-- The syndromes and environments of the blocks as the syndromes of all blocks and the
environments of all wires. -/
def synEnvW : (W → Rb × (X → Eb)) ≃ (W → Rb) × (W × X → Eb) where
  toFun u := (fun w => (u w).1, fun p => (u p.1).2 p.2)
  invFun p w := (p.1 w, fun x => p.2 (w, x))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The decoded initial state of the syndromes and environments**: trivial syndromes, the
environments in the initial state of the realization. -/
noncomputable def sigma0W : Matrix (W → Rb × (X → Eb)) (W → Rb × (X → Eb)) ℂ :=
  (vecMulVec (Pi.single (fun w => (Ws.codes Wc w).zero) (1 : ℂ))
      (star (Pi.single (fun w => (Ws.codes Wc w).zero) (1 : ℂ))) ⊗ₖ r.env).submatrix
    (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)

theorem sigma0W_psd : (sigma0W r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).submatrix _

theorem sigma0W_trace : (sigma0W r).trace = 1 := by
  rw [sigma0W, DepthOne.trace_submatrix_equiv, trace_kronecker, r.env_trace, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

-- SKEL unit=g15.mt_real size=M route=envExt filt = filt ⊗ 1; filt_zero; entrywise through synEnvW
/-- The filter of zero syndrome on any block fixes the decoded initial state. -/
theorem place1_filt_mul_sigma0W (e : W × X → Eb) (w : W) :
    BlockCode.place1 w ((Wc.codeE Ws.bit e w).filt 0) * sigma0W r = sigma0W r := by
  sorry

/-- **The fault-tolerant simulation `FT(C)` of the circuit by the two codes**, with the
environments of the wires carried in the syndrome registers, the initial syndrome state of the
realization, EC gadgets satisfying the ECRP and ECCP and gadgets satisfying the GPP and the GCP
up to the labels, for at most `t` faults. -/
noncomputable def simPW (e : W × X → Eb) (t : ℕ) :
    MBSim Ws.circuit.shadow Ws.lay (fun _ : W => (X → F2) × (X → Eb)) (W → Rb × (X → Eb))
      (Fin G.N) (Fin (G.M + 1)) :=
  BlockCode.mbSimCoh (Wc.codeE Ws.bit e) Ws.circuit Ws.lay t (Fin G.N) (Fin (G.M + 1))
    (sigma0W r) (sigma0W_psd r) (sigma0W_trace r)

/-- **The realization of the noisy `FT(C)` given by a realization of the compiled circuit**
with block-local faults and coherently ideal locations: the gadget of a location is the
composition of its `M + 1` locations, the EC gadget of a link the composition of its `N`
locations. -/
noncomputable def simRealW (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) :
    (simPW r e t).Realization (F'.map (FTIx.emb Ws.supp G.N G.M)) where
  ec := ecKW r
  gad := gadKW r
  ec_adm k := ⟨isTP_ecKW r k, ecKW_adm r hC e k⟩
  gad_adm j := ⟨isTP_gadKW r j, gadKW_adm r hC e j⟩

end WSpec

end HilbertMB
