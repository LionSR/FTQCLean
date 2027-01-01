/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.Compile
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.ExRec
/-!
# Realizations of the compiled circuit with two codes as realizations of `FT(C)`

A realization of the compiled circuit `WSpec.ftOf` with block-local faults and coherently ideal
locations (Gottesman, Section 15.3.1) gives the gadgets of a simulation `FT(C)` of the circuit
by the two codes: the gadget of a location is the composition of its `M + 1` locations, the EC
gadget of a link the composition of its `N` locations, both acting on the blocks of their wires.
The codes and the readout of the compiled circuit are arbitrary.

## Main definitions

* `WSpec.gadKW`, `WSpec.ecKW`: the gadgets as compositions of locations, grouped by block.
* `WSpec.sigma0W`: the decoded initial state of the syndromes and environments.

## Main statements

* `WSpec.isBlockLocal_loc_posW`, `WSpec.cohIdealOn_loc_posW`: the locations of the gadgets.
* `WSpec.cohIdealOn_resK`: an ideal location restricted to the block it acts on.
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
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X}
  {Cc : Bool → BlockCode (X → F2) F2 Rb} {rd : (W × X → F2) → Out}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ftOf G Cc rd hG hdom).circuit.CohLocalRealization
    (Ws.ftOf G Cc rd hG hdom).supp Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locRW : ℕ → KFam ((W × X → F2) × (W × X → Eb)) :=
  r.toCohRealization.toShadow.locN

/-- The location numbered `start v + s` of the realization is the location of the slot `s`. -/
theorem locRW_pos (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) {m : ℕ}
    (hm : m = FTIx.start Ws.supp G.N G.M v + FTIx.slotE Ws.supp G.N G.M v s) :
    locRW r m = r.loc (FTIx.pos Ws.supp G.N G.M v s) :=
  FTIx.locN_pos r.toCohRealization.toShadow v s hm

/-- **The gadget of the location `j`**: the composition of its `M + 1` locations, grouped by
block. -/
noncomputable def gadKW (j : Fin (n + 2)) : KFam (W → (X → F2) × (X → Eb)) :=
  BlockCode.reindexFam (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M j) (G.M + 1))

/-- **The EC gadget of the link `k`**: the composition of its `N` locations, grouped by
block. -/
noncomputable def ecKW (k : Ws.Lk) : KFam (W → (X → F2) × (X → Eb)) :=
  BlockCode.reindexFam (CompiledEC.grp W X Eb).symm
    (KFam.chain (locRW r) (FTIx.ecStart Ws.supp G.N G.M k) G.N)

/-- The gadget of a location is trace preserving. -/
theorem isTP_gadKW (j : Fin (n + 2)) : (gadKW r j).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

/-- The EC gadget of a link is trace preserving. -/
theorem isTP_ecKW (k : Ws.Lk) : (ecKW r k).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

variable {t : ℕ}

/-- The location of the realization at a slot acts on the wires of the location of the slot. -/
theorem isBlockLocal_loc_posW (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (x : (r.loc (FTIx.pos Ws.supp G.N G.M v s)).idx) :
    IsBlockLocal ((r.loc (FTIx.pos Ws.supp G.N G.M v s)).op x) (Ws.slotKind G v s).supp := by
  rw [← Ws.ftKind_pos G]
  exact r.loc_local _ x

/-- The location of the realization at a slot outside the fault path is a coherently ideal
location of the location of the slot. -/
theorem cohIdealOn_loc_posW (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (hs : FTIx.pos Ws.supp G.N G.M v s ∉ F') :
    KFam.CohIdealOn (Ws.slotKind G v s).fam (r.loc (FTIx.pos Ws.supp G.N G.M v s)) := by
  rw [← Ws.ftKind_pos G]
  exact r.loc_ideal _ hs

omit [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] in
/-- The location `l` of the EC gadget of the link `k` is the location `l` of the EC gadget of
the code of the wire of `k`, placed on the block of the wire. -/
theorem slotKind_ecW (k : Ws.Lk) (l : Fin G.N) :
    Ws.slotKind G (Ws.lay.W.prod k) (Sum.inr (FTIx.segIdx Ws.supp k, l)) =
      (G.ec (Ws.bit (Ws.lay.lblk k)) l).map (Function.Embedding.sectR (Ws.lay.lblk k) X) := by
  change (G.ec (Ws.bit (Ws.lay.lblk (FTIx.seg Ws.supp _ (FTIx.segIdx Ws.supp k)))) l).map
    (Function.Embedding.sectR (Ws.lay.lblk (FTIx.seg Ws.supp _ (FTIx.segIdx Ws.supp k))) X) = _
  rw [FTIx.seg_segIdx]

omit [Fintype W] [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] [Fintype Eb]
  [DecidableEq Eb] in
/-- The restriction to the block `w` of a sum of operators of the next level is the sum of the
restrictions. -/
theorem res_gOp_sum {ι : Type} (s : Finset ι) (w : W) (g0 : W → (X → F2) × (X → Eb))
    (M : ι → Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    CompiledEC.res w g0 (CompiledEC.gOp (∑ a ∈ s, M a)) =
      ∑ a ∈ s, CompiledEC.res w g0 (CompiledEC.gOp (M a)) := by
  ext z z'
  simp only [CompiledEC.res, CompiledEC.gOp, of_apply, submatrix_apply, Matrix.sum_apply]

omit [Fintype Rb] [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] in
/-- **The restriction to the block `w` of a coherently ideal location of a channel placed on
the wires of the block** is a coherently ideal location of the channel. -/
theorem cohIdealOn_resK (w : W) (g0 : W → (X → F2) × (X → Eb)) {Gq : KFam (X → F2)}
    {K : KFam ((W × X → F2) × (W × X → Eb))}
    (h : KFam.CohIdealOn (liftK (Function.Embedding.sectR w X) Gq) K) :
    KFam.CohIdealOn Gq (CompiledEC.resK w g0 K) := by
  intro x
  obtain ⟨A, hA⟩ := h x
  refine ⟨fun a => Matrix.of fun u u' =>
    A a (CompiledEC.envLift w g0 u) (CompiledEC.envLift w g0 u'), ?_⟩
  change CompiledEC.res w g0 (CompiledEC.gOp (K.op x)) = _
  rw [hA, res_gOp_sum]
  exact Finset.sum_congr rfl fun a _ => CompiledEC.res_gOp_liftI_kron w g0 (Gq.op a) (A a)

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
  (vecMulVec (Pi.single (fun w => (Ws.codes Cc w).zero) (1 : ℂ))
      (star (Pi.single (fun w => (Ws.codes Cc w).zero) (1 : ℂ))) ⊗ₖ r.env).submatrix
    (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)

theorem sigma0W_psd : (sigma0W r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd).submatrix _

theorem sigma0W_trace : (sigma0W r).trace = 1 := by
  rw [sigma0W, DepthOne.trace_submatrix_equiv, trace_kronecker, r.env_trace, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

omit [DecidableEq X] [Fintype Rb] [Fintype Eb] in
/-- An operator on the syndrome register of one block, with the identity on the environments of
its wires, read through `synEnvW`. -/
theorem place1_kronecker_one_synEnvW (w : W) (N : Matrix Rb Rb ℂ) :
    BlockCode.place1 w (N ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ)) =
      (BlockCode.place1 w N ⊗ₖ (1 : Matrix (W × X → Eb) (W × X → Eb) ℂ)).submatrix
        (synEnvW W X Rb Eb) (synEnvW W X Rb Eb) := by
  rw [DepthOne.place1_kronecker_one]
  ext σ τ
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  congr 1
  refine if_congr ⟨fun h => funext fun p => ?_, fun h => funext fun c => funext fun x => ?_⟩
    rfl rfl
  · exact congrFun (congrFun h p.1) p.2
  · exact congrFun h (c, x)

/-- An operator on one block fixing the basis vector `z w` of the block fixes the basis vector
`z` of all blocks. -/
theorem place1_mulVec_single (w : W) (z : W → Rb) {N : Matrix Rb Rb ℂ}
    (hN : N *ᵥ Pi.single (z w) 1 = Pi.single (z w) 1) :
    BlockCode.place1 w N *ᵥ Pi.single z (1 : ℂ) = Pi.single z 1 := by
  funext σ
  have h := congrFun hN (σ w)
  simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h ⊢
  rw [CompiledEC.place1_apply, h]
  by_cases hσ : σ = z
  · subst hσ
    simp
  · rw [ite_eq_right hσ]
    split_ifs with hc hw
    · exact absurd (funext fun c => by
        by_cases hcw : c = w
        · exact hcw ▸ hw
        · exact hc c hcw) hσ
    · rfl
    · rfl

/-- The filter of zero syndrome on any block fixes the decoded initial state. -/
theorem place1_filt_mul_sigma0W (e : W × X → Eb) (w : W) :
    BlockCode.place1 w ((envCodes Cc Ws.bit e w).filt 0) * sigma0W r = sigma0W r := by
  have hf : (envCodes Cc Ws.bit e w).filt 0 =
      (Cc (Ws.bit w)).filt 0 ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ) :=
    rfl
  rw [hf, place1_kronecker_one_synEnvW, sigma0W, submatrix_mul_equiv]
  refine congrArg (fun M : Matrix ((W → Rb) × (W × X → Eb)) ((W → Rb) × (W × X → Eb)) ℂ =>
    M.submatrix (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)) ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_vecMulVec, place1_mulVec_single w
    (fun c => (Ws.codes Cc c).zero) ((Cc (Ws.bit w)).filt_zero 0)]

end WSpec

end HilbertMB
