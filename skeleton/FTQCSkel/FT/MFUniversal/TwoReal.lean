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

/-- The location numbered `start v + s` of the realization is the location of the slot `s`. -/
theorem locRW_pos (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) {m : ℕ}
    (hm : m = FTIx.start Ws.supp G.N G.M v + FTIx.slotE Ws.supp G.N G.M v s) :
    locRW r m = r.loc (FTIx.pos Ws.supp G.N G.M v s) := by
  have hlt : m < Ws.ftN G + 2 := by
    rw [hm, ← FTIx.locEq_symm_val]
    exact (FTIx.pos Ws.supp G.N G.M v s).isLt
  have hp : (⟨m, hlt⟩ : Fin (Ws.ftN G + 2)) = FTIx.pos Ws.supp G.N G.M v s :=
    Fin.ext (hm.trans (FTIx.locEq_symm_val _ _ _ v s).symm)
  rw [← hp]
  simp only [locRW, StripCircuit.Realization.locN, hlt, dite_true]
  rfl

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

/-- The gadget of a location is trace preserving. -/
theorem isTP_gadKW (j : Fin (n + 2)) : (gadKW r j).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

/-- The EC gadget of a link is trace preserving. -/
theorem isTP_ecKW (k : Ws.Lk) : (ecKW r k).IsTP :=
  DepthOne.isTP_kReindex _ (KFam.isTP_chain r.toCohRealization.toShadow.isTP_locN _ _)

variable {t : ℕ}

omit [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] in
/-- The location of the compiled circuit of a slot is the location of the slot. -/
theorem ftKind_posW (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v) :
    Ws.ftKind G (FTIx.pos Ws.supp G.N G.M v s) = Ws.slotKind G v s := by
  change Ws.slotKind G (FTIx.locEq Ws.supp G.N G.M (FTIx.pos Ws.supp G.N G.M v s)).1
    (FTIx.locEq Ws.supp G.N G.M (FTIx.pos Ws.supp G.N G.M v s)).2 = _
  rw [FTIx.locEq_pos]

/-- The location of the realization at a slot acts on the wires of the location of the slot. -/
theorem isBlockLocal_loc_posW (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (x : (r.loc (FTIx.pos Ws.supp G.N G.M v s)).idx) :
    IsBlockLocal ((r.loc (FTIx.pos Ws.supp G.N G.M v s)).op x) (Ws.slotKind G v s).supp := by
  rw [← ftKind_posW]
  exact r.loc_local _ x

/-- The location of the realization at a slot outside the fault path is a coherently ideal
location of the location of the slot. -/
theorem cohIdealOn_loc_posW (v : Fin (n + 2)) (s : FTIx.Slot Ws.supp G.N G.M v)
    (hs : FTIx.pos Ws.supp G.N G.M v s ∉ F') :
    KFam.CohIdealOn (Ws.slotKind G v s).fam (r.loc (FTIx.pos Ws.supp G.N G.M v s)) := by
  rw [← ftKind_posW]
  exact r.loc_ideal _ hs

/-- **The gadget of every location satisfies the GPP and the GCP up to the labels** for the
codes of the wires with the environments in the syndrome registers, with as many faults as
faulty locations of the gadget. -/
theorem gadKW_adm (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) (j : Fin (n + 2))
    (a : (gadKW r j).idx) :
    BlockCode.IsGaCoh (Wc.codeE Ws.bit e) t (Ws.supp j) (Ws.circuit.gate j) ((gadKW r j).op a)
      (gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j).card := by
  set Fs := gadFaults (F'.map (FTIx.emb Ws.supp G.N G.M)) j
  have hpos : ∀ l (hl : l ≤ G.M), locRW r (FTIx.start Ws.supp G.N G.M j + l) =
      r.loc (FTIx.pos Ws.supp G.N G.M j (Sum.inl ⟨l, Nat.lt_succ_of_le hl⟩)) :=
    fun l hl => locRW_pos r j _ (by rw [FTIx.slotE_inl])
  have h := hC.gad (Ws.kind j) (hdom j) e (locRW r) (FTIx.start Ws.supp G.N G.M j)
    (Fs.map Fin.valEmbedding) (fun l hl => by
      rw [hpos l hl]
      exact isBlockLocal_loc_posW r j _) (fun l hl hF => by
      rw [hpos l hl]
      refine cohIdealOn_loc_posW r j _ fun hp => hF (Finset.mem_map.2 ⟨⟨l, by omega⟩, ?_, rfl⟩)
      simp only [Fs, gadFaults, mem_filter, mem_univ, true_and]
      have h := Finset.mem_map_of_mem (FTIx.emb Ws.supp G.N G.M) hp
      rwa [FTIx.emb_pos] at h) a
  rwa [card_map] at h

omit [Fintype X] [DecidableEq X] [Fintype Rb] [DecidableEq Rb] in
/-- The location `l` of the EC gadget of the link `k` in the compiled circuit is the location
`l` of the EC gadget of `k` in `FT(C)`. -/
theorem emb_pos_ecW (k : Ws.Lk) (l : Fin G.N) :
    FTIx.emb Ws.supp G.N G.M (FTIx.pos Ws.supp G.N G.M (Ws.lay.W.prod k)
      (Sum.inr (FTIx.segIdx Ws.supp k, l))) = DagExRec.Site.ec k l := by
  rw [FTIx.emb_pos]
  change DagExRec.Site.ec (FTIx.seg Ws.supp (Ws.lay.W.prod k) (FTIx.segIdx Ws.supp k)) l = _
  rw [FTIx.seg_segIdx]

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

/-- **The EC gadget of every link acts on the block of its wire and satisfies the ECRP and
ECCP** of the code of the wire with the environments in the syndrome register, with as many
faults as faulty locations of the gadget. -/
theorem ecKW_adm (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) (k : Ws.Lk)
    (a : (ecKW r k).idx) :
    ∃ N', (ecKW r k).op a = BlockCode.place1 (Ws.lay.lblk k) N' ∧
      (Wc.codeE Ws.bit e (Ws.lay.lblk k)).IsECb t N'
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
    BlockCode.place1 w ((Wc.codeE Ws.bit e w).filt 0) * sigma0W r = sigma0W r := by
  have hf : (Wc.codeE Ws.bit e w).filt 0 =
      (Wc.code (Ws.bit w)).filt 0 ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ) :=
    rfl
  rw [hf, place1_kronecker_one_synEnvW, sigma0W, submatrix_mul_equiv]
  refine congrArg (fun M : Matrix ((W → Rb) × (W × X → Eb)) ((W → Rb) × (W × X → Eb)) ℂ =>
    M.submatrix (synEnvW W X Rb Eb) (synEnvW W X Rb Eb)) ?_
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_vecMulVec, place1_mulVec_single w
    (fun c => (Ws.codes Wc c).zero) ((Wc.code (Ws.bit w)).filt_zero 0)]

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
