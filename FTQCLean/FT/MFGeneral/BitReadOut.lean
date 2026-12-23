/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.BitReadReal
/-!
# One level of the tower for circuits read from their bits (Sections 13.5, 15.3.1)

The noisy compiled circuit `WSpec.ftB` has the outcome distribution of the fault-tolerant
simulation of the circuit, if the outcome of the circuit depends on its bits only; so the two
circuits form one level of a tower with fragile gadget locations, for any code of the qubits,
any code of the bits that is read classically, and any number `t` of faults.

## Main definitions

* `WSpec.cohLevelDFB`: one level of the tower.

## Main statements

* `WSpec.sum_fDec_codeEB_conj_read`: the outcome distribution of a decoded state.
* `WSpec.out_simRealWXFB`: the outcome distribution of the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.5, 15.3.1 (pp. 286–291), Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WSpec

section Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : BCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ftB G Wc hG hdom).circuit.CohLocalRealization (Ws.ftB G Wc hG hdom).supp Eb F') {t : ℕ}

variable (Ws Wc) in
/-- **The decoder of the blocks with environments** is the decoder of the blocks without
environments times the identity on the environments of all blocks. -/
theorem fDec_codeEB (e : W × X → Eb) :
    BlockCode.fDec (Wc.codeEB Ws.bit e) =
      (BlockCode.fDec (Ws.codesB Wc) ⊗ₖ (1 : Matrix (W → X → Eb) (W → X → Eb) ℂ)).submatrix
        (EnvCode.eD W (X → Eb) F2 Rb) (EnvCode.eP W (X → F2) (X → Eb)) := by
  ext ⟨x, q⟩ f
  change ∏ w, ((Wc.code (Ws.bit w)).D ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ))
    ((x w, (q w).1), (q w).2) (f w) = _
  simp only [submatrix_apply, kroneckerMap_apply, EnvCode.one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**,
grouped by block: the encoded input with trivial syndromes, the environments as in the
realization. -/
theorem initState_simPWXFB (fr : Set (WLoc W)) (e : W × X → Eb) (t : ℕ) :
    (simPWXFB r fr e t).initState =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm := by
  set v : (W → F2) × (W → Rb) → ℂ := fun p =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codesB Wc w).zero) then 1 else 0 with hv
  set envC : Matrix (W → X → Eb) (W → X → Eb) ℂ :=
    Matrix.of fun u u' => r.env (fun p => u p.1 p.2) (fun p => u' p.1 p.2) with henvC
  have h1 : vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0WB r =
      (vecMulVec v (star v) ⊗ₖ envC).submatrix (EnvCode.eD W (X → Eb) F2 Rb)
        (EnvCode.eD W (X → Eb) F2 Rb) := by
    have e1 : ∀ (x : W → F2) (q : W → Rb × (X → Eb)), EnvCode.eD W (X → Eb) F2 Rb (x, q) =
        ((x, fun w => (q w).1), fun w => (q w).2) := fun _ _ => rfl
    have e2 : ∀ q : W → Rb × (X → Eb),
        synEnvW W X Rb Eb q = (fun w => (q w).1, fun p => (q p.1).2 p.2) := fun _ => rfl
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0WB, kroneckerMap_apply, submatrix_apply, vecMulVec_apply, Pi.star_apply,
      star_mul', hv, henvC, Pi.single_apply, of_apply, e1, e2]
    split_ifs <;> simp [mul_comm]
  have h2 : (BlockCode.fDec (Ws.codesB Wc))ᴴ * vecMulVec v (star v) *
      BlockCode.fDec (Ws.codesB Wc) =
      vecMulVec ((BlockCode.fDec (Ws.codesB Wc))ᴴ *ᵥ v)
        (star ((BlockCode.fDec (Ws.codesB Wc))ᴴ *ᵥ v)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  change (BlockCode.fDec (Wc.codeEB Ws.bit e))ᴴ *
    (vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0WB r) * BlockCode.fDec (Wc.codeEB Ws.bit e) = _
  rw [h1, fDec_codeEB, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h2]
  rfl

/-- The state after `a + m` locations is the chain of the `m` locations after `a` applied to the
state after `a` locations. -/
theorem state_addWB (a m : ℕ) :
    r.toCohRealization.toShadow.state (a + m) =
      (KFam.chain (locRWB r) a m).app (r.toCohRealization.toShadow.state a) := by
  rw [StripCircuit.Realization.state, StripCircuit.Realization.state, KFam.app_chain_add,
    zero_add]

/-- The gadget of `j` acts as the stretch of the compiled circuit of its locations. -/
theorem gadKW_appB (j : Fin (n + 2))
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    (gadKWB r j).app (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRWB r) (FTIx.start Ws.supp G.N G.M j) (G.M + 1)).app Y).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm :=
  DepthOne.app_kReindex _ _ _

/-- The EC gadget of `k` acts as the stretch of the compiled circuit of its locations. -/
theorem ecKW_appB (k : Ws.Lk)
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    (ecKWB r k).app (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRWB r) (FTIx.ecStart Ws.supp G.N G.M k) G.N).app Y).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm :=
  DepthOne.app_kReindex _ _ _

/-- **The EC gadgets of the links leaving `v`, in the order of the compiled circuit**, act as the
corresponding stretch of the compiled circuit. -/
theorem app_listComp_segLWB (v : Fin (n + 2))
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    ∀ m ≤ FTIx.cnt Ws.supp v,
      (KFam.listComp (((FTIx.segL Ws.supp v).take m).reverse.map (ecKWB r))).app
        (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRWB r) (FTIx.start Ws.supp G.N G.M v + (G.M + 1)) (G.N * m)).app
        Y).submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    simp [KFam.listComp, KFam.chain, KFam.app_one]
  | m + 1, hm => by
    have hlt : m < (FTIx.segL Ws.supp v).length := by rw [FTIx.length_segL]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, KFam.listComp,
      KFam.app_comp, app_listComp_segLWB v Y m (by omega)]
    have hseg : (FTIx.segL Ws.supp v)[m] = FTIx.seg Ws.supp v ⟨m, by omega⟩ := rfl
    rw [hseg, ecKW_appB, FTIx.ecStart_seg, show G.N * (m + 1) = G.N * m + G.N by ring,
      KFam.app_chain_add]

/-- **The state of `FT(C)` with fragile locations after the first `v` locations of the circuit
is the state of the compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealWXFB {fr : Set (WLoc W)} (hC : G.CorrectDFB Wc Ws.bit dom fr t)
    (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealWXFB r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simPWXFB]
    simp [FTIx.start, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simRealWXFB hC e v (by omega)]
    have hcomm : (simRealWXFB r hC e).Comm (MBSim.outL Ws.lay ⟨v, hlt⟩) :=
      (simRealWXFB r hC e).comm_of_live (v := v + 1) fun k hk =>
        Ws.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simRealWXFB r hC e).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
    change (KFam.listComp ((FTIx.outs Ws.supp ⟨v, hlt⟩).toList.map (ecKWB r))).app
      ((gadKWB r ⟨v, hlt⟩).app _) = _
    rw [gadKW_appB]
    have hl := app_listComp_segLWB r ⟨v, hlt⟩
      ((KFam.chain (locRWB r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)).app
        (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)))
      (FTIx.cnt Ws.supp ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [FTIx.length_segL]), FTIx.segL, List.reverse_reverse]
      at hl
    rw [hl, FTIx.start_succ]
    have hlen : FTIx.lenN Ws.supp G.N G.M v = (G.M + 1) + G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩ := by
      simp [FTIx.lenN, hlt, FTIx.len, mul_comm]
    rw [hlen, state_addWB, KFam.app_chain_add (locRWB r) (FTIx.start Ws.supp G.N G.M v) (G.M + 1)
      _ (G.N * FTIx.cnt Ws.supp ⟨v, hlt⟩)]

variable (Ws Wc) in
/-- **The outcome of a decoded basis state**: if the outcome of the circuit depends on its bits
only, a basis state of the blocks with a nonzero entry of the decoder at the logical basis state
`x` has the outcome of `x` after the blocks of the bits are decoded classically. -/
theorem read_eq_of_fDec_codeEB_ne_zero (hb : Ws.ReadsBits) (e : W × X → Eb) {x : W → F2}
    {q : W → Rb × (X → Eb)} {y : W → (X → F2) × (X → Eb)}
    (h : BlockCode.fDec (Wc.codeEB Ws.bit e) (x, q) y ≠ 0) :
    Ws.read (fun w => if Ws.bit w = true then Wc.rd (y w).1 else 0) = Ws.read x := by
  refine hb _ _ fun w hw => ?_
  have hD : (Wc.code (Ws.bit w)).D (x w, (q w).1) (y w).1 *
      (1 : Matrix (X → Eb) (X → Eb) ℂ) (q w).2 (y w).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h w (mem_univ w)
  rw [hw] at hD
  rw [ite_eq_left hw]
  exact Wc.reads _ _ _ (left_ne_zero_of_mul hD)

variable (Ws Wc) in
/-- **The outcome distribution of a decoded state**: the probability of the outcome `o` in the
logical registers of a decoded operator is the diagonal of the operator summed over the basis
states whose blocks of the bits decode classically to the outcome `o`. -/
theorem sum_fDec_codeEB_conj_read [DecidableEq Out] (hb : Ws.ReadsBits) (e : W × X → Eb)
    (N : Matrix (W → (X → F2) × (X → Eb)) (W → (X → F2) × (X → Eb)) ℂ) (o : Out) :
    ∑ x with Ws.read x = o, ∑ q, (BlockCode.fDec (Wc.codeEB Ws.bit e) * N *
        (BlockCode.fDec (Wc.codeEB Ws.bit e))ᴴ) (x, q) (x, q) =
      ∑ y with Ws.read (fun w => if Ws.bit w = true then Wc.rd (y w).1 else 0) = o, N y y := by
  set D := BlockCode.fDec (Wc.codeEB Ws.bit e)
  set rdy : (W → (X → F2) × (X → Eb)) → Out := fun y =>
    Ws.read fun w => if Ws.bit w = true then Wc.rd (y w).1 else 0 with hrdy
  have hiso : ∀ y y', ∑ u, D u y * star (D u y') = if y = y' then 1 else 0 := by
    intro y y'
    have h := congrFun (congrFun (BlockCode.fDec_isometry (Wc.codeEB Ws.bit e)) y') y
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Finset.sum_congr rfl fun u _ => mul_comm (D u y) (star (D u y'))]
    refine h.trans ?_
    simp only [eq_comm]
  have h1 : ∀ u, (D * N * Dᴴ) u u = ∑ y, ∑ y', D u y * star (D u y') * N y y' := by
    intro u
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have hkey : ∀ y y', ∑ u : (W → F2) × (W → Rb × (X → Eb)),
      (if Ws.read u.1 = o then D u y * star (D u y') else 0) =
      if rdy y = o then (if y = y' then 1 else 0) else 0 := by
    intro y y'
    have h2 : ∀ u : (W → F2) × (W → Rb × (X → Eb)),
        (if Ws.read u.1 = o then D u y * star (D u y') else 0) =
          if rdy y = o then D u y * star (D u y') else 0 := by
      intro u
      by_cases h0 : D u y = 0
      · simp [h0]
      · rw [show Ws.read u.1 = rdy y from (read_eq_of_fDec_codeEB_ne_zero Ws Wc hb e h0).symm]
    rw [← hiso, Finset.sum_congr rfl fun u _ => h2 u]
    by_cases hy : rdy y = o
    · simp only [hy, ↓reduceIte]
    · simp only [hy, ↓reduceIte, Finset.sum_const_zero]
  calc ∑ x with Ws.read x = o, ∑ q, (D * N * Dᴴ) (x, q) (x, q)
      = ∑ u : (W → F2) × (W → Rb × (X → Eb)), ∑ y, ∑ y',
          (if Ws.read u.1 = o then D u y * star (D u y') else 0) * N y y' := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : Ws.read x = o
        · simp only [hx, ↓reduceIte, h1]
        · simp [hx]
    _ = ∑ y, ∑ y', (∑ u : (W → F2) × (W → Rb × (X → Eb)),
          (if Ws.read u.1 = o then D u y * star (D u y') else 0)) * N y y' := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y with rdy y = o, N y y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [hkey]
        by_cases hy : rdy y = o
        · simp [hy]
        · simp [hy]

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit read from its
bits**, if the outcome of the circuit depends on its bits only. -/
theorem out_simRealWXFB [DecidableEq Out] {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDFB Wc Ws.bit dom fr t) (e : W × X → Eb) :
    (simRealWXFB r hC e).out = r.toCohRealization.out := by
  funext o
  have hst := ftState_simRealWXFB r hC e (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toCohRealization.toShadow.state (Ws.ftN G + 2)
  set g := CompiledEC.grp W X Eb
  change ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeEB Ws.bit e) *
      (simRealWXFB r hC e).ftState (n + 2) * (BlockCode.fDec (Wc.codeEB Ws.bit e))ᴴ) (x, q)
      (x, q)).re =
    ∑ σ with Ws.read (fun w => if Ws.bit w = true then Wc.rd fun x => σ (w, x) else 0) = o,
      ∑ e', (N (σ, e') (σ, e')).re
  rw [hst]
  have h := congrArg Complex.re
    (sum_fDec_codeEB_conj_read Ws Wc hb e (N.submatrix g.symm g.symm) o)
  simp only [Complex.re_sum] at h
  rw [h, Finset.sum_filter, ← g.sum_comp, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  have e1 : ∀ e' : W × X → Eb, (fun w => if Ws.bit w = true then
      Wc.rd (g (σ, e') w).1 else 0) =
      fun w => if Ws.bit w = true then Wc.rd fun x => σ (w, x) else 0 := fun _ => rfl
  simp only [e1]
  split_ifs <;> simp

end Real

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (Ws : WSpec W n Out)
  (G : WGad W X) (Wc : BCode X Rb) {dom : Set (WLoc W)} (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit with two codes and the circuit form one level of a tower with
fragile gadget locations** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): every realization
of the compiled circuit with block-local faults confined to `F'`, the other locations ideal up
to operators diagonal in the data they read, has the outcome distribution of such a
realization of the circuit with faults confined to the locations whose exRec has more than
`t` faults or whose gadget, if the location is fragile, has a fault. -/
noncomputable def cohLevelDFB {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDFB Wc Ws.bit dom fr t) :
    CohLevelF (Ws.ftB G Wc hG hdom).circuit (Ws.ftB G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  CohLevelF.ofWitness (FTIx.emb Ws.supp G.N G.M) (Ws.fragOf G fr) Ws.gateLocal fun {F'} r => by
    obtain ⟨f⟩ := DepthOne.nonempty_of_trace_eq_one r.real.env_trace
    exact ⟨{ Y := (X → F2) × (X → r.Eb)
             Rb := Rb × (X → r.Eb)
             P := simPWXFB r.real fr f t
             dec_local := fun _ _ hM => BlockCode.isBlockLocal_fDec_conj _ hM
             correct := BlockCode.mbSimCohXF_correctL _ _ (Layout.ofUses_fedOrFresh _)
               (place1_filt_mul_sigma0WB r.real f) fun j u g =>
                 (Ws.kind j).clProj_mul_fam_mem_span (Ws.ok j) u g
             real := simRealWXFB r.real hC f
             out_eq := out_simRealWXFB r.real hb hC f }⟩

omit [Fintype Out] in
/-- The layout of the level with fragile locations is that of the compiled circuit. -/
theorem cohLevelDFB_e {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDFB Wc Ws.bit dom fr t) :
    (Ws.cohLevelDFB G Wc hG hdom hb hC).e = FTIx.emb Ws.supp G.N G.M :=
  rfl

omit [Fintype Out] in
/-- The fragile gadget locations of the level are those of the fragile locations. -/
theorem cohLevelDFB_frag {fr : Set (WLoc W)} (hb : Ws.ReadsBits)
    (hC : G.CorrectDFB Wc Ws.bit dom fr t) :
    (Ws.cohLevelDFB G Wc hG hdom hb hC).frag = Ws.fragOf G fr :=
  rfl

end WSpec

end HilbertMB
