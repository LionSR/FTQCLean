/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.TwoReal

/-!
# The outcome distribution of the compiled circuit with two codes is that of `FT(C)`

For a realization of the compiled circuit `WSpec.ft` with block-local faults and coherently
ideal locations (Gottesman, Section 15.3.1), the realization `WSpec.simRealW` of the noisy
`FT(C)` passes through the same states, grouped by block, and has the same outcome
distribution: decoding the final state and reading the logical wires is reading the wires of
the next level and decoding every block classically (`WCode.reads`).

## Main statements

* `FTIx.start_last`.
* `WSpec.fDec_codeE`: the decoder of the blocks with environments is that of the blocks
  without environments times the identity on the environments.
* `WSpec.initState_simPW`, `WSpec.ftState_simRealW`.
* `WSpec.sum_fDec_codeE_conj_apply`: the logical readout of a decoded state.
* `WSpec.out_simRealW`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.5, 10.6, Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

/-- The locations of the compiled circuit for all locations of the circuit are all of them. -/
theorem FTIx.start_last {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (blk : Fin (n + 2) → Finset B) (N M : ℕ) :
    FTIx.start blk N M (n + 2) = FTIx.n1 blk N M + 2 := by
  rw [← FTIx.total_eq blk N M, FTIx.total, FTIx.start, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [FTIx.lenN, v.isLt]

/-- The position of the `m`-th link leaving `v` among the links leaving its producer is `m`. -/
theorem FTIx.segIdx_seg {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (blk : Fin (n + 2) → Finset B) (v : Fin (n + 2)) (m : Fin (FTIx.cnt blk v)) :
    (FTIx.segIdx blk (FTIx.seg blk v m) : ℕ) = m := by
  change (FTIx.segL blk ((Layout.ofUses blk).W.prod (FTIx.seg blk v m))).idxOf
    (FTIx.seg blk v m) = m
  rw [FTIx.prod_seg]
  exact (List.nodup_reverse.2 (Finset.nodup_toList _)).idxOf_getElem _ _

/-- The first location of the EC gadget of the `m`-th link leaving `v` comes after the gadget
of `v` and the EC gadgets of the `m` links leaving `v` before it. -/
theorem FTIx.ecStart_seg {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
    (blk : Fin (n + 2) → Finset B) (N M : ℕ) (v : Fin (n + 2)) (m : Fin (FTIx.cnt blk v)) :
    FTIx.ecStart blk N M (FTIx.seg blk v m) = FTIx.start blk N M v + (M + 1) + N * m := by
  rw [FTIx.ecStart, FTIx.segIdx_seg, FTIx.prod_seg]

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} {Ws : WSpec W n Out} {G : WGad W X} {Wc : WCode X Rb}
  {dom : Set (WLoc W)} {hG : G.WF Ws.bit dom} {hdom : ∀ j, Ws.kind j ∈ dom}
  {F' : Finset (Fin (Ws.ftN G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (Ws.ft G Wc hG hdom).circuit.CohLocalRealization (Ws.ft G Wc hG hdom).supp Eb F')
  {t : ℕ}

variable (Ws Wc) in
/-- **The decoder of the blocks with environments** is the decoder of the blocks without
environments times the identity on the environments of all blocks. -/
theorem fDec_codeE (e : W × X → Eb) :
    BlockCode.fDec (Wc.codeE Ws.bit e) =
      (BlockCode.fDec (Ws.codes Wc) ⊗ₖ (1 : Matrix (W → X → Eb) (W → X → Eb) ℂ)).submatrix
        (EnvCode.eD W (X → Eb) F2 Rb) (EnvCode.eP W (X → F2) (X → Eb)) := by
  ext ⟨x, q⟩ f
  change ∏ w, ((Wc.code (Ws.bit w)).D ⊗ₖ (1 : Matrix (X → Eb) (X → Eb) ℂ))
    ((x w, (q w).1), (q w).2) (f w) = _
  simp only [submatrix_apply, kroneckerMap_apply, EnvCode.one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**,
grouped by block: the encoded input with trivial syndromes, the environments as in the
realization. -/
theorem initState_simPW (e : W × X → Eb) (t : ℕ) :
    (simPW r e t).initState =
      r.toCohRealization.toShadow.initState.submatrix (CompiledEC.grp W X Eb).symm
        (CompiledEC.grp W X Eb).symm := by
  set v : (W → F2) × (W → Rb) → ℂ := fun p =>
    Ws.input p.1 * if p.2 = (fun w => (Ws.codes Wc w).zero) then 1 else 0 with hv
  set envC : Matrix (W → X → Eb) (W → X → Eb) ℂ :=
    Matrix.of fun u u' => r.env (fun p => u p.1 p.2) (fun p => u' p.1 p.2) with henvC
  have h1 : vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r =
      (vecMulVec v (star v) ⊗ₖ envC).submatrix (EnvCode.eD W (X → Eb) F2 Rb)
        (EnvCode.eD W (X → Eb) F2 Rb) := by
    have e1 : ∀ (x : W → F2) (q : W → Rb × (X → Eb)), EnvCode.eD W (X → Eb) F2 Rb (x, q) =
        ((x, fun w => (q w).1), fun w => (q w).2) := fun _ _ => rfl
    have e2 : ∀ q : W → Rb × (X → Eb),
        synEnvW W X Rb Eb q = (fun w => (q w).1, fun p => (q p.1).2 p.2) := fun _ => rfl
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0W, kroneckerMap_apply, submatrix_apply, vecMulVec_apply, Pi.star_apply,
      star_mul', hv, henvC, Pi.single_apply, of_apply, e1, e2]
    split_ifs <;> simp [mul_comm]
  have h2 : (BlockCode.fDec (Ws.codes Wc))ᴴ * vecMulVec v (star v) *
      BlockCode.fDec (Ws.codes Wc) =
      vecMulVec ((BlockCode.fDec (Ws.codes Wc))ᴴ *ᵥ v)
        (star ((BlockCode.fDec (Ws.codes Wc))ᴴ *ᵥ v)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  change (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ *
    (vecMulVec Ws.input (star Ws.input) ⊗ₖ sigma0W r) * BlockCode.fDec (Wc.codeE Ws.bit e) = _
  rw [h1, fDec_codeE, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, h2]
  rfl

/-- The state after `a + m` locations is the chain of the `m` locations after `a` applied to the
state after `a` locations. -/
theorem state_addW (a m : ℕ) :
    r.toCohRealization.toShadow.state (a + m) =
      (KFam.chain (locRW r) a m).app (r.toCohRealization.toShadow.state a) := by
  rw [StripCircuit.Realization.state, StripCircuit.Realization.state, KFam.app_chain_add,
    zero_add]

/-- The gadget of `j` acts as the stretch of the compiled circuit of its locations. -/
theorem gadKW_app (j : Fin (n + 2))
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    (gadKW r j).app (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M j) (G.M + 1)).app Y).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm :=
  DepthOne.app_kReindex _ _ _

/-- The EC gadget of `k` acts as the stretch of the compiled circuit of its locations. -/
theorem ecKW_app (k : Ws.Lk)
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    (ecKW r k).app (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRW r) (FTIx.ecStart Ws.supp G.N G.M k) G.N).app Y).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm :=
  DepthOne.app_kReindex _ _ _

/-- **The EC gadgets of the links leaving `v`, in the order of the compiled circuit**, act as the
corresponding stretch of the compiled circuit. -/
theorem app_listComp_segLW (v : Fin (n + 2))
    (Y : Matrix ((W × X → F2) × (W × X → Eb)) ((W × X → F2) × (W × X → Eb)) ℂ) :
    ∀ m ≤ FTIx.cnt Ws.supp v,
      (KFam.listComp (((FTIx.segL Ws.supp v).take m).reverse.map (ecKW r))).app
        (Y.submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm) =
      ((KFam.chain (locRW r) (FTIx.start Ws.supp G.N G.M v + (G.M + 1)) (G.N * m)).app
        Y).submatrix (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    simp [KFam.listComp, KFam.chain, KFam.app_one]
  | m + 1, hm => by
    have hlt : m < (FTIx.segL Ws.supp v).length := by rw [FTIx.length_segL]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, KFam.listComp,
      KFam.app_comp, app_listComp_segLW v Y m (by omega)]
    have hseg : (FTIx.segL Ws.supp v)[m] = FTIx.seg Ws.supp v ⟨m, by omega⟩ := rfl
    rw [hseg, ecKW_app, FTIx.ecStart_seg, show G.N * (m + 1) = G.N * m + G.N by ring,
      KFam.app_chain_add]

/-- **The state of `FT(C)` after the first `v` locations of the circuit is the state of the
compiled circuit after its locations for them**, grouped by block. -/
theorem ftState_simRealW (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) :
    ∀ v ≤ n + 2, (simRealW r hC e).ftState v =
      (r.toCohRealization.toShadow.state (FTIx.start Ws.supp G.N G.M v)).submatrix
        (CompiledEC.grp W X Eb).symm (CompiledEC.grp W X Eb).symm
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simPW]
    simp [FTIx.start, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simRealW hC e v (by omega)]
    have hcomm : (simRealW r hC e).Comm (MBSim.outL Ws.lay ⟨v, hlt⟩) :=
      (simRealW r hC e).comm_of_live (v := v + 1) fun k hk =>
        Ws.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simRealW r hC e).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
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

variable (Ws Wc) in
/-- A basis state of the blocks with a nonzero entry of the decoder at the logical basis state
`x` reads `x`: every block decodes classically to its logical bit. -/
theorem rd_eq_of_fDec_codeE_ne_zero (e : W × X → Eb) {x : W → F2} {q : W → Rb × (X → Eb)}
    {y : W → (X → F2) × (X → Eb)} (h : BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y ≠ 0) :
    (fun w => Wc.rd (Ws.bit w) (y w).1) = x := by
  funext w
  have hw : (Wc.code (Ws.bit w)).D (x w, (q w).1) (y w).1 *
      (1 : Matrix (X → Eb) (X → Eb) ℂ) (q w).2 (y w).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h w (mem_univ w)
  exact Wc.reads _ _ _ _ (left_ne_zero_of_mul hw)

variable (Ws Wc) in
/-- **The decoder against itself at one logical basis state**: summed over the syndromes and
environments, the entries of the decoder at `x` pair two basis states to `1` if they are equal
and read `x`, and to `0` otherwise. -/
theorem sum_fDec_codeE_mul_star (e : W × X → Eb) (x : W → F2)
    (y y' : W → (X → F2) × (X → Eb)) :
    ∑ q, BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
        star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y') =
      if (fun w => Wc.rd (Ws.bit w) (y w).1) = x ∧ y = y' then 1 else 0 := by
  by_cases hx : (fun w => Wc.rd (Ws.bit w) (y w).1) = x
  · have h := congrFun (congrFun (BlockCode.fDec_isometry (Wc.codeE Ws.bit e)) y') y
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x] at h
    · simp only [conjTranspose_apply, Matrix.one_apply] at h
      simp only [hx, true_and]
      refine (Finset.sum_congr rfl fun q _ => mul_comm _ _).trans (h.trans ?_)
      by_cases hy : y = y'
      · simp [hy]
      · simp [hy, Ne.symm hy]
    · intro x'' _ hne
      refine Finset.sum_eq_zero fun q _ => ?_
      have h0 : BlockCode.fDec (Wc.codeE Ws.bit e) (x'', q) y = 0 := by
        by_contra h0
        exact hne ((rd_eq_of_fDec_codeE_ne_zero Ws Wc e h0).symm.trans hx)
      rw [h0, mul_zero]
    · simp
  · simp only [hx, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun q _ => ?_
    have h0 : BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y = 0 := by
      by_contra h0
      exact hx (rd_eq_of_fDec_codeE_ne_zero Ws Wc e h0)
    rw [h0, zero_mul]

variable (Ws Wc) in
/-- **The logical readout of a decoded state**: the diagonal of a decoded operator at the
logical basis state `x`, summed over the syndromes and environments, is the diagonal of the
operator summed over the basis states whose blocks decode classically to `x`. -/
theorem sum_fDec_codeE_conj_apply (e : W × X → Eb)
    (N : Matrix (W → (X → F2) × (X → Eb)) (W → (X → F2) × (X → Eb)) ℂ) (x : W → F2) :
    ∑ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ)
        (x, q) (x, q) =
      ∑ y with (fun w => Wc.rd (Ws.bit w) (y w).1) = x, N y y := by
  have h1 : ∀ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N *
      (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q) (x, q) =
      ∑ y, ∑ y', BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
        star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y') * N y y' := by
    intro q
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  calc ∑ q, (BlockCode.fDec (Wc.codeE Ws.bit e) * N * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ)
        (x, q) (x, q)
      = ∑ y, ∑ y', (∑ q, BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y *
          star (BlockCode.fDec (Wc.codeE Ws.bit e) (x, q) y')) * N y y' := by
        simp only [h1, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, if (fun w => Wc.rd (Ws.bit w) (y w).1) = x then N y y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [sum_fDec_codeE_mul_star, ite_mul, one_mul, zero_mul]
        by_cases hy : (fun w => Wc.rd (Ws.bit w) (y w).1) = x
        · simp [hy]
        · simp [hy]
    _ = _ := (Finset.sum_filter _ _).symm

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**:
decoding the final state of `FT(C)` and reading out the logical wires is reading out the wires
of the next level and decoding every block classically. -/
theorem out_simRealW [DecidableEq Out] (hC : G.Correct Wc Ws.bit dom t) (e : W × X → Eb) :
    (simRealW r hC e).out = r.toCohRealization.out := by
  funext o
  have hst := ftState_simRealW r hC e (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toCohRealization.toShadow.state (Ws.ftN G + 2)
  set g := CompiledEC.grp W X Eb
  set rdy : (W → (X → F2) × (X → Eb)) → W → F2 := fun y w => Wc.rd (Ws.bit w) (y w).1 with hrdy
  set f : (W → (X → F2) × (X → Eb)) → ℝ := fun y => (N (g.symm y) (g.symm y)).re with hf
  change ∑ x with Ws.read x = o, ∑ q, ((BlockCode.fDec (Wc.codeE Ws.bit e) *
      (simRealW r hC e).ftState (n + 2) * (BlockCode.fDec (Wc.codeE Ws.bit e))ᴴ) (x, q)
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

end WSpec

end HilbertMB
