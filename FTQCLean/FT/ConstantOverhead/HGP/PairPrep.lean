/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.States.PairGateState
import FTQCLean.FT.Tower.CSS.Inputs.Density

/-!
# Preparations of the pairs of blocks of the constant-overhead protocol

In Gottesman's protocol (`arXiv:1310.2984v3`, Theorem 1 and Sections 5–7) every logical gate is
teleported through an encoded ancilla pair `(I ⊗ Ū)|Φ̄⟩` on two code blocks, and the logical
qubits start in encoded initial pairs; every such pair is the output of a preparation circuit
unencoded in a Steane tower. This file states what the protocol needs of the preparation of one
pair of blocks of `hgp H H` (`SingleShotCSS.PairPrep`): the prepared state, a density matrix; a
preparation fit for a tower that prepares it; a subspace of residual errors that receives the
`Z`-type input errors of the preparation and fixes the state; and a code of the pair, which labels
the circuit of the engine.

## Main definitions

* `SingleShotCSS.PairCodeSynFree`: a code of a pair of blocks whose words have no syndrome on
  either block.
* `SingleShotCSS.PairPrep`, `SingleShotCSS.PairPrep.SynFree`: the preparation of a pair, and the
  absence of syndrome of its code and of the phase-point coefficients of its state.
* `SingleShotCSS.PairPrep.ofCSS`: the CSS state of a code of the pair.
* `SingleShotCSS.PairPrep.ofGate`: the ancilla pair of a logical CSS gate, with the graph
  subspace of its correction as residual subspace.
* `SingleShotCSS.PairPrep.ofGates`: the encoded ancilla `(I ⊗ Ū)|Φ̄⟩` of logical Hadamard, phase
  and controlled-NOT gates `Ū` of `hgp H H` (`FTQCLean.Tower.cssPairState`).

## Main statements

* `SingleShotCSS.HGPCSSGate.pairSynFree_anc`: the ancilla code of a logical CSS gate has no
  syndrome on either block.
* `SingleShotCSS.halves_of_mem_stateStab`: every Pauli operator fixing a state whose phase-point
  coefficients live on points of zero syndrome on both halves has zero syndrome on both halves.
* `SingleShotCSS.halves_of_ppCoef_netRho_ne_zero`: on the support of a state of a pair encoded
  by the two networks of the pair, both halves have zero syndrome.
* `SingleShotCSS.PairPrep.SynFree.halves`: the residual errors of a pair without syndrome have
  zero syndrome on both halves.
* `SingleShotCSS.halves_of_mem_pairCodeStab`,
  `SingleShotCSS.mem_stateStab_netRho_of_mem_pairCodeStab`: the stabilizers of the code on both
  blocks (`SingleShotCSS.pairCodeStab`) have zero syndrome on both halves and fix every state of
  the pair encoded by the two networks of the pair.
* `SingleShotCSS.PairPrep.synFree_ofCSS`, `synFree_ofGate`, `synFree_ofGates`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and Sections 5–7.
-/

open Finset Matrix CircuitMemory FTQCLean.Tower CSSInput CSSTower SingleShotBlocks.BlockCSS

namespace SingleShotCSS

open HGPSSF

open scoped ComplexOrder

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

/-! ### Codes of a pair without syndrome -/

/-- **A code of a pair of blocks of `hgp H H` without syndrome**: its words are annihilated
blockwise by the `Z`-type checks `hgpHX H H`, and the words of its dual blockwise by the `X`-type
checks `hgpHZ H H` (Gottesman `arXiv:1310.2984v3`, §5: the pairs are pairs of code blocks). -/
def PairCodeSynFree (H : Matrix κ ι F2) (V : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) : Prop :=
  (∀ y ∈ V, hgpHX H H *ᵥ (fun q => y (.inl q)) = 0 ∧ hgpHX H H *ᵥ (fun q => y (.inr q)) = 0) ∧
    ∀ z ∈ V.dual, hgpHZ H H *ᵥ (fun q => z (.inl q)) = 0 ∧
      hgpHZ H H *ᵥ (fun q => z (.inr q)) = 0

/-- **The ancilla pair of a logical CSS gate has no syndrome on either block** (Gottesman
`arXiv:1310.2984v3`, §6): the `X` words of `G.anc` are annihilated blockwise by the `Z`-type
checks `hgpHX H H`, and the words of its dual blockwise by the `X`-type checks `hgpHZ H H`. -/
theorem HGPCSSGate.pairSynFree_anc (G : HGPCSSGate H) : PairCodeSynFree H G.anc := by
  have hmem : ∀ x, x ∈ graphStab (hgpHZ H H) (hgpEngineCode H).C_Z G.Lz ↔
      hgpHZ H H *ᵥ fstBlock x = 0 ∧ sndBlock x + G.Lz (fstBlock x) ∈ (hgpEngineCode H).C_Z :=
    fun _ => Iff.rfl
  have hdot : ∀ (a b : Qb κ ι → F2) (y : Qb κ ι ⊕ Qb κ ι → F2),
      Sum.elim a b ⬝ᵥ y = a ⬝ᵥ (fun q => y (.inl q)) + b ⬝ᵥ (fun q => y (.inr q)) := by
    intro a b y
    simp [dotProduct, Fintype.sum_sum_type]
  have hf : ∀ a b : Qb κ ι → F2, fstBlock (Sum.elim a b) = a := fun _ _ => rfl
  have hs : ∀ a b : Qb κ ι → F2, sndBlock (Sum.elim a b) = b := fun _ _ => rfl
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · rw [HGPCSSGate.anc, LinearCode.mem_dual] at hy
    have hR : (fun q => y (.inr q)) ∈ (hgpEngineCode H).C_Z.dual := by
      refine LinearCode.mem_dual.2 fun s hs' => ?_
      have h := hy (Sum.elim 0 s) ((hmem _).2 ⟨by rw [hf, mulVec_zero], by
        rw [hf, hs, map_zero, add_zero]; exact hs'⟩)
      rwa [hdot, zero_dotProduct, zero_add] at h
    have hL : (fun q => y (.inl q)) ∈ (hgpEngineCode H).C_Z.dual := by
      refine LinearCode.mem_dual.2 fun s hs' => ?_
      have hLs := G.isFramePair.z_stab s hs'
      have h := hy (Sum.elim s (G.Lz s)) ((hmem _).2 ⟨by
        rw [hf, hgpHZ_mulVec_eq_zero_iff_mem_dual]
        exact (hgpEngineCode H).C_Z_le_C_X_dual hs', by
        rw [hf, hs]; exact (hgpEngineCode H).C_Z.add_mem hLs hLs⟩)
      rwa [hdot, LinearCode.mem_dual.1 hR _ hLs, add_zero] at h
    exact ⟨(hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hL,
      (hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hR⟩
  · rw [HGPCSSGate.anc, LinearCode.dual_dual] at hz
    obtain ⟨h1, h2⟩ := (hmem z).1 hz
    refine ⟨h1, (hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 ?_⟩
    have e : (fun q => z (.inr q)) =
        (sndBlock z + G.Lz (fstBlock z)) - G.Lz (fstBlock z) := by
      rw [add_sub_cancel_right]
      rfl
    rw [e]
    exact (hgpEngineCode H).C_X.dual.sub_mem ((hgpEngineCode H).C_Z_le_C_X_dual h2)
      (G.lz_dual _ ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).1 h1))

/-- A Pauli error of one block with `X` part annihilated by `hgpHX H H` and `Z` part annihilated
by `hgpHZ H H` has zero syndrome. -/
theorem hgpSympCheck_mulVec_mk {a b : Qb κ ι → F2} (ha : hgpHX H H *ᵥ a = 0)
    (hb : hgpHZ H H *ᵥ b = 0) : hgpSympCheck H *ᵥ Symp.mk a b = 0 := by
  rw [hgpSympCheck, Symp.mk, sumCheck_mulVec_sumElim, ha, hb, Sum.elim_zero_zero]

/-- **The phase-space points of a code without syndrome have zero syndrome on both halves.** -/
theorem halves_of_mem_cssPhase {V : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)} (hV : PairCodeSynFree H V)
    {q : Symp (Qb κ ι ⊕ Qb κ ι) F2} (hq : q ∈ cssPhase V) :
    hgpSympCheck H *ᵥ fstBlock (pairSymp q) = 0 ∧ hgpSympCheck H *ᵥ sndBlock (pairSymp q) = 0 := by
  obtain ⟨hx, hz⟩ := mem_cssPhase.1 hq
  rw [fstBlock_pairSymp, sndBlock_pairSymp]
  exact ⟨hgpSympCheck_mulVec_mk (hV.1 _ hx).1 (hV.2 _ hz).1,
    hgpSympCheck_mulVec_mk (hV.1 _ hx).2 (hV.2 _ hz).2⟩

/-- **The phase-point coefficients of the CSS state of a code without syndrome live on points of
zero syndrome on both halves.** -/
theorem halves_of_ppCoef_cssRho_ne_zero {V : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)}
    (hV : PairCodeSynFree H V) {x z : Qb κ ι ⊕ Qb κ ι → Bool} (hxz : ppCoef (cssRho V) x z ≠ 0) :
    hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
  rw [ppCoef_cssRho] at hxz
  split_ifs at hxz with h
  · exact halves_of_mem_cssPhase hV
      (mem_cssPhase.2 ⟨by rw [Symp.x_mk]; exact h.1, by rw [Symp.z_mk]; exact h.2⟩)
  · exact absurd rfl hxz

/-- **The stabilizers of a state supported on points of zero syndrome have zero syndrome**
(Gottesman `arXiv:1310.2984v3`, §6): if the phase-point coefficients of a state of trace `1` on a
pair of blocks vanish except at points of zero syndrome on both halves, then every Pauli operator
fixing the state has zero syndrome on both halves. A coefficient `c_ρ(x, z) ≠ 0` exists since the
coefficients sum to the trace, and a stabilizer `v` shifts the support into itself
(`CSSInput.ppCoef_add_of_mem_stateStab`), so `v` is the difference of two points of the
support. -/
theorem halves_of_mem_stateStab {ρ : Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ}
    (hρ : trace ρ = 1)
    (hsupp : ∀ x z, ppCoef ρ x z ≠ 0 →
      hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
        hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0)
    {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} (hv : pairSymp.symm v ∈ stateStab ρ) :
    hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 := by
  obtain ⟨x, z, hxz⟩ : ∃ x z, ppCoef ρ x z ≠ 0 := by
    by_contra h
    have h' : ∀ x z, ppCoef ρ x z = 0 := fun x z => by_contra fun hc => h ⟨x, z, hc⟩
    rw [trace_eq_sum_ppCoef] at hρ
    simp [h'] at hρ
  set w := pairSymp.symm v with hw
  have h1 := hsupp x z hxz
  have h2 := hsupp _ _ ((ppCoef_add_of_mem_stateStab hv x z) ▸ hxz)
  have e : pairSymp (Symp.mk (toF (x + ofF (Symp.x w))) (toF (z + ofF (Symp.z w)))) =
      pairSymp (Symp.mk (toF x) (toF z)) + v := by
    rw [toF_add, toF_add, toF_ofF, toF_ofF, ← Symp.mk_add, Symp.mk_x_z, map_add, hw,
      LinearEquiv.apply_symm_apply]
  rw [e, map_add, map_add, mulVec_add, mulVec_add, h1.1, h1.2, zero_add, zero_add] at h2
  exact h2

/-! ### The preparation of a pair -/

/-- **The preparation of a pair of blocks** of `hgp H H` (Gottesman `arXiv:1310.2984v3`, Theorem 1
and Sections 5–7): a density matrix `ρ` on the two blocks, a preparation `X` fit for a tower
(`OutCirc.IsTowerPrep`) whose tracking rule `0` prepares `ρ`, a subspace `Sp` of residual errors
that receives the `Z`-type input errors of `X` and whose Pauli operators fix `ρ`, and a code
`scaf` of the pair, which labels the encoding network of the pair in the circuit of the engine
(`SingleShotBlocks.Phys.Spec.code`) and is not the code of `ρ` in general. -/
structure PairPrep (H : Matrix κ ι F2) where
  /-- The prepared state of the pair. -/
  ρ : Matrix (Qb κ ι ⊕ Qb κ ι → F2) (Qb κ ι ⊕ Qb κ ι → F2) ℂ
  isDensity : MTower.IsDensity ρ
  /-- The preparation circuit, unencoded in a Steane tower. -/
  X : OutCirc Unit (Qb κ ι ⊕ Qb κ ι)
  isTowerPrep : X.IsTowerPrep
  prepares : X.Prepares 0 ρ
  /-- The subspace of residual errors of the pair. -/
  Sp : Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2)
  /-- The `Z`-type input errors of the preparation propagate into `Sp`. -/
  h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
    pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp
  /-- The Pauli operators of `Sp` fix the prepared state. -/
  fix : ∀ v ∈ Sp, pairSymp.symm v ∈ stateStab ρ
  /-- The code labelling the pair in the circuit of the engine. -/
  scaf : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)

namespace PairPrep

/-- **A pair without syndrome**: its code has no syndrome on either block, and the phase-point
coefficients of its state vanish except at points of zero syndrome on both halves. -/
def SynFree (P : PairPrep H) : Prop :=
  PairCodeSynFree H P.scaf ∧ ∀ x z, ppCoef P.ρ x z ≠ 0 →
    hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0

/-- **The residual errors of a pair without syndrome have zero syndrome on both halves**
(`halves_of_mem_stateStab`). -/
theorem SynFree.halves {P : PairPrep H} (h : P.SynFree) :
    ∀ v ∈ P.Sp, hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 :=
  fun _ hv => halves_of_mem_stateStab P.isDensity.trace_eq h.2 (P.fix _ hv)

/-- **The CSS state of a code of a pair** (Gottesman `arXiv:1310.2984v3`, §§5–6): the CSS state
`cssRho V`, prepared by `cssState V`, with residual subspace the phase-space points of `V`. -/
noncomputable def ofCSS (V : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) : PairPrep H where
  ρ := cssRho V
  isDensity := isDensity_cssRho V
  X := cssState V
  isTowerPrep := cssState_isTowerPrep V
  prepares := cssState_prepares V
  Sp := (cssPhase V).map pairSymp.toLinearMap
  h0 v hv := Submodule.mem_map.2 ⟨_, mem_cssPhase.2 (cssState_mem V v hv), rfl⟩
  fix := by
    rintro _ ⟨q, hq, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact mem_stateStab_cssRho hq
  scaf := V

/-- The CSS state of a code without syndrome is a pair without syndrome. -/
theorem synFree_ofCSS {V : LinearCode F2 (Qb κ ι ⊕ Qb κ ι)} (hV : PairCodeSynFree H V) :
    (ofCSS (H := H) V).SynFree :=
  ⟨hV, fun _ _ hxz => halves_of_ppCoef_cssRho_ne_zero hV hxz⟩

end PairPrep

/-- **The graph subspace of the correction of a logical CSS gate consists of phase-space points
of its ancilla code** (Gottesman `arXiv:1310.2984v3`, §6, lines 441–449): a residual error of the
ancilla pair with first half `(a, b)` of zero syndrome and second half `Γ (a, b)` up to a
stabilizer has `X` part in `G.anc` (`HGPCSSGate.mem_anc`) and `Z` part in the graph subspace of
`Lz`, the dual of `G.anc`. -/
theorem HGPCSSGate.mem_cssPhase_anc_of_mem_pairStab (G : HGPCSSGate H)
    {w : Symp (Qb κ ι ⊕ Qb κ ι) F2} (hw : pairSymp w ∈ G.pairStab) : w ∈ cssPhase G.anc := by
  obtain ⟨h1, h2⟩ := mem_graphStab_iff.1 hw
  rw [fstBlock_pairSymp] at h1 h2
  rw [sndBlock_pairSymp, HGPCSSGate.frame, cssFrame_apply, Symp.x_mk, Symp.z_mk, Symp.mk_add,
    ← hgpEngineCode_sympStab, CSSCode.mem_sympStab, Symp.x_mk, Symp.z_mk] at h2
  refine mem_cssPhase.2 ⟨?_, ?_⟩
  · have hc : fstBlock (Symp.x w) ∈ (hgpEngineCode H).C_Z.dual :=
      (hgpHX_mulVec_eq_zero_iff_mem_dual H _).1
        (hgpHX_mulVec_x_of_hgpSympCheck (v := Symp.mk _ _) h1)
    have e : Sum.elim (fstBlock (Symp.x w)) (sndBlock (Symp.x w)) = Symp.x w := by
      funext q
      rcases q with q | q <;> rfl
    rw [← e]
    exact (G.mem_anc _ _).2 ⟨hc, h2.1⟩
  · rw [HGPCSSGate.anc, LinearCode.dual_dual]
    exact mem_graphStab_iff.2 ⟨hgpHZ_mulVec_z_of_hgpSympCheck h1, h2.2⟩

/-- **On the support of a state of a pair encoded by the two networks of the pair, both halves
have zero syndrome** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449): whatever the
logical state `σ`, a point with a nonzero coefficient has both halves of its `X` part in `C_Z^⊥`
and both halves of its `Z` part in `C_X^⊥` (`netRho_pair_ppCoef_ne_zero`). -/
theorem halves_of_ppCoef_netRho_ne_zero
    (σ : Matrix (pairReg (cssLogPiv (hgpEngineCode H)) → F2)
      (pairReg (cssLogPiv (hgpEngineCode H)) → F2) ℂ) {x z : Qb κ ι ⊕ Qb κ ι → Bool}
    (hc : ppCoef (netRho (cssStabBasis (hgpEngineCode H)).pair
      ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
        (cssPrepCode (hgpEngineCode H)).comap sndBlock)
      (pairReg (cssLogPiv (hgpEngineCode H))) σ) x z ≠ 0) :
    hgpSympCheck H *ᵥ fstBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 ∧
      hgpSympCheck H *ᵥ sndBlock (pairSymp (Symp.mk (toF x) (toF z))) = 0 := by
  obtain ⟨⟨hx1, hx2⟩, hz1, hz2⟩ := netRho_pair_ppCoef_ne_zero _ σ hc
  rw [fstBlock_pairSymp, sndBlock_pairSymp, Symp.x_mk, Symp.z_mk]
  exact ⟨hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx1)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz1),
    hgpSympCheck_mulVec_mk ((hgpHX_mulVec_eq_zero_iff_mem_dual H _).2 hx2)
      ((hgpHZ_mulVec_eq_zero_iff_mem_dual H _).2 hz2)⟩

/-- **The stabilizers of the code on both blocks of a pair**: the residual errors of a pair, in
the coordinates of `pairSymp`, whose halves are both stabilizers of `hgp H H`. -/
def pairCodeStab (H : Matrix κ ι F2) :
    Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2) :=
  (hgpSympStab H).comap fstBlock ⊓ (hgpSympStab H).comap sndBlock

/-- The stabilizers of the code on both blocks have zero syndrome on both halves. -/
theorem halves_of_mem_pairCodeStab {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2}
    (hv : v ∈ pairCodeStab H) :
    hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 :=
  ⟨hgpSympCheck_mulVec_of_mem H (Submodule.mem_inf.1 hv).1,
    hgpSympCheck_mulVec_of_mem H (Submodule.mem_inf.1 hv).2⟩

/-- **The stabilizers of the code on both blocks fix every state of a pair encoded by the two
networks of the pair** (Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–449), whatever the
logical matrix `σ`: the `X` part of such an operator is an `X` stabilizer on either block and its
`Z` part a `Z` stabilizer on either block (`netRho_pair_mem_stateStab_x`,
`netRho_pair_mem_stateStab_z`). -/
theorem mem_stateStab_netRho_of_mem_pairCodeStab
    (σ : Matrix (pairReg (cssLogPiv (hgpEngineCode H)) → F2)
      (pairReg (cssLogPiv (hgpEngineCode H)) → F2) ℂ)
    {v : (Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2} (hv : v ∈ pairCodeStab H) :
    pairSymp.symm v ∈ stateStab (netRho (cssStabBasis (hgpEngineCode H)).pair
      ((cssPrepCode (hgpEngineCode H)).comap fstBlock ⊓
        (cssPrepCode (hgpEngineCode H)).comap sndBlock)
      (pairReg (cssLogPiv (hgpEngineCode H))) σ) := by
  set w := pairSymp.symm v with hw
  have hv' : pairSymp w = v := by rw [hw, LinearEquiv.apply_symm_apply]
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hv
  rw [Submodule.mem_comap, ← hv', fstBlock_pairSymp, ← hgpEngineCode_sympStab,
    CSSCode.mem_sympStab, Symp.x_mk, Symp.z_mk] at h1
  rw [Submodule.mem_comap, ← hv', sndBlock_pairSymp, ← hgpEngineCode_sympStab,
    CSSCode.mem_sympStab, Symp.x_mk, Symp.z_mk] at h2
  have e : w = Symp.mk (Symp.x w) 0 + Symp.mk 0 (Symp.z w) := by
    rw [Symp.mk_add, add_zero, zero_add, Symp.mk_x_z]
  rw [e]
  exact add_mem (netRho_pair_mem_stateStab_x _ σ h1.1 h2.1)
    (netRho_pair_mem_stateStab_z _ σ h1.2 h2.2)

namespace PairPrep

/-- **The ancilla pair of a logical CSS gate** (Gottesman `arXiv:1310.2984v3`, §6, lines
441–449): the CSS state of `G.anc`, prepared by `cssState G.anc`, with residual subspace the graph
subspace `G.pairStab` of its correction, which receives the `Z`-type input errors of the
preparation (`HGPCSSGate.h0`) and fixes the state
(`HGPCSSGate.mem_cssPhase_anc_of_mem_pairStab`). -/
noncomputable def ofGate (G : HGPCSSGate H) : PairPrep H where
  ρ := cssRho G.anc
  isDensity := isDensity_cssRho _
  X := cssState G.anc
  isTowerPrep := cssState_isTowerPrep _
  prepares := cssState_prepares _
  Sp := G.pairStab
  h0 := G.h0
  fix v hv := mem_stateStab_cssRho (G.mem_cssPhase_anc_of_mem_pairStab (by
    rw [LinearEquiv.apply_symm_apply]
    exact hv))
  scaf := G.anc

/-- The ancilla pair of a logical CSS gate is a pair without syndrome. -/
theorem synFree_ofGate (G : HGPCSSGate H) : (ofGate G).SynFree :=
  synFree_ofCSS (H := H) G.pairSynFree_anc

/-- **The encoded gate-teleportation ancilla of logical Hadamard, phase and controlled-NOT gates**
of `hgp H H` (Gottesman `arXiv:1310.2984v3`, §6, lines 441–449): the state `(I ⊗ Ū)|Φ̄⟩` of the
logical gates `gs` on the logical pivots of `hgp H H`, prepared by `cssPairState`, which is fit
for a tower when the logical gates, `2 k` for the Bell pairs and those of `gs`, number at most
the `2 N` qubits of the pair (`hgs`); its residual subspace is the whole stabilizer group of the
state, and the pair is labelled by the ancilla code of the identity gate. -/
noncomputable def ofGates (gs : List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : 2 * #(cssLogPiv (hgpEngineCode H)) + gs.length ≤ 2 * Fintype.card (Qb κ ι)) :
    PairPrep H where
  ρ := cssPairRho (hgpEngineCode H) gs
  isDensity :=
    { psd := by
        rw [cssPairRho, ← vecMulVec_locOp_encOps _ _ _ (netSplit_cssPair _).sub]
        exact posSemidef_vecMulVec_self_star _
      trace_eq := by
        rw [cssPairRho, trace_netRho _ _ _ (netSplit_cssPair _).sub, EncGateState.trace_gateRho] }
  X := cssPairState (hgpEngineCode H) gs
  isTowerPrep := cssPairState_isTowerPrep _ gs hgs
  prepares := cssPairState_prepares _ gs
  Sp := (AddSubgroup.toZModSubmodule 2 (stateStab (cssPairRho (hgpEngineCode H) gs))).comap
    pairSymp.symm.toLinearMap
  h0 v hv := by
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      AddSubgroup.mem_toZModSubmodule]
    exact encGateState_mem_stateStab _ _ _ (netSplit_cssPair _).sub hv
  fix _ hv := hv
  scaf := (HGPCSSGate.identity H).anc

/-- **The encoded gate-teleportation ancilla is a pair without syndrome**: its label is the
ancilla code of the identity gate (`HGPCSSGate.pairSynFree_anc`), and its phase-point
coefficients vanish unless both halves of the `X` part lie in `C_Z^⊥` and both halves of the
`Z` part in `C_X^⊥` (`halves_of_ppCoef_netRho_ne_zero`). -/
theorem synFree_ofGates (gs : List (EncGate (cssLogPiv (hgpEngineCode H))))
    (hgs : 2 * #(cssLogPiv (hgpEngineCode H)) + gs.length ≤ 2 * Fintype.card (Qb κ ι)) :
    (ofGates gs hgs).SynFree :=
  ⟨(HGPCSSGate.identity H).pairSynFree_anc, fun _ _ hxz => halves_of_ppCoef_netRho_ne_zero _ hxz⟩

end PairPrep

end SingleShotCSS
