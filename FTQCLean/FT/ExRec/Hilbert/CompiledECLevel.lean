/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.CompiledECGad

/-!
# One level of Theorem 10.4 with error correction under arbitrary block-local CP faults

The compiled circuit `GSpec.compileG G` of `FTQCLean.FT.ExRec.Hilbert.CompiledECGad` (transversal
gadgets, an EC gadget `G` of the Steane code on every link) is shown to be one level of a
tower of channel circuits (`HilbertMB.ChLevel`): every realization with arbitrary block-local CP
faults (each faulty location an arbitrary trace-preserving CP map on its qubits and their
environments, environments of any type, possibly entangled) is a realization of the noisy
`FT(C)` of `BlockCode.mbSimCh` for the Steane code with the workspaces and environments in the
syndrome register, with the same outcome distribution (`HilbertMB.ChWitness`). With
`ChLevel.levelReduces` this gives one level of the threshold theorem with error correction.

## Main results

* `GSpec.isGaMB_gadKG` (**multi-block GPP and GCP of the transversal gadgets with the workspaces**)
  and `GSpec.ecKG_adm` (**ECRP and ECCP of the EC gadgets of the compiled circuit**).
* `GSpec.initState_simPG`, `GSpec.ftState_simRealG`, `GSpec.out_simRealG`: the realization of the
  compiled circuit is a realization of `FT(C)` with the same outcome distribution.
* `GSpec.chLevelG` (**`ChLevel.sim` discharged for a compiled circuit with EC between its
  locations**, any depth), `GSpec.levelReduces_compileG`, `GSpec.statDist_le_compileG`
  (**Theorem 10.4, one level, with any EC gadget of the Steane code as `N` channel locations,
  arbitrary block-local CP faults**): rate `q` on the compiled circuit is simulated by rate
  `C(2 m N + 7, 2) q²` on the circuit.
* `GSpec.levelReduces_compileEC`, `GSpec.statDist_le_compileEC` (**Theorem 10.4, one level, with
  error correction, under arbitrary block-local CP faults**): for every circuit of idles and
  `CNOT`s of any depth whose locations act on at most `m` blocks, noise of rate `q` on its
  compilation is simulated by noise of rate `C(236 m + 7, 2) q²` on the circuit, and the outcome
  distribution is within `(n + 2) C(236 m + 7, 2) q²` of the ideal one (the Steane EC gadget with
  verified ancillas).
* `GSpec.gateLocal_compileG`, `GSpec.trivialRealG`: non-vacuity (the ideal channels act on the
  qubits of their locations; realizations exist).
* `cxIdleCx`, `statDist_le_cxIdleCx`: a concrete instance with EC gadgets on four links.

## What remains (why this is one level only)

* **The compiled circuit is not again a circuit of idles and `CNOT`s.** Its EC locations include
  the preparation of a block in `|0̄⟩` (one seven-qubit location), measurements writing seven
  private copies of a record, and corrections `X^{δ(H b)_k}` controlled by a **nonlinear**
  function (the Hamming decoder `δ`, and `sxDec` in the verifications) of the records. Compiling
  them again requires gadgets for these locations at the next level: an encoder for the
  seven-qubit preparation, and fault-tolerant evaluation of nonlinear classical functions of
  Steane-encoded dephased records. A transversal gadget computes only linear functions of the
  records (`X^{f(w)}` column by column is a codeword times the logical operator only for linear
  `f`), and a single location reading all the records lets one fault corrupt all of them. In the
  book's basic model classical computation is noiseless (Definition 10.1, item 5), which
  `HilbertStrip.ChCircuit` does not model separately. So `toleratesRate_chTower` is not
  instantiated with EC at every level here.
* Gates: idles and `CNOT`s on any input state with any classical post-processing; measurements
  and classically controlled `X` are available in deferred form (a `CNOT` into a block starting in
  `|0⟩`, a `CNOT` from it). `H`, `S`, `T`, mid-circuit preparations and dephasing measurement
  gadgets are not compiled.
* `t = 1`; the unitary \*-decoder of `MBSim` (`dec_unitary`) is kept.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6, 10.10–10.18, Theorems 10.4, 12.5, 14.1, 14.6,
Lemma 14.5, Procedure 14.1, eq. (14.49).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)
  (G : ECGad)

/-- The ideal channel of the location of a slot is the ideal channel of the slot. -/
theorem gate_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    (D.compileG G).gate (FTIx.pos D.blk G.N 6 v s) = D.slotGateG G v s := by
  change D.slotGateG G (D.locEqG G (FTIx.pos D.blk G.N 6 v s)).1
    (D.locEqG G (FTIx.pos D.blk G.N 6 v s)).2 = _
  rw [FTIx.locEq_pos]

/-- The qubits of the location of a slot are the qubits of the slot. -/
theorem blk1G_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    D.blk1G G (FTIx.pos D.blk G.N 6 v s) = D.slotBlkG G v s := by
  change D.slotBlkG G (D.locEqG G (FTIx.pos D.blk G.N 6 v s)).1
    (D.locEqG G (FTIx.pos D.blk G.N 6 v s)).2 = _
  rw [FTIx.locEq_pos]

section Witness

omit [Fintype B] [DecidableEq B] in
/-- The Kraus operators of a map of the next level read in the coordinates of the blocks. -/
theorem kReindex_blkEq_op {Eb : Type} (K : KFam (L1 B Eb)) (a : K.idx) :
    (BlockCode.reindexFam (blkEq B Eb) K).op a = (gOp (K.op a)).submatrix
      (Equiv.piCongrRight fun _ => blkEquiv2 Eb) (Equiv.piCongrRight fun _ => blkEquiv2 Eb) :=
  rfl

omit [Fintype B] [DecidableEq B] in
/-- Equal maps have the same Kraus operators. -/
theorem exists_op_eq {X : Type} {G G' : KFam X} (h : G = G') (x : G.idx) :
    ∃ y : G'.idx, G.op x = G'.op y := by
  subst h
  exact ⟨x, rfl⟩

variable {D G} {F' : Finset (Fin (D.n1G G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (D.compileG G).LocalRealization (D.blk1G G) Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locRG : ℕ → KFam (L1 B Eb) :=
  r.toRealization.toShadow.locN

/-- The locations of the columns of the gadget of `j`. -/
theorem locRG_gad (j : Fin (n + 2)) (i : Fin 7) :
    locRG r (FTIx.start D.blk G.N 6 j + i.val) = r.loc (FTIx.pos D.blk G.N 6 j (Sum.inl i)) :=
  FTIx.locN_pos r.toRealization.toShadow j _ (by rw [FTIx.slotE_inl])

/-- The locations of the EC gadget of the link `k`. -/
theorem locRG_ec (k : D.Lk) (l : Fin G.N) :
    locRG r (FTIx.ecStart D.blk G.N 6 k + l.val) =
      r.loc (FTIx.pos D.blk G.N 6 (D.lay.W.prod k) (Sum.inr (FTIx.segIdx D.blk k, l))) :=
  FTIx.locN_pos r.toRealization.toShadow _ _ (by rw [FTIx.slotE_inr, FTIx.ecStart]; ring)

/-- **The gadget of the location `j`**: the composition of the `7` locations of its columns. -/
noncomputable def gadKG (j : Fin (n + 2)) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  BlockCode.reindexFam (blkEq B Eb) (KFam.chain (locRG r) (FTIx.start D.blk G.N 6 j) 7)

/-- **The EC gadget of the link `k`**: the composition of its `G.N` locations. -/
noncomputable def ecKG (k : D.Lk) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  BlockCode.reindexFam (blkEq B Eb) (KFam.chain (locRG r) (FTIx.ecStart D.blk G.N 6 k) G.N)

/-- The gadget of `j` acts on the blocks of `j` and their environments. -/
theorem isBlockLocal_gadChainG (j : Fin (n + 2)) (a) :
    IsBlockLocal ((KFam.chain (locRG r) (FTIx.start D.blk G.N 6 j) 7).op a)
      ((D.kind j).blk ×ˢ univ) := by
  refine isBlockLocal_chain _ _ 7 (fun i hi => ?_) 7 le_rfl a
  have h := locRG_gad r j ⟨i, hi⟩
  simp only at h
  rw [h]
  intro k
  have hloc := r.loc_local (FTIx.pos D.blk G.N 6 j (Sum.inl ⟨i, hi⟩)) k
  rw [blk1G_posG] at hloc
  exact Matrix.IsSupportedOn.mono hloc (product_subset_product_right (subset_univ _))

/-- The Kraus operators of the EC gadget of `k`, grouped by block. -/
theorem ecKG_op (k : D.Lk) (a) : (ecKG r k).op a =
    (gOp ((KFam.chain (locRG r) (FTIx.ecStart D.blk G.N 6 k) G.N).op a)).submatrix
      (Equiv.piCongrRight fun _ => blkEquiv2 Eb) (Equiv.piCongrRight fun _ => blkEquiv2 Eb) :=
  kReindex_blkEq_op _ _

/-- **The gadget of `j` satisfies the multi-block GPP and GCP** of the Steane code with the
workspaces and environments of the blocks in the syndrome register, with as many faults as
faulty columns. -/
theorem isGaMB_gadKG (e₀ : EnvE2 Eb) (j : Fin (n + 2)) (a) :
    (sCode.envExt (EnvE2 Eb) e₀).IsGaMB 1 (D.blk j) (D.kind j).mat ((gadKG r j).op a)
      (gadFaults (F'.map (D.embG G)) j).card := by
  refine isGaMB_envExt sCode e₀ ?_ fun u u' => ?_
  · exact isSupportedOn_submatrix_piCongr (isSupportedOn_gOp (isBlockLocal_gadChainG r j a)
      fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)
  · change sCode.IsGaMB 1 (D.blk j) (D.kind j).mat
      (dslice u u' ((KFam.chain (locRG r) (FTIx.start D.blk G.N 6 j) 7).op a))
      (gadFaults (F'.map (D.embG G)) j).card
    refine isGaMB_of_mem_span sFrame_zbar sFrame_xbar sFrame_isMinWeight (D.kind j) _
      (dslice_chain_mem (D.kind j) (gadFaults (F'.map (D.embG G)) j) (locRG r)
        (FTIx.start D.blk G.N 6 j) (fun i => ?_) 7 le_rfl a u u')
    rw [locRG_gad]
    intro k w w'
    have hloc := r.loc_local (FTIx.pos D.blk G.N 6 j (Sum.inl i)) k
    rw [blk1G_posG] at hloc
    refine dslice_mem_colOps (D.kind j) (gadFaults (F'.map (D.embG G)) j) i hloc (fun hi => ?_) w w'
    have hF : FTIx.pos D.blk G.N 6 j (Sum.inl i) ∉ F' := fun h =>
      hi ((FTIx.mem_gadFaults_map _ _ _ F' j i).2 h)
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal _ hF
    obtain ⟨y, hy⟩ := exists_op_eq (D.gate_posG G j (Sum.inl i)) (lab k)
    exact ⟨A k, by rw [hK k, hy]; rfl⟩

/-- **The EC gadget of every link satisfies the ECRP and ECCP** of the Steane code with the
workspaces and environments in the syndrome register, with as many faults as faulty locations
of the gadget (the field `ECGad.isECb` for the EC gadgets of the compiled circuit). -/
theorem ecKG_adm (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) (k : D.Lk) (a) :
    ∃ N, (ecKG r k).op a = place1 (D.lay.lblk k) N ∧
      (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 N (ecFaults (F'.map (D.embG G)) k).card := by
  set b := D.lay.lblk k
  set a0 := FTIx.ecStart D.blk G.N 6 k with ha0
  set Fk := (ecFaults (F'.map (D.embG G)) k).map Fin.valEmbedding with hFk
  have hlocal : ∀ l : Fin G.N, ∀ x, IsBlockLocal ((locRG r (a0 + l.val)).op x)
      ({b} ×ˢ G.supp l) := by
    intro l
    rw [ha0, locRG_ec]
    intro x
    have hloc := r.loc_local
      (FTIx.pos D.blk G.N 6 (D.lay.W.prod k) (Sum.inr (FTIx.segIdx D.blk k, l))) x
    rw [blk1G_posG] at hloc
    change IsBlockLocal _
      ({D.lay.lblk (FTIx.seg D.blk (D.lay.W.prod k) (FTIx.segIdx D.blk k))} ×ˢ G.supp l) at hloc
    rwa [FTIx.seg_segIdx] at hloc
  have hsupp : ∀ i < G.N, ∀ x, Matrix.IsSupportedOn
      (X := fun _ : B => (ECQ2 → F2) × (ECQ2 → Eb)) (gOp ((locRG r (a0 + i)).op x)) {b} :=
    fun i hi x =>
    isSupportedOn_gOp (hlocal ⟨i, hi⟩ x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := res_chain b g0 (locRG r) a0 G.N hsupp G.N le_rfl a
  have hloc' : ∀ l < G.N, l ∈ Fk → ∀ x,
      IsBlockLocal ((resK b g0 (locRG r (a0 + l))).op x) (G.supp l) :=
    fun l hl _ x => isBlockLocal_res_gOp (hlocal ⟨l, hl⟩ x) g0
  have hid : ∀ l < G.N, l ∉ Fk → ∀ x, ∃ g A',
      (resK b g0 (locRG r (a0 + l))).op x = (G.gate l).op g ⊗ₖ A' := by
    intro l hl hF x
    have hF' : FTIx.pos D.blk G.N 6 (D.lay.W.prod k) (Sum.inr (FTIx.segIdx D.blk k, ⟨l, hl⟩)) ∉
        F' := fun h => hF (Finset.mem_map.2
      ⟨⟨l, hl⟩, (FTIx.mem_ecFaults_map _ _ _ F' k _).2 h, rfl⟩)
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal _ hF'
    obtain ⟨x', hx'⟩ := exists_op_eq (locRG_ec r k ⟨l, hl⟩) x
    obtain ⟨y, hy⟩ := exists_op_eq (D.gate_posG G _ _) (lab x')
    refine ⟨y, Matrix.of fun e e' => A x' (envLift b g0 e) (envLift b g0 e'), ?_⟩
    change res b g0 (gOp ((locRG r (a0 + l)).op x)) = _
    rw [hx', hK x', hy]
    change res b g0 (gOp (liftI (fun q : ECQ2 => (D.lay.lblk (FTIx.seg D.blk (D.lay.W.prod k)
      (FTIx.segIdx D.blk k)), q)) ((G.gate l).op y) ⊗ₖ A x')) = _
    rw [FTIx.seg_segIdx, res_gOp_liftI_kron]
  have hEC := G.isECb e₀ (fun l => resK b g0 (locRG r l)) a0 Fk hloc' hid p'
  rw [hFk, card_map] at hEC
  refine ⟨_, ?_, hEC⟩
  rw [ecKG_op, eq_place1_res hs g0, place1_submatrix_piCongr]
  exact congrArg (fun N => place1 b (blkOp2 N)) hres

end Witness

section Sim

variable {D G} {F' : Finset (Fin (D.n1G G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (D.compileG G).LocalRealization (D.blk1G G) Eb F')

variable (B Eb) in
/-- The workspaces and environments of the blocks, as the workspace bits of the blocks and the
environments of the qubits of the next level. -/
def wsEnv : (B → EnvE2 Eb) ≃ (B → WSb) × (B × ECQ2 → Eb) :=
  (Equiv.arrowProdEquivProdArrow B (fun _ => WSb) (fun _ => ECQ2 → Eb)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry B ECQ2 Eb).symm)

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- The workspace bits of the blocks. -/
theorem wsEnv_fst (u : B → EnvE2 Eb) : (wsEnv B Eb u).1 = fun b => (u b).1 :=
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- The environments of the qubits of the next level. -/
theorem wsEnv_snd (u : B → EnvE2 Eb) : (wsEnv B Eb u).2 = fun x => (u x.1).2 x.2 :=
  rfl

/-- **The decoded initial state of the workspaces and environments**: the workspaces in `|0⟩`,
the environments in the initial state of the realization. -/
noncomputable def envInitG : Matrix (B → EnvE2 Eb) (B → EnvE2 Eb) ℂ :=
  (vecMulVec (Pi.single (0 : B → WSb) 1) (star (Pi.single (0 : B → WSb) 1)) ⊗ₖ r.env).submatrix
    (wsEnv B Eb) (wsEnv B Eb)

/-- **The decoded initial state of the syndromes, workspaces and environments**: zero
syndromes, workspaces in `|0⟩`, the environments as in the realization. -/
noncomputable def sigma0G :
    Matrix (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb)
      (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb) ℂ :=
  (sCode.synZeroG B ⊗ₖ envInitG r).submatrix (BlockCode.pairEquiv B _ _) (BlockCode.pairEquiv B _ _)

/-- The decoded initial state of the syndrome register is positive semidefinite. -/
theorem sigma0G_psd : (sigma0G r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker
    (((posSemidef_vecMulVec_self_star _).kronecker r.toRealization.env_psd).submatrix _)).submatrix
      _

/-- The decoded initial state of the syndrome register has trace one. -/
theorem sigma0G_trace : (sigma0G r).trace = 1 := by
  rw [sigma0G, DepthOne.trace_submatrix_equiv, trace_kronecker, synZeroG_trace, envInitG,
    DepthOne.trace_submatrix_equiv, trace_kronecker, r.toRealization.env_trace, one_mul, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

/-- The filter of zero syndrome on any block fixes the decoded initial state. -/
theorem place1_filt_mul_sigma0G (e₀ : EnvE2 Eb) (b : B) :
    place1 b ((sCode.envExt (EnvE2 Eb) e₀).filt 0) * sigma0G r = sigma0G r := by
  rw [envExt_filt, place1_kronecker_one, sigma0G, submatrix_mul_equiv, ← mul_kronecker_mul,
    place1_filt_mul_synZeroG, Matrix.one_mul]

/-- **The fault-tolerant simulation `FT(C)` with the EC gadget `G`** of the circuit by the Steane
code, with the workspaces of the EC gadgets and the environments of the qubits carried in the
syndrome register: the gadgets of `mbSimCh`, whose Kraus operators each satisfy the multi-block
GPP and GCP, and EC gadgets satisfying the ECRP and ECCP. -/
noncomputable def simPG (e₀ : EnvE2 Eb) :
    MBSim D.circuit.toCh.shadow D.lay (fun _ : B => (Fin 7 → F2) × EnvE2 Eb)
      (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb) (Fin G.N) (Fin 7) :=
  (sCode.envExt (EnvE2 Eb) e₀).mbSimCh D.circuit.toCh D.lay 1 (Fin G.N) (Fin 7) (sigma0G r)
    (sigma0G_psd r) (sigma0G_trace r)

/-- **The realization of the noisy `FT(C)` given by a realization of the compiled circuit with
block-local faults**: the gadget of `j` is the composition of its `7` columns, the EC gadget of a
link the composition of its `G.N` locations. -/
noncomputable def simRealG (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    (simPG r e₀).Realization (F'.map (D.embG G)) where
  ec := ecKG r
  gad := gadKG r
  ec_adm k := ⟨isTP_kReindex _ (KFam.isTP_chain r.toRealization.toShadow.isTP_locN _ G.N),
    ecKG_adm r e₀ g0 k⟩
  gad_adm j := ⟨isTP_kReindex _ (KFam.isTP_chain r.toRealization.toShadow.isTP_locN _ 7),
    fun a => ⟨(), (isGaMB_gadKG r e₀ j a).isGaMBP 1⟩⟩

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- The data qubits and the workspaces of the register of the next level. -/
theorem qsplit_blkEq (y : B → (Fin 7 → F2) × EnvE2 Eb) :
    qsplit B (blkEq B Eb y).1 = (fun b => (y b).1, fun b => (y b).2.1) := by
  have h : (blkEq B Eb y).1 = (qsplit B).symm (fun b => (y b).1, fun b => (y b).2.1) := rfl
  rw [h, Equiv.apply_symm_apply]

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**: the
encoded input with zero syndromes, the workspaces in `|0⟩`, the environments as in the
realization. -/
theorem initState_simPG (e₀ : EnvE2 Eb) :
    (simPG r e₀).initState =
      r.toRealization.toShadow.initState.submatrix (blkEq B Eb) (blkEq B Eb) := by
  set v : (B → Fin 1 → F2) × (B → Fin Steane713.code.rank → F2) → ℂ :=
    fun p => D.input p.1 * synZ B p.2 with hv
  have h1 : vecMulVec D.input (star D.input) ⊗ₖ sigma0G r =
      (vecMulVec v (star v) ⊗ₖ envInitG r).submatrix
        (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2))
        (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0G, synZeroG, kroneckerMap_apply, submatrix_apply, vecMulVec_apply,
      Pi.star_apply, star_mul', hv, synZ]
    have e1 : (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x, q)) =
        ((x, (BlockCode.pairEquiv B _ _ q).1), (BlockCode.pairEquiv B _ _ q).2) := rfl
    have e2 : (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x', q')) =
        ((x', (BlockCode.pairEquiv B _ _ q').1), (BlockCode.pairEquiv B _ _ q').2) := rfl
    rw [e1, e2]
    ring
  have h2 : (sCode.gDec B)ᴴ * vecMulVec v (star v) * sCode.gDec B =
      vecMulVec (encIn D.input) (star (encIn D.input)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, encIn, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  change ((sCode.envExt (EnvE2 Eb) e₀).gDec B)ᴴ *
    (vecMulVec D.input (star D.input) ⊗ₖ sigma0G r) * (sCode.envExt (EnvE2 Eb) e₀).gDec B = _
  rw [h1, conjTranspose_gDec_envExt_mul, h2]
  ext y y'
  change encIn D.input (fun b => (y b).1) * star (encIn D.input (fun b => (y' b).1)) *
      envInitG r (fun b => (y b).2) (fun b => (y' b).2) =
    (D.compileG G).input (blkEq B Eb y).1 * star ((D.compileG G).input (blkEq B Eb y').1) *
      r.toRealization.env (blkEq B Eb y).2 (blkEq B Eb y').2
  simp only [compileG, qsplit_blkEq, envInitG, submatrix_apply, kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, Pi.single_apply, star_mul', wsEnv_fst, wsEnv_snd]
  change _ * _ * (_ * r.toRealization.env (blkEq B Eb y).2 (blkEq B Eb y').2) = _
  split_ifs <;> simp

/-- **The state of `FT(C)` after the first `v` locations of `C` is the state of the compiled
circuit after its locations for them.** -/
theorem ftState_simRealG (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    ∀ v ≤ n + 2, (simRealG r e₀ g0).ftState v =
      (r.toRealization.toShadow.state (FTIx.start D.blk G.N 6 v)).submatrix (blkEq B Eb)
        (blkEq B Eb) :=
  FTIx.ftState_eq (locRG r) _ _ (initState_simPG r e₀) (fun _ => rfl) fun _ => rfl

/-- A basis state of the blocks with a nonzero entry of the decoder at the logical basis state
`x` is read as `x` by the compiled circuit. -/
theorem read_blkEq_of_gDec_ne_zero (e₀ : EnvE2 Eb) {x : B → Fin 1 → F2}
    {q : B → (Fin Steane713.code.rank → F2) × EnvE2 Eb} {y : B → (Fin 7 → F2) × EnvE2 Eb}
    (h : (sCode.envExt (EnvE2 Eb) e₀).gDec B (x, q) y ≠ 0) :
    (D.compileG G).read (blkEq B Eb y).1 = D.read x := by
  change D.read (dmap (qsplit B (blkEq B Eb y).1).1) = _
  rw [qsplit_blkEq]
  refine congrArg D.read ((decodeBit_eq_iff x fun b => (y b).1).1 fun b => ?_)
  by_contra hne
  have hD : star (sFrame.embed sZero (y b).1 (x b, (q b).1)) *
      (1 : Matrix (EnvE2 Eb) (EnvE2 Eb) ℂ) (q b).2 (y b).2 ≠ 0 :=
    Finset.prod_ne_zero_iff.1 h b (mem_univ b)
  rw [embed_apply_eq_zero sFrame_zbar sFrame_xbar sFrame_dec sZero (q b).1 hne] at hD
  simp at hD

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**: decoding
the final state of `FT(C)` and reading out the logical qubits is reading out the qubits of the
next level and decoding the data qubits of every block with the Hamming decoder (the
workspaces are discarded). -/
theorem out_simRealG [DecidableEq Out] (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    (simRealG r e₀ g0).out = r.toRealization.out := by
  funext o
  have hst := ftState_simRealG r e₀ g0 (n + 2) le_rfl
  rw [FTIx.start_last] at hst
  set N := r.toRealization.toShadow.state (D.n1G G + 2)
  change ∑ x with D.read x = o, ∑ q, (((sCode.envExt (EnvE2 Eb) e₀).gDec B *
    (simRealG r e₀ g0).ftState (n + 2) * ((sCode.envExt (EnvE2 Eb) e₀).gDec B)ᴴ) (x, q)
    (x, q)).re = ∑ σ with (D.compileG G).read σ = o, ∑ e, (N (σ, e) (σ, e)).re
  rw [hst]
  have h := congrArg Complex.re (sum_conj_read ((sCode.envExt (EnvE2 Eb) e₀).gDec_isometry)
    (read := D.read) (rd := fun y => (D.compileG G).read (blkEq B Eb y).1)
    (fun _ _ _ => read_blkEq_of_gDec_ne_zero e₀) (N.submatrix (blkEq B Eb) (blkEq B Eb)) o)
  simp only [Complex.re_sum] at h
  rw [h, Finset.sum_filter, ← (blkEq B Eb).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, Equiv.apply_symm_apply]
  split_ifs <;> simp

end Sim

section Level

variable [Fintype Out] [DecidableEq Out]

/-- **The compiled circuit with the EC gadget `G`, under arbitrary block-local CP faults, is one
level of a tower of channel circuits**: every realization of `FT(C)` with block-local faults
confined to `F'` (every faulty location an arbitrary trace-preserving CP map on its qubits and
their environments, environments of any type) has the outcome distribution of a realization of
the circuit of idles and `CNOT`s with block-local faults confined to the bad locations of `F'`
(Procedure 14.1, at most one fault per exRec). -/
noncomputable def chLevelG [Nonempty B] :
    ChLevel (D.compileG G) (D.blk1G G) D.circuit.toCh D.lay 1 (Fin G.N) (Fin 7) :=
  ChLevel.ofWitness (D.embG G) (fun j _ => D.gate_local j) fun {F'} r => by
    obtain ⟨f⟩ := Matrix.nonempty_of_trace_eq_one _ r.real.toRealization.env_trace
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let e₀ : EnvE2 r.Eb := (0, fun _ => f (b₀, dq 0))
    let g0 : B → (ECQ2 → F2) × (ECQ2 → r.Eb) := fun _ => (0, fun _ => f (b₀, dq 0))
    exact ⟨{ Y := (Fin 7 → F2) × EnvE2 r.Eb
             Rb := (Fin Steane713.code.rank → F2) × EnvE2 r.Eb
             Q := sCode.envExt (EnvE2 r.Eb) e₀
             P := simPG r.real e₀
             dec_eq := rfl
             correct := mbSimCh_correctL (sCode.envExt (EnvE2 r.Eb) e₀)
               (Layout.ofUses_fedOrFresh _) (place1_filt_mul_sigma0G r.real e₀)
             real := simRealG r.real e₀ g0
             out_eq := out_simRealG r.real e₀ g0 }⟩

omit [Fintype Out] [DecidableEq Out] in
/-- **The exRecs of the compiled circuit**: at most `2 m N + 7` locations if every location acts
on at most `m` blocks (two EC gadgets of `N` locations per block, and `7` columns). -/
theorem card_exRecG_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) (j : Fin (n + 2)) :
    #(D.lay.W.exRec (Le := Fin G.N) (Lg := fun _ => Fin 7) j fun _ => false) ≤
      2 * m * G.N + 7 :=
  (D.lay.card_exRec_le_of_card_blk (Le := Fin G.N) (Lg := Fin 7) hm j _).trans (by simp)

/-- **One level of Theorem 10.4 with any EC gadget of the Steane code under arbitrary
block-local CP faults** (Gottesman, Theorems 10.4, 14.6, eq. (14.49)): noise of rate `q` on the
compiled circuit `FT(C)` with the EC gadget `G` between its locations is simulated by noise of
rate `C(2 m N + 7, 2) q²` on the circuit. -/
theorem levelReduces_compileG [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((D.compileG G).noisyLocalAny (D.blk1G G))
      (D.circuit.toCh.noisyLocalAny D.lay.blk) q ((2 * m * G.N + 7).choose 2 * q ^ 2) :=
  (D.chLevelG G).levelReduces (D.card_exRecG_le G hm) I hq

/-- **The accuracy of the compiled circuit with any EC gadget of the Steane code** (Theorem 10.4,
one level, arbitrary block-local CP faults): for every circuit of idles and `CNOT`s of any depth
on blocks acted on at most `m` at a time, any input state and any classical post-processing of
the readout, and every adversarial block-local CP noise of rate at most `q` on its compilation,
the outcome distribution is within `(n + 2) C(2 m N + 7, 2) q²` of the ideal one. -/
theorem statDist_le_compileG [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) {I : Type*}
    [Fintype I] (ν : AdvNoise ((D.compileG G).noisyLocalAny (D.blk1G G)) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out D.circuit.ideal ≤ (n + 2) * ((2 * m * G.N + 7).choose 2 * q ^ 2) := by
  obtain ⟨ν', hout, hrate⟩ := D.levelReduces_compileG G hm I hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  have hid : (D.circuit.toCh.noisyLocalAny D.lay.blk).ideal = D.circuit.ideal :=
    StripCircuit.toCh_ideal _
  rw [hid] at h
  exact_mod_cast h

end Level

/-- **The ideal channels of the slots act on their qubits**: the column gates on the column of
their blocks, the locations of the EC gadgets on the qubits of the location in the block of the
link. -/
theorem slotGateG_local (v : Fin (n + 2)) :
    ∀ (s : D.SlotG G v) (a : (D.slotGateG G v s).idx),
      Matrix.IsSupportedOn (X := fun _ : B × ECQ2 => F2) ((D.slotGateG G v s).op a)
        (D.slotBlkG G v s)
  | Sum.inl i, _ => by
    refine Matrix.IsSupportedOn.mono (isSupportedOn_liftI (colι_injective _ i)
      (Matrix.isSupportedOn_univ _)) fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_product.2 ⟨c.property, mem_singleton_self _⟩
  | Sum.inr (m, l), a => by
    refine Matrix.IsSupportedOn.mono (isSupportedOn_liftI (fun q q' h =>
      (Prod.mk.injEq _ _ _ _ ▸ h).2) (G.loc l l.isLt a)) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hx
    exact mem_product.2 ⟨mem_singleton_self _, hq⟩

/-- **The ideal channels of the compiled circuit act on the qubits of their locations.** -/
theorem gateLocal_compileG : (D.compileG G).GateLocal (D.blk1G G) :=
  fun _ a => D.slotGateG_local G _ _ a

/-- **Realizations of the compiled circuit with block-local faults exist**: the fault-free
realization, with environments of any type. -/
noncomputable def trivialRealG (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : B × ECQ2 → Eb) :
    (D.compileG G).LocalRealization (D.blk1G G) Eb ∅ :=
  ChCircuit.trivialLocalRealization (D.gateLocal_compileG G) Eb e₀

/-! ### The Steane EC gadget with verified ancillas -/

section Steane

variable [Fintype Out] [DecidableEq Out]

/-- **The compiled circuit with error correction, under arbitrary block-local CP faults, is one
level of a tower of channel circuits** (`HilbertMB.ChLevel.sim` discharged for a compilation with
EC gadgets between the locations): every realization of the compiled circuit `FT(C)` with
block-local faults confined to `F'` (every faulty location an arbitrary trace-preserving CP map
on its qubits and their environments, environments of any type) has the outcome distribution of
a realization of the circuit of idles and `CNOT`s with block-local faults confined to the bad
locations of `F'` (Procedure 14.1, at most one fault per exRec). -/
noncomputable def chLevel [Nonempty B] :
    ChLevel D.compileEC D.blk1 D.circuit.toCh D.lay 1 (Fin 118) (Fin 7) :=
  D.chLevelG ECGad.steane

omit [Fintype Out] [DecidableEq Out] in
/-- **The exRecs of the compiled circuit**: at most `236 m + 7` locations if every location acts
on at most `m` blocks (two EC gadgets of `118` locations per block, and `7` columns). -/
theorem card_exRec_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) (j : Fin (n + 2)) :
    #(D.lay.W.exRec (Le := Fin 118) (Lg := fun _ => Fin 7) j fun _ => false) ≤ 236 * m + 7 :=
  (D.card_exRecG_le ECGad.steane hm j).trans (Nat.le_of_eq (by simp only [ECGad.steane]; ring))

/-- **One level of Theorem 10.4 with error correction under arbitrary block-local CP faults**
(Gottesman, Theorems 10.4, 14.6, eq. (14.49), with Theorem 12.5 for the EC gadgets): noise of
rate `q` on the compiled circuit `FT(C)` with Steane EC gadgets with verified ancillas between
its locations is simulated by noise of rate `C(236 m + 7, 2) q²` on the circuit. -/
theorem levelReduces_compileEC [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (D.compileEC.noisyLocalAny D.blk1) (D.circuit.toCh.noisyLocalAny D.lay.blk) q
      ((236 * m + 7).choose 2 * q ^ 2) := by
  have h := D.levelReduces_compileG ECGad.steane hm I hq
  rwa [show 2 * m * ECGad.steane.N + 7 = 236 * m + 7 by simp only [ECGad.steane]; ring] at h

/-- **The accuracy of the compiled circuit with error correction** (Theorem 10.4, one level,
arbitrary block-local CP faults): for every circuit of idles and `CNOT`s of any depth on blocks
acted on at most `m` at a time, any input state and any classical post-processing of the
readout, and every adversarial block-local CP noise of rate at most `q` on its compilation
`FT(C)` (transversal gadgets, Steane EC with verified ancillas on every link), the outcome
distribution is within `(n + 2) C(236 m + 7, 2) q²` of the ideal outcome distribution. -/
theorem statDist_le_compileEC [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) {I : Type*}
    [Fintype I] (ν : AdvNoise (D.compileEC.noisyLocalAny D.blk1) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out D.circuit.ideal ≤ (n + 2) * ((236 * m + 7).choose 2 * q ^ 2) := by
  have h := D.statDist_le_compileG ECGad.steane hm ν hq hν
  rwa [show 2 * m * ECGad.steane.N + 7 = 236 * m + 7 by simp only [ECGad.steane]; ring] at h

omit [Fintype Out] [DecidableEq Out] in
/-- **The ideal channels of `compileEC` act on the qubits of their locations.** -/
theorem gateLocal_compileEC : D.compileEC.GateLocal D.blk1 :=
  D.gateLocal_compileG ECGad.steane

/-- **Realizations of the compiled circuit with block-local faults exist**: the fault-free
realization, with environments of any type. -/
noncomputable def trivialReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : B × ECQ2 → Eb) :
    D.compileEC.LocalRealization D.blk1 Eb ∅ :=
  D.trivialRealG ECGad.steane Eb e₀

end Steane

end GSpec

/-! ### A concrete instance: a circuit using every block three times -/

/-- **Two `CNOT`s separated by an idle on two blocks**, from the input `|1⟩|0⟩`, reading out the
target: every block is acted on by all three locations, so its compilation has EC gadgets on
four links. -/
noncomputable def cxIdleCx : GSpec (Fin 2) 1 F2 where
  kind j := if j = 1 then DGate.idle {0, 1} else DGate.cx 0 1 (by decide)
  input := Pi.single (fun b _ => if b = 0 then 1 else 0) 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read x := x 1 0

theorem cxIdleCx_blk_card (j : Fin 3) : (cxIdleCx.blk j).card ≤ 2 := by
  fin_cases j <;> decide

/-- **The concrete instance of one level of Theorem 10.4 with error correction under arbitrary
block-local CP faults**: for the compiled circuit of `cxIdleCx` (`3 · 7` gadget locations and
four Steane EC gadgets with verified ancillas of `118` locations each), every adversarial
block-local CP noise of rate at most `q` gives an outcome distribution within
`3 · C(479, 2) · q²` of the ideal one. -/
theorem statDist_le_cxIdleCx {I : Type*} [Fintype I]
    (ν : AdvNoise (cxIdleCx.compileEC.noisyLocalAny cxIdleCx.blk1) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out cxIdleCx.circuit.ideal ≤ 3 * (Nat.choose 479 2 * q ^ 2) := by
  have h := cxIdleCx.statDist_le_compileEC cxIdleCx_blk_card ν hq hν
  rw [show 236 * 2 + 7 = 479 from rfl, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

end CompiledEC

end HilbertMB
