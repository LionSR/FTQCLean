/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.Compile

/-!
# One level of Theorem 10.4 for `FT(C)` with an arbitrary EC gadget of the Steane code

The compiled circuit `GSpec.compileG G` of `FTQCSkel.FT.MFUniversal.Compile` (transversal
gadgets, the EC gadget `G` on every link) is one level of a tower of channel circuits
(`HilbertMB.ChLevel`) under arbitrary block-local CP faults: the argument of
`FTQCLean.FT.ExRec.HilbertCompiledECLevel`, which uses of the gadget only the data of `ECGad`.

## Main statements

* `GSpec.isGaMB_gadKG`, `GSpec.ecKG_adm`: the transversal gadgets of the compiled circuit satisfy
  the multi-block GPP and GCP, and its EC gadgets the ECRP and ECCP (the field `ECGad.isECb`).
* `GSpec.chLevelG`: every realization of the compiled circuit with block-local faults
  is a realization of the noisy `FT(C)` with the same outcome distribution.
* `GSpec.levelReduces_compileG`, `GSpec.statDist_le_compileG` (**Theorem 10.4, one level, with
  any EC gadget of the Steane code as channel locations, arbitrary block-local CP faults**):
  rate `q` on the compiled circuit is simulated by rate `C(2 m N + 7, 2) q²` on the circuit.
* `GSpec.gateLocal_compileG`: the ideal channels act on the qubits of their locations.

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

section Positions

/-- The location of the compiled circuit of a slot. -/
def posG (v : Fin (n + 2)) (s : D.SlotG G v) : Fin (D.n1G G + 2) :=
  (D.locEqG G).symm ⟨v, s⟩

/-- The slot of the location of a slot is the slot. -/
theorem locEqG_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    D.locEqG G (D.posG G v s) = ⟨v, s⟩ :=
  (D.locEqG G).apply_symm_apply _

/-- The location of `FT(C)` of the location of a slot is the location of the slot. -/
theorem embG_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    D.embG G (D.posG G v s) = D.slotSiteG G v s := by
  change D.slotSiteG G (D.locEqG G (D.posG G v s)).1 (D.locEqG G (D.posG G v s)).2 = _
  rw [locEqG_posG]

/-- The ideal channel of the location of a slot is the ideal channel of the slot. -/
theorem gate_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    (D.compileG G).gate (D.posG G v s) = D.slotGateG G v s := by
  change D.slotGateG G (D.locEqG G (D.posG G v s)).1 (D.locEqG G (D.posG G v s)).2 = _
  rw [locEqG_posG]

/-- The qubits of the location of a slot are the qubits of the slot. -/
theorem blk1G_posG (v : Fin (n + 2)) (s : D.SlotG G v) :
    D.blk1G G (D.posG G v s) = D.slotBlkG G v s := by
  change D.slotBlkG G (D.locEqG G (D.posG G v s)).1 (D.locEqG G (D.posG G v s)).2 = _
  rw [locEqG_posG]

/-- The first location of the compiled circuit of the EC gadget of the link `k`. -/
noncomputable def ecStartG (k : D.Lk) : ℕ :=
  D.startG G (D.lay.W.prod k) + 7 + G.N * (D.segIdx k : ℕ)

/-- The location `l` of the EC gadget of the link `k` is the location `l` of the EC gadget of `k`
in `FT(C)`. -/
theorem embG_posG_ec (k : D.Lk) (l : Fin G.N) :
    D.embG G (D.posG G (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) = DagExRec.Site.ec k l := by
  rw [embG_posG]
  change DagExRec.Site.ec (D.seg (D.lay.W.prod k) (D.segIdx k)) l = _
  rw [seg_segIdx]

/-- The faulty columns of the gadget of the location `j`. -/
noncomputable def colFG (F' : Finset (Fin (D.n1G G + 2))) (j : Fin (n + 2)) : Finset (Fin 7) :=
  univ.filter fun i => D.posG G j (Sum.inl i) ∈ F'

/-- The faulty locations of the gadget of `j` in `FT(C)` are its faulty columns. -/
theorem gadFaults_mapG (F' : Finset (Fin (D.n1G G + 2))) (j : Fin (n + 2)) :
    gadFaults (F'.map (D.embG G)) j = D.colFG G F' j := by
  ext i
  have h : (DagExRec.Site.gad j i : Site n D.Lk (Fin G.N) (Fin 7)) =
      D.embG G (D.posG G j (Sum.inl i)) :=
    (D.embG_posG G j (Sum.inl i)).symm
  simp only [gadFaults, colFG, mem_filter, mem_univ, true_and, h, mem_map']

/-- The faulty locations of the EC gadget of the link `k`, as numbers. -/
noncomputable def ecFG (F' : Finset (Fin (D.n1G G + 2))) (k : D.Lk) : Finset ℕ :=
  (ecFaults (F'.map (D.embG G)) k).map Fin.valEmbedding

/-- The number of faulty locations of the EC gadget of `k`. -/
theorem card_ecFG (F' : Finset (Fin (D.n1G G + 2))) (k : D.Lk) :
    (D.ecFG G F' k).card = (ecFaults (F'.map (D.embG G)) k).card :=
  card_map _

/-- A location of the EC gadget of `k` that is not faulty as a number is not faulty. -/
theorem posG_notMem_of_notMem_ecFG {F' : Finset (Fin (D.n1G G + 2))} {k : D.Lk} {l : ℕ}
    (hl : l < G.N) (h : l ∉ D.ecFG G F' k) :
    D.posG G (D.lay.W.prod k) (Sum.inr (D.segIdx k, ⟨l, hl⟩)) ∉ F' := by
  intro hF
  refine h (Finset.mem_map.2 ⟨⟨l, hl⟩, ?_, rfl⟩)
  simp only [ecFaults, mem_filter, mem_univ, true_and]
  rw [← embG_posG_ec]
  exact Finset.mem_map_of_mem _ hF

end Positions

section Witness

variable {D G} {F' : Finset (Fin (D.n1G G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (D.compileG G).LocalRealization (D.blk1G G) Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locRG : ℕ → KFam (L1 B Eb) :=
  r.toRealization.toShadow.locN

/-- The location numbered `start v + s` of the realization is the location of the slot `s`. -/
theorem locRG_posG (v : Fin (n + 2)) (s : D.SlotG G v) {m : ℕ}
    (hm : m = D.startG G v + D.slotEG G v s) : locRG r m = r.loc (D.posG G v s) := by
  have hlt : m < D.n1G G + 2 := by rw [hm, ← D.locEqG_symm_val]; exact (D.posG G v s).isLt
  have hp : (⟨m, hlt⟩ : Fin (D.n1G G + 2)) = D.posG G v s :=
    Fin.ext (hm.trans (D.locEqG_symm_val G v s).symm)
  rw [← hp]
  simp only [locRG, StripCircuit.Realization.locN, hlt, dite_true]
  rfl

/-- The locations of the columns of the gadget of `j`. -/
theorem locRG_gad (j : Fin (n + 2)) (i : Fin 7) :
    locRG r (D.startG G j + i.val) = r.loc (D.posG G j (Sum.inl i)) :=
  locRG_posG r j _ (by rw [slotEG_inl])

/-- The locations of the EC gadget of the link `k`. -/
theorem locRG_ec (k : D.Lk) (l : Fin G.N) :
    locRG r (D.ecStartG G k + l.val) =
      r.loc (D.posG G (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) :=
  locRG_posG r _ _ (by rw [slotEG_inr, ecStartG]; ring)

/-- **The gadget of the location `j`**: the composition of the `7` locations of its columns. -/
noncomputable def gadKG (j : Fin (n + 2)) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  kReindex (blkEq B Eb) (KFam.chain (locRG r) (D.startG G j) 7)

/-- **The EC gadget of the link `k`**: the composition of its `G.N` locations. -/
noncomputable def ecKG (k : D.Lk) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  kReindex (blkEq B Eb) (KFam.chain (locRG r) (D.ecStartG G k) G.N)

/-- The gadget of `j` acts on the blocks of `j` and their environments. -/
theorem isBlockLocal_gadChainG (j : Fin (n + 2)) (a) :
    IsBlockLocal ((KFam.chain (locRG r) (D.startG G j) 7).op a) ((D.kind j).blk ×ˢ univ) := by
  refine isBlockLocal_chain _ _ 7 (fun i hi => ?_) 7 le_rfl a
  have h := locRG_gad r j ⟨i, hi⟩
  simp only at h
  rw [h]
  intro k
  have hloc := r.loc_local (D.posG G j (Sum.inl ⟨i, hi⟩)) k
  rw [blk1G_posG] at hloc
  exact Matrix.IsSupportedOn.mono hloc (product_subset_product_right (subset_univ _))

/-- The Kraus operators of the EC gadget of `k`, grouped by block. -/
theorem ecKG_op (k : D.Lk) (a) : (ecKG r k).op a =
    (gOp ((KFam.chain (locRG r) (D.ecStartG G k) G.N).op a)).submatrix
      (Equiv.piCongrRight fun _ => blkEquiv2 Eb) (Equiv.piCongrRight fun _ => blkEquiv2 Eb) :=
  kReindex_blkEq_op _ _

/-- **The gadget of `j` satisfies the multi-block GPP and GCP** of the Steane code with the
workspaces and environments of the blocks in the syndrome register, with as many faults as
faulty columns. -/
theorem isGaMB_gadKG (e₀ : EnvE2 Eb) (j : Fin (n + 2)) (a) :
    (sCode.envExt (EnvE2 Eb) e₀).IsGaMB 1 (D.blk j) (D.kind j).mat ((gadKG r j).op a)
      (D.colFG G F' j).card := by
  refine isGaMB_envExt sCode e₀ ?_ fun u u' => ?_
  · exact isSupportedOn_submatrix_piCongr (isSupportedOn_gOp (isBlockLocal_gadChainG r j a)
      fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)
  · change sCode.IsGaMB 1 (D.blk j) (D.kind j).mat
      (dslice u u' ((KFam.chain (locRG r) (D.startG G j) 7).op a)) (D.colFG G F' j).card
    refine isGaMB_of_mem_span sFrame_zbar sFrame_xbar sFrame_isMinWeight (D.kind j) _
      (dslice_chain_mem (D.kind j) (D.colFG G F' j) (locRG r) (D.startG G j) (fun i => ?_) 7
        le_rfl a u u')
    rw [locRG_gad]
    intro k w w'
    have hloc := r.loc_local (D.posG G j (Sum.inl i)) k
    rw [blk1G_posG] at hloc
    refine dslice_mem_colOps (D.kind j) (D.colFG G F' j) i hloc (fun hi => ?_) w w'
    have hF : D.posG G j (Sum.inl i) ∉ F' := fun h => hi (by simp [colFG, h])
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
  have hlocal : ∀ l : Fin G.N, ∀ x, IsBlockLocal ((locRG r (D.ecStartG G k + l.val)).op x)
      ({b} ×ˢ G.supp l) := by
    intro l
    rw [locRG_ec]
    intro x
    have hloc := r.loc_local (D.posG G (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) x
    rw [blk1G_posG] at hloc
    change IsBlockLocal _ ({D.lay.lblk (D.seg (D.lay.W.prod k) (D.segIdx k))} ×ˢ G.supp l)
      at hloc
    rwa [seg_segIdx] at hloc
  have hsupp : ∀ i < G.N, ∀ x, Matrix.IsSupportedOn
      (X := fun _ : B => (ECQ2 → F2) × (ECQ2 → Eb)) (gOp ((locRG r (D.ecStartG G k + i)).op x))
      {b} := fun i hi x =>
    isSupportedOn_gOp (hlocal ⟨i, hi⟩ x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := res_chain b g0 (locRG r) (D.ecStartG G k) G.N hsupp G.N le_rfl a
  have hloc' : ∀ l < G.N, l ∈ D.ecFG G F' k → ∀ x,
      IsBlockLocal ((resK b g0 (locRG r (D.ecStartG G k + l))).op x) (G.supp l) :=
    fun l hl _ x => isBlockLocal_res_gOp (hlocal ⟨l, hl⟩ x) g0
  have hid : ∀ l < G.N, l ∉ D.ecFG G F' k → ∀ x, ∃ g A',
      (resK b g0 (locRG r (D.ecStartG G k + l))).op x = (G.gate l).op g ⊗ₖ A' := by
    intro l hl hF x
    have hF' := D.posG_notMem_of_notMem_ecFG G hl hF
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal _ hF'
    obtain ⟨x', hx'⟩ := exists_op_eq (locRG_ec r k ⟨l, hl⟩) x
    obtain ⟨y, hy⟩ := exists_op_eq (D.gate_posG G _ _) (lab x')
    refine ⟨y, Matrix.of fun e e' => A x' (envLift b g0 e) (envLift b g0 e'), ?_⟩
    change res b g0 (gOp ((locRG r (D.ecStartG G k + l)).op x)) = _
    rw [hx', hK x', hy]
    change res b g0 (gOp (liftI (fun q : ECQ2 => (D.lay.lblk (D.seg (D.lay.W.prod k)
      (D.segIdx k)), q)) ((G.gate l).op y) ⊗ₖ A x')) = _
    rw [seg_segIdx, res_gOp_liftI_kron]
  have hEC := G.isECb e₀ (fun l => resK b g0 (locRG r l)) (D.ecStartG G k) (D.ecFG G F' k)
    hloc' hid p'
  rw [D.card_ecFG] at hEC
  refine ⟨_, ?_, hEC⟩
  rw [ecKG_op, eq_place1_res hs g0, place1_submatrix_piCongr]
  exact congrArg (fun N => place1 b (blkOp2 N)) hres

end Witness

section Sim

variable {D G} {F' : Finset (Fin (D.n1G G + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : (D.compileG G).LocalRealization (D.blk1G G) Eb F')

/-- The first location of the EC gadget of the `m`-th link leaving `v`. -/
theorem ecStartG_seg (v : Fin (n + 2)) (m : Fin (D.cnt v)) :
    D.ecStartG G (D.seg v m) = D.startG G v + 7 + G.N * m := by
  rw [ecStartG, segIdx_seg, D.prod_seg]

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
  (sCode.synZeroG B ⊗ₖ envInitG r).submatrix (eP B _ _) (eP B _ _)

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
    fun a => ⟨(), by rw [D.gadFaults_mapG]; exact (isGaMB_gadKG r e₀ j a).isGaMBP 1⟩⟩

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
        ((x, (eP B _ _ q).1), (eP B _ _ q).2) := rfl
    have e2 : (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x', q')) =
        ((x', (eP B _ _ q').1), (eP B _ _ q').2) := rfl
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

/-- The locations of the compiled circuit for all locations of the circuit are all of them. -/
theorem startG_last : D.startG G (n + 2) = D.n1G G + 2 := by
  rw [← D.totalG_eq G, totalG, startG, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [lenNG, v.isLt]

/-- The state after `a + m` locations is the chain of the `m` locations after `a` applied to the
state after `a` locations. -/
theorem state_addG (a m : ℕ) :
    r.toRealization.toShadow.state (a + m) =
      (KFam.chain (locRG r) a m).app (r.toRealization.toShadow.state a) := by
  rw [StripCircuit.Realization.state, StripCircuit.Realization.state, KFam.app_chain_add,
    zero_add]

/-- The gadget of `j` acts as the stretch of the compiled circuit of its columns. -/
theorem gadKG_app (j : Fin (n + 2)) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    (gadKG r j).app (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locRG r) (D.startG G j) 7).app Y).submatrix (blkEq B Eb) (blkEq B Eb) :=
  app_kReindex _ _ _

/-- The EC gadget of `k` acts as the stretch of the compiled circuit of its locations. -/
theorem ecKG_app (k : D.Lk) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    (ecKG r k).app (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locRG r) (D.ecStartG G k) G.N).app Y).submatrix (blkEq B Eb) (blkEq B Eb) :=
  app_kReindex _ _ _

/-- **The EC gadgets of the links leaving `v`, in the order of the compiled circuit**, act as the
corresponding stretch of the compiled circuit. -/
theorem app_listComp_segLG (v : Fin (n + 2)) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    ∀ m ≤ D.cnt v, (KFam.listComp (((D.segL v).take m).reverse.map (ecKG r))).app
        (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locRG r) (D.startG G v + 7) (G.N * m)).app Y).submatrix (blkEq B Eb)
        (blkEq B Eb)
  | 0, _ => by
    simp [KFam.listComp, KFam.chain, KFam.app_one]
  | m + 1, hm => by
    have hlt : m < (D.segL v).length := by rw [length_segL]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, KFam.listComp,
      KFam.app_comp, app_listComp_segLG v Y m (by omega)]
    have hseg : (D.segL v)[m] = D.seg v ⟨m, by omega⟩ := rfl
    rw [hseg, ecKG_app, ecStartG_seg, show G.N * (m + 1) = G.N * m + G.N by ring,
      KFam.app_chain_add]

/-- **The state of `FT(C)` after the first `v` locations of `C` is the state of the compiled
circuit after its locations for them.** -/
theorem ftState_simRealG (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    ∀ v ≤ n + 2, (simRealG r e₀ g0).ftState v =
      (r.toRealization.toShadow.state (D.startG G v)).submatrix (blkEq B Eb) (blkEq B Eb)
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simPG]
    simp [startG, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simRealG e₀ g0 v (by omega)]
    have hcomm : (simRealG r e₀ g0).Comm (MBSim.outL D.lay ⟨v, hlt⟩) :=
      (simRealG r e₀ g0).comm_of_live (v := v + 1) fun k hk =>
        D.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simRealG r e₀ g0).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
    change (KFam.listComp ((D.outs ⟨v, hlt⟩).toList.map (ecKG r))).app
      ((gadKG r ⟨v, hlt⟩).app _) = _
    rw [gadKG_app]
    have hl := app_listComp_segLG r ⟨v, hlt⟩
      ((KFam.chain (locRG r) (D.startG G v) 7).app
        (r.toRealization.toShadow.state (D.startG G v)))
      (D.cnt ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [length_segL]), segL, List.reverse_reverse] at hl
    rw [hl, startG_succ]
    have hlen : D.lenNG G v = 7 + G.N * D.cnt ⟨v, hlt⟩ := by
      simp [lenNG, hlt, lenG, mul_comm]
    rw [hlen, ← Nat.add_assoc, state_addG, state_addG]

omit [Fintype Eb] [DecidableEq Eb] in
/-- The readout of the compiled circuit reads the decoded data qubits. -/
theorem read_datEqG (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) :
    (D.compileG G).read (datEq B Eb (y, u)).1 = D.read (dmap y) := by
  change D.read (dmap (qsplit B (datEq B Eb (y, u)).1).1) = _
  rw [datEq_fst_eq, Equiv.apply_symm_apply]

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**: decoding
the final state of `FT(C)` and reading out the logical qubits is reading out the qubits of the
next level and decoding the data qubits of every block with the Hamming decoder (the
workspaces are discarded). -/
theorem out_simRealG [DecidableEq Out] (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    (simRealG r e₀ g0).out = r.toRealization.out := by
  funext o
  have hst := ftState_simRealG r e₀ g0 (n + 2) le_rfl
  rw [startG_last] at hst
  set N := r.toRealization.toShadow.state (D.n1G G + 2) with hN
  set Ge := (sCode.envExt (EnvE2 Eb) e₀).gDec B
  set f : (B → Fin 7 → F2) → (B → EnvE2 Eb) → ℝ :=
    fun y u => (N (datEq B Eb (y, u)) (datEq B Eb (y, u))).re with hf
  change ∑ x with D.read x = o, ∑ q, ((Ge * (simRealG r e₀ g0).ftState (n + 2) * Geᴴ) (x, q)
    (x, q)).re = ∑ σ with (D.compileG G).read σ = o, ∑ e, (N (σ, e) (σ, e)).re
  rw [hst]
  have step1 : ∀ x, ∑ q, ((Ge * N.submatrix (blkEq B Eb) (blkEq B Eb) * Geᴴ) (x, q) (x, q)).re =
      ∑ y with dmap y = x, ∑ u, f y u := by
    intro x
    rw [← Complex.re_sum, sum_conj_gDec_envExt_apply]
    simp only [sum_gDec_conj_apply sFrame_zbar sFrame_xbar sFrame_dec sZero x, Complex.re_sum]
    rw [Finset.sum_comm, Finset.filter_congr (fun y _ => decodeBit_eq_iff x y)]
    rfl
  calc ∑ x with D.read x = o, ∑ q, ((Ge * N.submatrix (blkEq B Eb) (blkEq B Eb) * Geᴴ) (x, q)
        (x, q)).re
      = ∑ x with D.read x = o, ∑ y with dmap y = x, ∑ u, f y u :=
        Finset.sum_congr rfl fun x _ => step1 x
    _ = ∑ y with D.read (dmap y) = o, ∑ u, f y u := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun y => D.read (dmap y) = o)
          (t := univ.filter fun x => D.read x = o) (g := dmap)
          (fun y hy => by simpa using hy)]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
        have hx' := (mem_filter.1 hx).2
        exact ⟨fun h => ⟨h ▸ hx', h⟩, fun h => h.2⟩
    _ = ∑ q : (B → Fin 7 → F2) × (B → EnvE2 Eb),
          if (D.compileG G).read (datEq B Eb q).1 = o then
            (N (datEq B Eb q) (datEq B Eb q)).re else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [read_datEqG]
        split_ifs <;> simp [hf]
    _ = ∑ σ with (D.compileG G).read σ = o, ∑ e, (N (σ, e) (σ, e)).re := by
        rw [(datEq B Eb).sum_comp fun p =>
          if (D.compileG G).read p.1 = o then (N p p).re else 0, Fintype.sum_prod_type,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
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
    obtain ⟨f⟩ := nonempty_of_trace_eq_one r.real.toRealization.env_trace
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

/-- **At most one link leaves a location per block it acts on**: the links leaving `v` are the
pairs `(v, b)` with `b` a block of `v`. -/
theorem cnt_le_card_blk (v : Fin (n + 2)) : D.cnt v ≤ (D.blk v).card := by
  refine Finset.card_le_card_of_injOn (fun k => k.val.2) (fun k hk => ?_)
    (fun k hk k' hk' h => ?_)
  · have hv : k.val.1 = v := (mem_filter.1 hk).2
    have hb := k.property.1
    rw [hv] at hb
    exact hb
  · have hv : k.val.1 = v := (mem_filter.1 hk).2
    have hv' : k'.val.1 = v := (mem_filter.1 hk').2
    exact Subtype.ext (Prod.ext (hv.trans hv'.symm) h)

/-- **The size of the compiled circuit**: at most `7 + m N` locations per location of the circuit
if every location acts on at most `m` blocks. -/
theorem n1G_add_two_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) :
    D.n1G G + 2 ≤ (n + 2) * (7 + m * G.N) := by
  rw [← D.totalG_eq G, totalG]
  calc ∑ v, D.lenG G v ≤ ∑ _v : Fin (n + 2), (7 + m * G.N) :=
        Finset.sum_le_sum fun v _ => by
          have := Nat.mul_le_mul_right G.N ((D.cnt_le_card_blk v).trans (hm v))
          simp only [lenG]
          omega
    _ = (n + 2) * (7 + m * G.N) := by simp

end GSpec

end CompiledEC

end HilbertMB
