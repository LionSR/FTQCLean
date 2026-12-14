/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCompiledEC

/-!
# One level of Theorem 10.4 with error correction under arbitrary block-local CP faults

The compiled circuit `GSpec.compileEC` of `FTQCLean.FT.ExRec.HilbertCompiledEC` (transversal
gadgets, the Steane EC gadget with verified ancillas on every link) is shown to be one level of a
tower of channel circuits (`HilbertMB.ChLevel`): every realization with arbitrary block-local CP
faults (each faulty location an arbitrary trace-preserving CP map on its qubits and their
environments, environments of any type, possibly entangled) is a realization of the noisy
`FT(C)` of `BlockCode.mbSimCh` for the Steane code with the workspaces and environments in the
syndrome register, with the same outcome distribution (`HilbertMB.ChWitness`). With
`ChLevel.levelReduces` this gives one level of the threshold theorem with error correction.

## Main results

* `res_chain`, `isECb_chain`: the EC gadget of a link, read on the qubits of its block, is a
  chain of maps satisfying the hypotheses of Theorem 12.5 (`SteaneCh.ftGad_isECb`): it satisfies
  the ECRP and ECCP with as many faults as faulty locations.
* `GSpec.isGaMB_gadK` (**multi-block GPP and GCP of the transversal gadgets with the workspaces**)
  and `GSpec.ecK_adm` (**ECRP and ECCP of the EC gadgets of the compiled circuit**).
* `GSpec.initState_simP`, `GSpec.ftState_simReal`, `GSpec.out_simReal`: the realization of the
  compiled circuit is a realization of `FT(C)` (the EC gadgets of the links leaving a location in
  the order of the compiled circuit, `GSpec.app_listComp_segL`) with the same outcome
  distribution.
* `GSpec.chLevel` (**`ChLevel.sim` discharged for a compiled circuit with EC between its
  locations**, any depth).
* `GSpec.levelReduces_compileEC`, `GSpec.statDist_le_compileEC` (**Theorem 10.4, one level, with
  error correction, under arbitrary block-local CP faults**): for every circuit of idles and
  `CNOT`s of any depth whose locations act on at most `m` blocks, noise of rate `q` on its
  compilation is simulated by noise of rate `C(236 m + 7, 2) q²` on the circuit, and the outcome
  distribution is within `(n + 2) C(236 m + 7, 2) q²` of the ideal one.
* `GSpec.gateLocal_compileEC`, `GSpec.trivialReal`: non-vacuity (the ideal channels act on the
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

/-! ### The EC gadget of one block, read on the qubits of the block -/

section ECBlock

variable {B Q E : Type} [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q]

/-- The restriction to one block of a map of the next level. -/
def resK (b : B) (g0 : B → (Q → F2) × (Q → E))
    (K : KFam ((B × Q → F2) × (B × Q → E))) : KFam ((Q → F2) × (Q → E)) :=
  ⟨K.idx, fun x => res b g0 (gOp (K.op x))⟩

/-- **The restriction of an ideal location placed on the block `b`** is the ideal location times
the restricted environment operator. -/
theorem res_gOp_liftI_kron (b : B) (g0 : B → (Q → F2) × (Q → E))
    (G : Matrix (Q → F2) (Q → F2) ℂ) (A : Matrix (B × Q → E) (B × Q → E) ℂ) :
    res b g0 (gOp (liftI (fun q : Q => (b, q)) G ⊗ₖ A)) =
      G ⊗ₖ Matrix.of fun e e' => A (envLift b g0 e) (envLift b g0 e') := by
  ext ⟨σ, e⟩ ⟨σ', e'⟩
  simp only [res, gOp, of_apply, submatrix_apply, grp_symm_update, kroneckerMap_apply, liftI]
  have hoff : OffImg (fun q : Q => (b, q)) (fun x => if x.1 = b then σ x.2 else (g0 x.1).1 x.2)
      (fun x => if x.1 = b then σ' x.2 else (g0 x.1).1 x.2) := by
    rintro ⟨c, q⟩ hcq
    have hc : c ≠ b := fun h => hcq q (by rw [h])
    simp [hc]
  rw [ite_eq_left hoff]
  congr 2 <;> funext q <;> simp

omit [DecidableEq B] [DecidableEq Q] in
theorem gOp_one [DecidableEq E] :
    gOp (1 : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ) = 1 :=
  submatrix_one_equiv _

/-- **A chain of maps on the qubits of the block `b`, grouped by block, acts on the block `b`,
and its restriction to the block is the chain of the restrictions.** -/
theorem res_chain [Fintype E] [DecidableEq E] (b : B) (g0 : B → (Q → F2) × (Q → E))
    (f : ℕ → KFam ((B × Q → F2) × (B × Q → E))) (a0 N : ℕ)
    (hf : ∀ i < N, ∀ x, ManyBody.IsSupportedOn (X := fun _ : B => (Q → F2) × (Q → E))
      (gOp ((f (a0 + i)).op x)) {b}) :
    ∀ m ≤ N, ∀ p, ManyBody.IsSupportedOn (X := fun _ : B => (Q → F2) × (Q → E))
        (gOp ((KFam.chain f a0 m).op p)) {b} ∧
      ∃ p', res b g0 (gOp ((KFam.chain f a0 m).op p)) =
        (KFam.chain (fun l => resK b g0 (f l)) a0 m).op p'
  | 0, _, _ => by
    change ManyBody.IsSupportedOn (gOp 1) {b} ∧ ∃ _p' : Unit, res b g0 (gOp 1) = 1
    rw [gOp_one]
    refine ⟨ManyBody.isSupportedOn_one _, (), ?_⟩
    conv_lhs => rw [← place1_one (B := B) b]
    exact res_place1 b g0 1
  | m + 1, hm, p => by
    obtain ⟨h1, p', h2⟩ := res_chain b g0 f a0 N hf m (by omega) p.1
    refine ⟨?_, (p', p.2), ?_⟩
    · change ManyBody.IsSupportedOn (gOp ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1)) {b}
      rw [gOp_mul]
      exact (hf m (by omega) p.2).mul h1
    · change res b g0 (gOp ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1)) =
        res b g0 (gOp ((f (a0 + m)).op p.2)) *
          (KFam.chain (fun l => resK b g0 (f l)) a0 m).op p'
      rw [gOp_mul, res_mul (hf m (by omega) p.2) h1, h2]

end ECBlock

/-! ### Theorem 12.5 for a chain of maps on the qubits of one block -/

section ECChain

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The Steane EC gadget with verified ancillas, as any chain of maps on the qubits of one
block, satisfies the ECRP and ECCP** (Theorem 12.5, `t = 1`, plain location count): if the
maps at the faulty locations `F` act on the qubits of their locations and their environments
and the others are ideal Kraus operators times environment operators, every Kraus operator of
the chain satisfies the decoded ECRP and ECCP with `#F` faults (the argument of
`SteaneCh.ftGad_isECb`, without the trace-preservation of the environment operators). -/
theorem isECb_chain (e₀ : EnvE2 Eb) (f : ℕ → KFam (Reg2 × (ECQ2 → Eb))) (a0 : ℕ)
    (F : Finset ℕ) (hloc : ∀ l < 118, l ∈ F → ∀ k, IsBlockLocal ((f (a0 + l)).op k) (ftSupp l))
    (hid : ∀ l < 118, l ∉ F → ∀ k, ∃ g A, (f (a0 + l)).op k = (ftGate l).op g ⊗ₖ A)
    (p : (KFam.chain f a0 118).idx) :
    (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 ((KFam.chain f a0 118).op p)) F.card := by
  by_cases hF1 : F.card ≤ 1
  · refine steaneEC_envExt_isECb sFrame_isMinWeight e₀ fun u u' => ?_
    have hmem : ∀ e e' : ECQ2 → Eb, esl e e' ((KFam.chain f a0 118).op p) ∈
        Submodule.span ℂ (prodSet (ftLocSet F) 118) := by
      refine esl_chain_mem f a0 (ftLocSet F) 118 (fun l hl k e e' => ?_) 118 le_rfl p
      by_cases hF : l ∈ F
      · rw [ftLocSet, ite_eq_left hF, faultSet2, HilbertMB.SteaneCh.span_range_piKronecker_ite]
        exact DepthOne.isSupportedOn_esl (hloc l hl hF k) e e'
      · rw [ftLocSet, ite_eq_right hF]
        obtain ⟨g, A, hK⟩ := hid l hl hF k
        rw [hK, esl_kron]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    obtain ⟨⟨a, b, r, x⟩, e⟩ := u
    obtain ⟨⟨a', b', r', x'⟩, e'⟩ := u'
    rw [esl_blkOp2]
    have h := hmem e e'
    generalize esl e e' ((KFam.chain f a0 118).op p) = M at h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, hY, rfl⟩ := hy
      exact ftSl_mem hF1 hY a b a' b' r r' x x'
    | zero =>
      have : vsl a b a' b' (rslR r r' (xsl x x' 0)) = 0 := by ext; rfl
      rw [this]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz =>
      rw [xsl_add, rslR_add, vsl_add]
      exact Submodule.add_mem _ hy hz
    | smul c y _ hy =>
      rw [xsl_smul, rslR_smul, vsl_smul]
      exact Submodule.smul_mem _ c hy
  · exact isECb_of_lt _ (t := 1) (by omega) _

end ECChain

/-! ### The compiled circuit with block-local faults is a fault-tolerant simulation -/

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

section Positions

/-- The location of the compiled circuit of a slot. -/
def pos (v : Fin (n + 2)) (s : D.Slot v) : Fin (D.n1 + 2) :=
  D.locEq.symm ⟨v, s⟩

theorem locEq_pos (v : Fin (n + 2)) (s : D.Slot v) : D.locEq (D.pos v s) = ⟨v, s⟩ :=
  D.locEq.apply_symm_apply _

theorem emb_pos (v : Fin (n + 2)) (s : D.Slot v) : D.emb (D.pos v s) = D.slotSite v s := by
  change D.slotSite (D.locEq (D.pos v s)).1 (D.locEq (D.pos v s)).2 = _
  rw [locEq_pos]

theorem gate_pos (v : Fin (n + 2)) (s : D.Slot v) :
    D.compileEC.gate (D.pos v s) = D.slotGate v s := by
  change D.slotGate (D.locEq (D.pos v s)).1 (D.locEq (D.pos v s)).2 = _
  rw [locEq_pos]

theorem blk1_pos (v : Fin (n + 2)) (s : D.Slot v) : D.blk1 (D.pos v s) = D.slotBlk v s := by
  change D.slotBlk (D.locEq (D.pos v s)).1 (D.locEq (D.pos v s)).2 = _
  rw [locEq_pos]

/-- The first location of the compiled circuit of the EC gadget of the link `k`. -/
noncomputable def ecStart (k : D.Lk) : ℕ :=
  D.start (D.lay.W.prod k) + 7 + 118 * (D.segIdx k : ℕ)

theorem emb_pos_ec (k : D.Lk) (l : Fin 118) :
    D.emb (D.pos (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) = DagExRec.Site.ec k l := by
  rw [emb_pos]
  change DagExRec.Site.ec (D.seg (D.lay.W.prod k) (D.segIdx k)) l = _
  rw [seg_segIdx]

/-- The faulty columns of the gadget of the location `j`. -/
noncomputable def colF (F' : Finset (Fin (D.n1 + 2))) (j : Fin (n + 2)) : Finset (Fin 7) :=
  univ.filter fun i => D.pos j (Sum.inl i) ∈ F'

theorem gadFaults_map (F' : Finset (Fin (D.n1 + 2))) (j : Fin (n + 2)) :
    gadFaults (F'.map D.emb) j = D.colF F' j := by
  ext i
  have h : (DagExRec.Site.gad j i : Site n D.Lk (Fin 118) (Fin 7)) = D.emb (D.pos j (Sum.inl i)) :=
    (D.emb_pos j (Sum.inl i)).symm
  simp only [gadFaults, colF, mem_filter, mem_univ, true_and, h, mem_map']

/-- The faulty locations of the EC gadget of the link `k`, as numbers. -/
noncomputable def ecF (F' : Finset (Fin (D.n1 + 2))) (k : D.Lk) : Finset ℕ :=
  (ecFaults (F'.map D.emb) k).map Fin.valEmbedding

theorem card_ecF (F' : Finset (Fin (D.n1 + 2))) (k : D.Lk) :
    (D.ecF F' k).card = (ecFaults (F'.map D.emb) k).card :=
  card_map _

theorem pos_notMem_of_notMem_ecF {F' : Finset (Fin (D.n1 + 2))} {k : D.Lk} {l : ℕ}
    (hl : l < 118) (h : l ∉ D.ecF F' k) :
    D.pos (D.lay.W.prod k) (Sum.inr (D.segIdx k, ⟨l, hl⟩)) ∉ F' := by
  intro hF
  refine h (Finset.mem_map.2 ⟨⟨l, hl⟩, ?_, rfl⟩)
  simp only [ecFaults, mem_filter, mem_univ, true_and]
  rw [← emb_pos_ec]
  exact Finset.mem_map_of_mem _ hF

end Positions

section Witness

omit [Fintype B] [DecidableEq B] in
theorem kReindex_blkEq_op {Eb : Type} (K : KFam (L1 B Eb)) (a : K.idx) :
    (kReindex (blkEq B Eb) K).op a = (gOp (K.op a)).submatrix
      (Equiv.piCongrRight fun _ => blkEquiv2 Eb) (Equiv.piCongrRight fun _ => blkEquiv2 Eb) :=
  rfl

omit [Fintype B] [DecidableEq B] in
theorem exists_op_eq {X : Type} {G G' : KFam X} (h : G = G') (x : G.idx) :
    ∃ y : G'.idx, G.op x = G'.op y := by
  subst h
  exact ⟨x, rfl⟩

variable {D} {F' : Finset (Fin (D.n1 + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : D.compileEC.LocalRealization D.blk1 Eb F')

/-- The locations of the realization, numbered in time order. -/
noncomputable abbrev locR : ℕ → KFam (L1 B Eb) :=
  r.toRealization.toShadow.locN

theorem locR_pos (v : Fin (n + 2)) (s : D.Slot v) {m : ℕ}
    (hm : m = D.start v + D.slotE v s) : locR r m = r.loc (D.pos v s) := by
  have hlt : m < D.n1 + 2 := by rw [hm, ← D.locEq_symm_val]; exact (D.pos v s).isLt
  have hp : (⟨m, hlt⟩ : Fin (D.n1 + 2)) = D.pos v s :=
    Fin.ext (hm.trans (D.locEq_symm_val v s).symm)
  rw [← hp]
  simp only [locR, StripCircuit.Realization.locN, hlt, dite_true]
  rfl

theorem locR_gad (j : Fin (n + 2)) (i : Fin 7) :
    locR r (D.start j + i.val) = r.loc (D.pos j (Sum.inl i)) :=
  locR_pos r j _ (by rw [slotE_inl])

theorem locR_ec (k : D.Lk) (l : Fin 118) :
    locR r (D.ecStart k + l.val) = r.loc (D.pos (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) :=
  locR_pos r _ _ (by rw [slotE_inr, ecStart]; ring)

/-- **The gadget of the location `j`**: the composition of the `7` locations of its columns. -/
noncomputable def gadK (j : Fin (n + 2)) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  kReindex (blkEq B Eb) (KFam.chain (locR r) (D.start j) 7)

/-- **The EC gadget of the link `k`**: the composition of its `118` locations. -/
noncomputable def ecK (k : D.Lk) : KFam (B → (Fin 7 → F2) × EnvE2 Eb) :=
  kReindex (blkEq B Eb) (KFam.chain (locR r) (D.ecStart k) 118)

theorem isBlockLocal_gadChain (j : Fin (n + 2)) (a) :
    IsBlockLocal ((KFam.chain (locR r) (D.start j) 7).op a) ((D.kind j).blk ×ˢ univ) := by
  refine isBlockLocal_chain _ _ 7 (fun i hi => ?_) 7 le_rfl a
  have h := locR_gad r j ⟨i, hi⟩
  simp only at h
  rw [h]
  intro k
  have hloc := r.loc_local (D.pos j (Sum.inl ⟨i, hi⟩)) k
  rw [blk1_pos] at hloc
  exact ManyBody.IsSupportedOn.mono hloc (product_subset_product_right (subset_univ _))

set_option maxRecDepth 10000 in
theorem ecK_op (k : D.Lk) (a) : (ecK r k).op a =
    (gOp ((KFam.chain (locR r) (D.ecStart k) 118).op a)).submatrix
      (Equiv.piCongrRight fun _ => blkEquiv2 Eb) (Equiv.piCongrRight fun _ => blkEquiv2 Eb) :=
  kReindex_blkEq_op _ _

/-- **The gadget of `j` satisfies the multi-block GPP and GCP** of the Steane code with the
workspaces and environments of the blocks in the syndrome register, with as many faults as
faulty columns. -/
theorem isGaMB_gadK (e₀ : EnvE2 Eb) (j : Fin (n + 2)) (a) :
    (sCode.envExt (EnvE2 Eb) e₀).IsGaMB 1 (D.blk j) (D.kind j).mat ((gadK r j).op a)
      (D.colF F' j).card := by
  refine isGaMB_envExt sCode e₀ ?_ fun u u' => ?_
  · exact isSupportedOn_submatrix_piCongr (isSupportedOn_gOp (isBlockLocal_gadChain r j a)
      fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)
  · change sCode.IsGaMB 1 (D.blk j) (D.kind j).mat
      (dslice u u' ((KFam.chain (locR r) (D.start j) 7).op a)) (D.colF F' j).card
    refine isGaMB_of_mem_span sFrame_zbar sFrame_xbar sFrame_isMinWeight (D.kind j) _
      (dslice_chain_mem (D.kind j) (D.colF F' j) (locR r) (D.start j) (fun i => ?_) 7 le_rfl a
        u u')
    rw [locR_gad]
    intro k w w'
    have hloc := r.loc_local (D.pos j (Sum.inl i)) k
    rw [blk1_pos] at hloc
    refine dslice_mem_colOps (D.kind j) (D.colF F' j) i hloc (fun hi => ?_) w w'
    have hF : D.pos j (Sum.inl i) ∉ F' := fun h => hi (by simp [colF, h])
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal _ hF
    obtain ⟨y, hy⟩ := exists_op_eq (D.gate_pos j (Sum.inl i)) (lab k)
    exact ⟨A k, by rw [hK k, hy]; rfl⟩

set_option maxRecDepth 10000 in
/-- **The EC gadget of every link satisfies the ECRP and ECCP** of the Steane code with the
workspaces and environments in the syndrome register, with as many faults as faulty locations
of the gadget (Theorem 12.5 for the EC gadgets of the compiled circuit). -/
theorem ecK_adm (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) (k : D.Lk) (a) :
    ∃ N, (ecK r k).op a = place1 (D.lay.lblk k) N ∧
      (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 N (ecFaults (F'.map D.emb) k).card := by
  set b := D.lay.lblk k
  have hlocal : ∀ l : Fin 118, ∀ x, IsBlockLocal ((locR r (D.ecStart k + l.val)).op x)
      ({b} ×ˢ ftSupp l) := by
    intro l
    rw [locR_ec]
    intro x
    have hloc := r.loc_local (D.pos (D.lay.W.prod k) (Sum.inr (D.segIdx k, l))) x
    rw [blk1_pos] at hloc
    change IsBlockLocal _ ({D.lay.lblk (D.seg (D.lay.W.prod k) (D.segIdx k))} ×ˢ ftSupp l) at hloc
    rwa [seg_segIdx] at hloc
  have hsupp : ∀ i < 118, ∀ x, ManyBody.IsSupportedOn
      (X := fun _ : B => (ECQ2 → F2) × (ECQ2 → Eb)) (gOp ((locR r (D.ecStart k + i)).op x))
      {b} := fun i hi x =>
    isSupportedOn_gOp (hlocal ⟨i, hi⟩ x) fun y hy => (mem_product.1 hy).1
  obtain ⟨hs, p', hres⟩ := res_chain b g0 (locR r) (D.ecStart k) 118 hsupp 118 le_rfl a
  have hloc' : ∀ l < 118, l ∈ D.ecF F' k → ∀ x,
      IsBlockLocal ((resK b g0 (locR r (D.ecStart k + l))).op x) (ftSupp l) :=
    fun l hl _ x => isBlockLocal_res_gOp (hlocal ⟨l, hl⟩ x) g0
  have hid : ∀ l < 118, l ∉ D.ecF F' k → ∀ x, ∃ g A',
      (resK b g0 (locR r (D.ecStart k + l))).op x = (ftGate l).op g ⊗ₖ A' := by
    intro l hl hF x
    have hF' := D.pos_notMem_of_notMem_ecF hl hF
    obtain ⟨lab, A, hK, -⟩ := r.loc_ideal _ hF'
    obtain ⟨x', hx'⟩ := exists_op_eq (locR_ec r k ⟨l, hl⟩) x
    obtain ⟨y, hy⟩ := exists_op_eq (D.gate_pos _ _) (lab x')
    refine ⟨y, Matrix.of fun e e' => A x' (envLift b g0 e) (envLift b g0 e'), ?_⟩
    change res b g0 (gOp ((locR r (D.ecStart k + l)).op x)) = _
    rw [hx', hK x', hy]
    change res b g0 (gOp (liftI (fun q : ECQ2 => (D.lay.lblk (D.seg (D.lay.W.prod k)
      (D.segIdx k)), q)) ((ftGate l).op y) ⊗ₖ A x')) = _
    rw [seg_segIdx, res_gOp_liftI_kron]
  have hEC := isECb_chain e₀ (fun l => resK b g0 (locR r l)) (D.ecStart k) (D.ecF F' k) hloc' hid
    p'
  rw [D.card_ecF] at hEC
  refine ⟨_, ?_, hEC⟩
  rw [ecK_op, eq_place1_res hs g0, place1_submatrix_piCongr]
  exact congrArg (fun N => place1 b (blkOp2 N)) hres

end Witness

section Sim

variable {D} {F' : Finset (Fin (D.n1 + 2))} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (r : D.compileEC.LocalRealization D.blk1 Eb F')

theorem segIdx_seg (v : Fin (n + 2)) (m : Fin (D.cnt v)) :
    (D.segIdx (D.seg v m) : ℕ) = m := by
  change (D.segL (D.lay.W.prod (D.seg v m))).idxOf (D.seg v m) = m
  rw [D.prod_seg]
  have hnd : (D.segL v).Nodup := List.nodup_reverse.2 (Finset.nodup_toList _)
  exact hnd.idxOf_getElem _ _

theorem ecStart_seg (v : Fin (n + 2)) (m : Fin (D.cnt v)) :
    D.ecStart (D.seg v m) = D.start v + 7 + 118 * m := by
  rw [ecStart, segIdx_seg, D.prod_seg]

variable (B Eb) in
/-- The workspaces and environments of the blocks, as the workspace bits of the blocks and the
environments of the qubits of the next level. -/
def wsEnv : (B → EnvE2 Eb) ≃ (B → WSb) × (B × ECQ2 → Eb) :=
  (Equiv.arrowProdEquivProdArrow B (fun _ => WSb) (fun _ => ECQ2 → Eb)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry B ECQ2 Eb).symm)

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
theorem wsEnv_fst (u : B → EnvE2 Eb) : (wsEnv B Eb u).1 = fun b => (u b).1 :=
  rfl

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
theorem wsEnv_snd (u : B → EnvE2 Eb) : (wsEnv B Eb u).2 = fun x => (u x.1).2 x.2 :=
  rfl

/-- **The decoded initial state of the workspaces and environments**: the workspaces in `|0⟩`,
the environments in the initial state of the realization. -/
noncomputable def envInit : Matrix (B → EnvE2 Eb) (B → EnvE2 Eb) ℂ :=
  (vecMulVec (Pi.single (0 : B → WSb) 1) (star (Pi.single (0 : B → WSb) 1)) ⊗ₖ r.env).submatrix
    (wsEnv B Eb) (wsEnv B Eb)

/-- **The decoded initial state of the syndromes, workspaces and environments**: zero
syndromes, workspaces in `|0⟩`, the environments as in the realization. -/
noncomputable def sigma0 :
    Matrix (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb)
      (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb) ℂ :=
  (sCode.synZeroG B ⊗ₖ envInit r).submatrix (eP B _ _) (eP B _ _)

theorem sigma0_psd : (sigma0 r).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker
    (((posSemidef_vecMulVec_self_star _).kronecker r.toRealization.env_psd).submatrix _)).submatrix
      _

theorem sigma0_trace : (sigma0 r).trace = 1 := by
  rw [sigma0, DepthOne.trace_submatrix_equiv, trace_kronecker, synZeroG_trace, envInit,
    DepthOne.trace_submatrix_equiv, trace_kronecker, r.toRealization.env_trace, one_mul, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

theorem place1_filt_mul_sigma0 (e₀ : EnvE2 Eb) (b : B) :
    place1 b ((sCode.envExt (EnvE2 Eb) e₀).filt 0) * sigma0 r = sigma0 r := by
  rw [envExt_filt, place1_kronecker_one, sigma0, submatrix_mul_equiv, ← mul_kronecker_mul,
    place1_filt_mul_synZeroG, Matrix.one_mul]

/-- **The fault-tolerant simulation `FT(C)` with error correction** of the circuit by the Steane
code, with the workspaces of the EC gadgets and the environments of the qubits carried in the
syndrome register: the gadgets of `mbSimCh`, whose Kraus operators each satisfy the multi-block
GPP and GCP, and EC gadgets satisfying the ECRP and ECCP. -/
noncomputable def simP (e₀ : EnvE2 Eb) :
    MBSim D.circuit.toCh.shadow D.lay (fun _ : B => (Fin 7 → F2) × EnvE2 Eb)
      (B → (Fin Steane713.code.rank → F2) × EnvE2 Eb) (Fin 118) (Fin 7) :=
  (sCode.envExt (EnvE2 Eb) e₀).mbSimCh D.circuit.toCh D.lay 1 (Fin 118) (Fin 7) (sigma0 r)
    (sigma0_psd r) (sigma0_trace r)

set_option maxRecDepth 10000 in
/-- **The realization of the noisy `FT(C)` given by a realization of the compiled circuit with
block-local faults**: the gadget of `j` is the composition of its `7` columns, the EC gadget of a
link the composition of its `118` locations. -/
noncomputable def simReal (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    (simP r e₀).Realization (F'.map D.emb) where
  ec := ecK r
  gad := gadK r
  ec_adm k := ⟨isTP_kReindex _ (KFam.isTP_chain r.toRealization.toShadow.isTP_locN _ 118),
    ecK_adm r e₀ g0 k⟩
  gad_adm j := ⟨isTP_kReindex _ (KFam.isTP_chain r.toRealization.toShadow.isTP_locN _ 7),
    fun a => ⟨(), by rw [D.gadFaults_map]; exact (isGaMB_gadK r e₀ j a).isGaMBP 1⟩⟩

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
theorem qsplit_blkEq (y : B → (Fin 7 → F2) × EnvE2 Eb) :
    qsplit B (blkEq B Eb y).1 = (fun b => (y b).1, fun b => (y b).2.1) := by
  have h : (blkEq B Eb y).1 = (qsplit B).symm (fun b => (y b).1, fun b => (y b).2.1) := rfl
  rw [h, Equiv.apply_symm_apply]

/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**: the
encoded input with zero syndromes, the workspaces in `|0⟩`, the environments as in the
realization. -/
theorem initState_simP (e₀ : EnvE2 Eb) :
    (simP r e₀).initState =
      r.toRealization.toShadow.initState.submatrix (blkEq B Eb) (blkEq B Eb) := by
  set v : (B → Fin 1 → F2) × (B → Fin Steane713.code.rank → F2) → ℂ :=
    fun p => D.input p.1 * synZ B p.2 with hv
  have h1 : vecMulVec D.input (star D.input) ⊗ₖ sigma0 r =
      (vecMulVec v (star v) ⊗ₖ envInit r).submatrix
        (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2))
        (eD B (EnvE2 Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0, synZeroG, kroneckerMap_apply, submatrix_apply, vecMulVec_apply,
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
    (vecMulVec D.input (star D.input) ⊗ₖ sigma0 r) * (sCode.envExt (EnvE2 Eb) e₀).gDec B = _
  rw [h1, conjTranspose_gDec_envExt_mul, h2]
  ext y y'
  change encIn D.input (fun b => (y b).1) * star (encIn D.input (fun b => (y' b).1)) *
      envInit r (fun b => (y b).2) (fun b => (y' b).2) =
    D.compileEC.input (blkEq B Eb y).1 * star (D.compileEC.input (blkEq B Eb y').1) *
      r.toRealization.env (blkEq B Eb y).2 (blkEq B Eb y').2
  simp only [compileEC, qsplit_blkEq, envInit, submatrix_apply, kroneckerMap_apply,
    vecMulVec_apply, Pi.star_apply, Pi.single_apply, star_mul', wsEnv_fst, wsEnv_snd]
  change _ * _ * (_ * r.toRealization.env (blkEq B Eb y).2 (blkEq B Eb y').2) = _
  split_ifs <;> simp

theorem start_last : D.start (n + 2) = D.n1 + 2 := by
  rw [← D.total_eq, total, start, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [lenN, v.isLt]

theorem state_add (a m : ℕ) :
    r.toRealization.toShadow.state (a + m) =
      (KFam.chain (locR r) a m).app (r.toRealization.toShadow.state a) := by
  rw [StripCircuit.Realization.state, StripCircuit.Realization.state, KFam.app_chain_add,
    zero_add]

theorem gadK_app (j : Fin (n + 2)) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    (gadK r j).app (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locR r) (D.start j) 7).app Y).submatrix (blkEq B Eb) (blkEq B Eb) :=
  app_kReindex _ _ _

set_option maxRecDepth 10000 in
theorem ecK_app (k : D.Lk) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    (ecK r k).app (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locR r) (D.ecStart k) 118).app Y).submatrix (blkEq B Eb) (blkEq B Eb) :=
  app_kReindex _ _ _

/-- **The EC gadgets of the links leaving `v`, in the order of the compiled circuit**, act as the
corresponding stretch of the compiled circuit. -/
theorem app_listComp_segL (v : Fin (n + 2)) (Y : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    ∀ m ≤ D.cnt v, (KFam.listComp (((D.segL v).take m).reverse.map (ecK r))).app
        (Y.submatrix (blkEq B Eb) (blkEq B Eb)) =
      ((KFam.chain (locR r) (D.start v + 7) (118 * m)).app Y).submatrix (blkEq B Eb)
        (blkEq B Eb)
  | 0, _ => by
    simp [KFam.listComp, KFam.chain, KFam.app_one]
  | m + 1, hm => by
    have hlt : m < (D.segL v).length := by rw [length_segL]; omega
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.map_cons, KFam.listComp,
      KFam.app_comp, app_listComp_segL v Y m (by omega)]
    have hseg : (D.segL v)[m] = D.seg v ⟨m, by omega⟩ := rfl
    rw [hseg, ecK_app, ecStart_seg, show 118 * (m + 1) = 118 * m + 118 by ring,
      KFam.app_chain_add]

set_option maxRecDepth 10000 in
/-- **The state of `FT(C)` after the first `v` locations of `C` is the state of the compiled
circuit after its locations for them.** -/
theorem ftState_simReal (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    ∀ v ≤ n + 2, (simReal r e₀ g0).ftState v =
      (r.toRealization.toShadow.state (D.start v)).submatrix (blkEq B Eb) (blkEq B Eb)
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simP]
    simp [start, StripCircuit.Realization.state, KFam.chain, KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt, ftState_simReal e₀ g0 v (by omega)]
    have hcomm : (simReal r e₀ g0).Comm (MBSim.outL D.lay ⟨v, hlt⟩) :=
      (simReal r e₀ g0).comm_of_live (v := v + 1) fun k hk =>
        D.lay.live_of_prod_eq (mem_filter.1 hk).2
    rw [← (simReal r e₀ g0).chan_listK hcomm, KFam.chan_apply, KFam.chan_apply]
    change (KFam.listComp ((D.outs ⟨v, hlt⟩).toList.map (ecK r))).app
      ((gadK r ⟨v, hlt⟩).app _) = _
    rw [gadK_app]
    have hl := app_listComp_segL r ⟨v, hlt⟩
      ((KFam.chain (locR r) (D.start v) 7).app (r.toRealization.toShadow.state (D.start v)))
      (D.cnt ⟨v, hlt⟩) le_rfl
    rw [List.take_of_length_le (by rw [length_segL]), segL, List.reverse_reverse] at hl
    rw [hl, start_succ]
    have hlen : D.lenN v = 7 + 118 * D.cnt ⟨v, hlt⟩ := by
      simp [lenN, hlt, len, mul_comm]
    rw [hlen, ← Nat.add_assoc, state_add, state_add]

omit [Fintype Eb] [DecidableEq Eb] in
theorem read_datEq (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) :
    D.compileEC.read (datEq B Eb (y, u)).1 = D.read (dmap y) := by
  change D.read (dmap (qsplit B (datEq B Eb (y, u)).1).1) = _
  rw [datEq_fst_eq, Equiv.apply_symm_apply]

/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**: decoding
the final state of `FT(C)` and reading out the logical qubits is reading out the qubits of the
next level and decoding the data qubits of every block with the Hamming decoder (the
workspaces are discarded). -/
theorem out_simReal [DecidableEq Out] (e₀ : EnvE2 Eb) (g0 : B → (ECQ2 → F2) × (ECQ2 → Eb)) :
    (simReal r e₀ g0).out = r.toRealization.out := by
  funext o
  have hst := ftState_simReal r e₀ g0 (n + 2) le_rfl
  rw [start_last] at hst
  set N := r.toRealization.toShadow.state (D.n1 + 2) with hN
  set Ge := (sCode.envExt (EnvE2 Eb) e₀).gDec B
  set f : (B → Fin 7 → F2) → (B → EnvE2 Eb) → ℝ :=
    fun y u => (N (datEq B Eb (y, u)) (datEq B Eb (y, u))).re with hf
  change ∑ x with D.read x = o, ∑ q, ((Ge * (simReal r e₀ g0).ftState (n + 2) * Geᴴ) (x, q)
    (x, q)).re = ∑ σ with D.compileEC.read σ = o, ∑ e, (N (σ, e) (σ, e)).re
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
          if D.compileEC.read (datEq B Eb q).1 = o then
            (N (datEq B Eb q) (datEq B Eb q)).re else 0 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [read_datEq]
        split_ifs <;> simp [hf]
    _ = ∑ σ with D.compileEC.read σ = o, ∑ e, (N (σ, e) (σ, e)).re := by
        rw [(datEq B Eb).sum_comp fun p =>
          if D.compileEC.read p.1 = o then (N p p).re else 0, Fintype.sum_prod_type,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp

end Sim

section Level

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
  ChLevel.ofWitness D.emb (fun j _ => D.gate_local j) fun {F'} r => by
    obtain ⟨f⟩ := nonempty_of_trace_eq_one r.real.toRealization.env_trace
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let e₀ : EnvE2 r.Eb := (0, fun _ => f (b₀, dq 0))
    let g0 : B → (ECQ2 → F2) × (ECQ2 → r.Eb) := fun _ => (0, fun _ => f (b₀, dq 0))
    exact ⟨{ Y := (Fin 7 → F2) × EnvE2 r.Eb
             Rb := (Fin Steane713.code.rank → F2) × EnvE2 r.Eb
             Q := sCode.envExt (EnvE2 r.Eb) e₀
             P := simP r.real e₀
             dec_eq := rfl
             correct := mbSimCh_correctL (sCode.envExt (EnvE2 r.Eb) e₀)
               (Layout.ofUses_fedOrFresh _) (place1_filt_mul_sigma0 r.real e₀)
             real := simReal r.real e₀ g0
             out_eq := out_simReal r.real e₀ g0 }⟩

omit [Fintype Out] [DecidableEq Out] in
/-- **The exRecs of the compiled circuit**: at most `236 m + 7` locations if every location acts
on at most `m` blocks (two EC gadgets of `118` locations per block, and `7` columns). -/
theorem card_exRec_le {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) (j : Fin (n + 2)) :
    #(D.lay.W.exRec (Le := Fin 118) (Lg := fun _ => Fin 7) j fun _ => false) ≤ 236 * m + 7 :=
  (D.lay.card_exRec_le_of_card_blk (Le := Fin 118) (Lg := Fin 7) hm j _).trans (by simp; omega)

/-- **One level of Theorem 10.4 with error correction under arbitrary block-local CP faults**
(Gottesman, Theorems 10.4, 14.6, eq. (14.49), with Theorem 12.5 for the EC gadgets): noise of
rate `q` on the compiled circuit `FT(C)` with Steane EC gadgets with verified ancillas between
its locations is simulated by noise of rate `C(236 m + 7, 2) q²` on the circuit. -/
theorem levelReduces_compileEC [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (D.compileEC.noisyLocalAny D.blk1) (D.circuit.toCh.noisyLocalAny D.lay.blk) q
      ((236 * m + 7).choose 2 * q ^ 2) :=
  D.chLevel.levelReduces (D.card_exRec_le hm) I hq

/-- **The accuracy of the compiled circuit with error correction** (Theorem 10.4, one level,
arbitrary block-local CP faults): for every circuit of idles and `CNOT`s of any depth on blocks
acted on at most `m` at a time, any input state and any classical post-processing of the
readout, and every adversarial block-local CP noise of rate at most `q` on its compilation
`FT(C)` (transversal gadgets, Steane EC with verified ancillas on every link), the outcome
distribution is within `(n + 2) C(236 m + 7, 2) q²` of the ideal outcome distribution. -/
theorem statDist_le_compileEC [Nonempty B] {m : ℕ} (hm : ∀ j, (D.blk j).card ≤ m) {I : Type*}
    [Fintype I] (ν : AdvNoise (D.compileEC.noisyLocalAny D.blk1) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ L, ν.rate L ≤ q) :
    totalVariationDistance ν.out D.circuit.ideal ≤ (n + 2) * ((236 * m + 7).choose 2 * q ^ 2) := by
  obtain ⟨ν', hout, hrate⟩ := D.levelReduces_compileEC hm I hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  have hid : (D.circuit.toCh.noisyLocalAny D.lay.blk).ideal = D.circuit.ideal :=
    StripCircuit.toCh_ideal _
  rw [hid] at h
  exact_mod_cast h

end Level

section NonVacuity

/-- **The ideal channels of the compiled circuit act on the qubits of their locations**: the
column gates on the column of their blocks, the locations of the EC gadgets on the qubits of the
location in the block of the link. -/
theorem slotGate_local (v : Fin (n + 2)) :
    ∀ (s : D.Slot v) (a : (D.slotGate v s).idx),
      ManyBody.IsSupportedOn (X := fun _ : B × ECQ2 => F2) ((D.slotGate v s).op a) (D.slotBlk v s)
  | Sum.inl i, _ => by
    refine ManyBody.IsSupportedOn.mono (isSupportedOn_liftI (colι_injective _ i)
      (ManyBody.isSupportedOn_univ _)) fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hx
    exact mem_product.2 ⟨c.property, mem_singleton_self _⟩
  | Sum.inr (m, l), a => by
    refine ManyBody.IsSupportedOn.mono (isSupportedOn_liftI (fun q q' h =>
      (Prod.mk.injEq _ _ _ _ ▸ h).2) (ftGate_local l.isLt a)) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hx
    exact mem_product.2 ⟨mem_singleton_self _, hq⟩

theorem gateLocal_compileEC : D.compileEC.GateLocal D.blk1 :=
  fun _ a => D.slotGate_local _ _ a

/-- **Realizations of the compiled circuit with block-local faults exist**: the fault-free
realization, with environments of any type. -/
noncomputable def trivialReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : B × ECQ2 → Eb) :
    D.compileEC.LocalRealization D.blk1 Eb ∅ :=
  ChCircuit.trivialLocalRealization D.gateLocal_compileEC Eb e₀

end NonVacuity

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
    totalVariationDistance ν.out cxIdleCx.circuit.ideal ≤ 3 * (Nat.choose 479 2 * q ^ 2) := by
  have h := cxIdleCx.statDist_le_compileEC cxIdleCx_blk_card ν hq hν
  rw [show 236 * 2 + 7 = 479 from rfl, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num] at h
  exact h

end CompiledEC

end HilbertMB
