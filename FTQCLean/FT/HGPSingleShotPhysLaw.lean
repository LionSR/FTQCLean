/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotPhysControllerOut
import FTQCLean.FT.Tower.PhysIdealTape
import FTQCLean.FT.HGPSingleShotTeleportPrep

/-!
# The law of the physical circuit of the single-shot engine

For the physical circuit of one run of the single-shot engine on the hypergraph-product code
`hgp H H` (`SingleShotBlocks.Phys.Spec`, `FTQCLean.FT.Tower.PhysCircuit`), driven by the
classical controller `Spec.physOut`, this file proves the threshold statement of Gottesman
`arXiv:1310.2984v3`, Theorem 1, for a chain of teleported gates with prepared initial blocks: the
law of the controller's final read-outs is close in total variation to the Born law of the
logical circuit. The syndrome extraction is that of §5, the teleported gates those of §6, the
ancilla factory and its noise those of §7.

The proof reads the controller's output on every run as the corrected output of the engine
(`SingleShotCSS.teleOut`). The engine's inputs are the noiseless Bell records and final points
of the tape, and the error vectors of the fault pattern. Under the joint noise and the uniform
tape, these inputs have the law that `SingleShotCSS.TeleTowerBound.tvDist_born_init_le`
controls.

## Main definitions

* `Spec.engErr`: the engine's sector errors of a fault pattern without its injected flips.
* `Spec.engChoice`: the engine's choice of the adversary from its faults on the faulty cells.
* `Spec.physLaw`: the law of the read-out of the physical circuit. It is the mixture, over the
  samples of the joint noise of the towers, the engine cells and the read-out cells, of the Born
  law of the circuit with the fault pattern of the sample.
* `Spec.engKernel`: the adversary's kernel pushed to the engine.
* `Spec.ctrl`: the controller's final read-outs at given points.

## Main statements

* `Spec.idealRec_record_zero`, `Spec.bellRecP_record_zero`: the record without faults has the
  facts that the controller uses, and its Bell records are those of the noiseless run.
* `Spec.physOut_record_eq_teleOut`: on every run, the controller's final read-out of a block
  live at the end is the engine's corrected output.
* `Spec.pushforward_tapeInit_labs`: the joint logical read-outs of the initial points of the
  uniform tape of the circuit are uniform on the logical subspace of the initial state
  (`initReadSpace`).
* `Spec.engErr_congr`, `Spec.engSample_eq`: the engine's sector errors read only the faults of
  the cells. The tower residuals therefore do not enter the engine's choice.
* `Spec.pushforward_engSample`: the induced engine sample has the law of the joint noise with
  the pushed kernel.
* `Spec.physLaw_eq_frame`: the derived frame reading of the physical law.
* `Spec.tvDist_physLaw_le`: the physical law is within `ε` in total variation of the logical
  Born law, under `SingleShotCSS.TeleTowerBound` over the `Nt + Ni` towers and a fault-set law
  that is local stochastic of rate `p`.

**Scope restriction:** compared with Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7, the
statement here differs as follows.

* The faults are Pauli faults, and the adversary's kernel depends only on the set of faulty
  locations.
* The ancilla pairs come from ideal encoding networks, and the residual error of each tower is
  injected on the injection waits. The junction between the outputs of the towers and the
  physical pairs is left open (`docs/paper-gaps/gottesman_unencoding.tex`).
* The gates are CSS gates (`HGPCSSGate`), and the logical circuit acts block by block through
  the maps `Me`.
* The gates are sequential, one per period.
* The syndromes are extracted with bare ancillas, the `X` checks first
  (`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`).
* The final read-out is in the `Z` basis.
* Some conditions on the live blocks are hypotheses: the data block of every gate is live when
  the gate starts, and every read-out point is at the end, on a block live at the end and live
  in the logical run.
* The initial blocks are prepared in pairs, by the codes of the initial pairs; their logical
  state is the logical CSS state of the joint read-outs of the points of these codes
  (`initReadSpace`), which need not be a product over the blocks.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1 and §§5–7.
-/

open Finset Matrix CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule SingleShotSpace
  SingleShotCirc ConstantOverheadCircuit SingleShotBlocks

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-! ### The record of the circuit without faults on all labels -/

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record of the circuit without faults, read on all labels**: on every label it is the
record of the run of the program on all labels, in the picture of its basis, with the tape
extended by `false` (a label outside the program reads `false` on both sides). -/
theorem ext_record_zero (ω : (E.circ rdo).L → Bool) (l : E.Lab) :
    CSSLine.ext ((E.circ rdo).record 0 ω) l = if E.basis l then
      (run (fun l => !E.basis l) E.prog 0 (CSSLine.ext ω) 0).r l
    else (run E.basis E.prog 0 (CSSLine.ext ω) 0).r l := by
  by_cases h : l ∈ E.labs
  · have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) l = (E.circ rdo).record 0 ω ⟨l, h⟩ := by
      simp [CSSLine.ext, h]
    exact e1.trans (E.record_circ_noFault rdo ω ⟨l, h⟩)
  · have hn : l ∉ E.prog.map Prod.fst := fun hl => h (List.mem_toFinset.2 hl)
    have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) l = false := by simp [CSSLine.ext, h]
    rw [e1, run_r_of_notMem _ _ _ _ _ hn, run_r_of_notMem _ _ _ _ _ hn]
    split_ifs <;> rfl

/-- **The two descriptions of the ideal Bell records agree**: the Bell records read by the
controller from the record of the circuit without faults (`Spec.bellRecP`) are the Bell records
of the run without faults (`Spec.physBellRec`) on the extended tape. -/
theorem bellRecP_record_zero (ω : (E.circ rdo).L → Bool) :
    E.bellRecP (CSSLine.ext ((E.circ rdo).record 0 ω)) = E.physBellRec (CSSLine.ext ω) := by
  funext k
  simp only [bellRecP, physBellRec]
  congr 1
  · funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_measTime_anc₁]
    rfl
  · funext q
    simp only [rawR]
    rw [E.ext_record_zero rdo, E.basis_lR_measTime_data]
    rfl

/-- **The two descriptions of the ideal final records agree**: the final read-out of a block read
by the controller from the record of the circuit without faults is the final record of the run
without faults (`Spec.physFinalRec`) on the extended tape. -/
theorem rawR_record_zero_last (ω : (E.circ rdo).L → Bool) (i : Fin B) :
    Symp.mk (E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i)) 0 =
      E.physFinalRec (CSSLine.ext ω) i := by
  simp only [physFinalRec]
  congr 1
  funext q
  simp only [rawR]
  rw [E.ext_record_zero rdo, E.basis_lR_last]
  rfl

/-! ### The facts on the record without faults used by the controller -/

/-- **The record without faults has the facts used by the controller** (Gottesman
`arXiv:1310.2984v3`, §§5–6: without faults the blocks hold code states): the syndromes of live
blocks vanish and the Bell read-outs have zero syndrome, when the pairs injected in one round act
on disjoint blocks, `HX HZᵀ = 0`, the codes of the pairs have no syndrome on either block, and
the data block of every gate is live when the gate starts. -/
theorem idealRec_record_zero (hd : E.DataLive) (hD : E.InjDisj)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (hc : E.PairSynFree)
    (ω : (E.circ rdo).L → Bool) : E.IdealRec (CSSLine.ext ((E.circ rdo).record 0 ω)) where
  syn t i a hl := by
    by_cases h : E.cellA t i a (lastStep E.xFirst.two_le) ∈ E.labs
    · have e1 : CSSLine.ext ((E.circ rdo).record 0 ω) (E.cellA t i a (lastStep E.xFirst.two_le)) =
          (E.circ rdo).record 0 ω ⟨_, h⟩ := by
        simp [CSSLine.ext, h]
      exact e1.trans (E.record_circ_syn hD hcomm hc rdo ω t hl a ⟨_, h⟩ rfl)
    · simp [CSSLine.ext, h]
  bellX k := by
    have hck := E.cnotAt_of_dataLive hd k
    have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
        (E.chain.measTime k, (E.chain.gate k).anc₁) =
        Symp.x (E.physBellRec (CSSLine.ext ω) k) := by
      rw [← E.bellRecP_record_zero rdo ω]
      rfl
    rw [hr, eq_add_add_F2 (Symp.x (E.physBellRec (CSSLine.ext ω) k))
      (Symp.x (E.idealPt (CSSLine.ext ω) (E.chain.period * k + 1) (E.chain.gate k).anc₁)),
      Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).1, zero_add]
    refine E.mulVec_HX_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
    exact E.bellRec_anc_add_mem hD (CSSLine.ext ω) hck
  bellZ k := by
    have hck := E.cnotAt_of_dataLive hd k
    have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω))
        (E.chain.measTime k, (E.chain.gate k).data) =
        Symp.z (E.physBellRec (CSSLine.ext ω) k) := by
      rw [← E.bellRecP_record_zero rdo ω]
      rfl
    rw [hr, eq_add_add_F2 (Symp.z (E.physBellRec (CSSLine.ext ω) k))
      (Symp.z (E.idealPt (CSSLine.ext ω) (E.chain.period * k + 1) (E.chain.gate k).data)),
      Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).2, zero_add]
    refine E.mulVec_HZ_eq_zero hcomm (LinearCode.mem_ofGenerator.1 ?_)
    exact E.bellRec_data_add_mem hD hcomm (CSSLine.ext ω) hck

/-- **The final read-out without faults of a block live at the end has zero syndrome.** -/
theorem mulVec_rawR_record_zero_last (hD : E.InjDisj)
    (hcomm : ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0) (hc : E.PairSynFree)
    (ω : (E.circ rdo).L → Bool) {i : Fin B} (hi : E.EndLive i) :
    E.HX *ᵥ E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) = 0 := by
  have hr : E.rawR (CSSLine.ext ((E.circ rdo).record 0 ω)) (Fin.last T, i) =
      Symp.x (E.physFinalRec (CSSLine.ext ω) i) := by
    rw [← E.rawR_record_zero_last rdo ω i]
    rfl
  rw [hr, eq_add_add_F2 (Symp.x (E.physFinalRec (CSSLine.ext ω) i))
    (Symp.x (E.idealPt (CSSLine.ext ω) (T - 1) i)),
    Matrix.mulVec_add, (E.mem_synFree.1 (E.idealPt_mem hc _ _ _)).1, zero_add]
  exact E.mulVec_HX_eq_zero hcomm (LinearCode.mem_ofGenerator.1 (E.finalRec_add_mem hD _ hi))

/-! ### The labels of the encoding networks -/

/-- **The preparations of the encoding networks occur in the program** when there is a round. -/
theorem lEP_mem_labs (hT : 0 < T) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.lEP c o ∈ E.labs := by
  have hr := E.pairRound_lt hT c
  have hm : E.lEP c o ∈
      (encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.1)).map Prod.fst := by
    rw [map_fst_encProg]
    exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.2 (mem_univ _)))
  obtain ⟨y, hy, hy1⟩ := List.mem_map.1 hm
  rw [← hy1]
  refine E.mem_labs ?_
  simp only [prog, roundsUpTo, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨E.pairRound c, hr, ?_⟩)
  rw [dite_eq_left hr]
  simp only [roundProg, injSeg, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl (Or.inl (Or.inl (Or.inr ⟨c, ?_⟩)))
  rw [ite_eq_left rfl]
  exact List.mem_append_left _ hy

end SingleShotBlocks.Phys.Spec

/-! ### The tape -/

namespace SingleShotBlocks.Phys.Spec

open ComposableFT

/-- The uniform law on the tapes of a finite set of labels is a probability law. -/
theorem isProbDist_unifLabTape (L : Type) [Fintype L] [DecidableEq L] :
    IsProbDist (unifLabTape L) where
  nonneg _ := by
    simp only [unifLabTape]
    positivity
  sum_eq_one := by
    simp only [unifLabTape, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)

/-- The law of a function of a uniform tape is its pushforward of the uniform law. -/
theorem lawOf_eq_pushforward {L β : Type} [Fintype L] [DecidableEq L] [DecidableEq β]
    (g : (L → Bool) → β) : lawOf g = pushforward g (unifLabTape L) := by
  funext x
  simp only [lawOf, pushforward, unifLabTape, sum_const, nsmul_eq_mul, mul_one_div]

/-- **The uniform tape of a set of labels is the restriction of the uniform tape of all labels**:
a function of the tape on `S` has the same law under the uniform tape on `S` as under the uniform
tape on all labels, read on `S`. -/
theorem pushforward_restrict_unifLabTape {α : Type} [Fintype α] [DecidableEq α] (S : Finset α)
    {β : Type} [DecidableEq β] (f : (S → Bool) → β) :
    pushforward (fun ω : α → Bool => f fun l => ω l) (unifLabTape α) =
      pushforward f (unifLabTape S) := by
  let π : (α → Bool) →+ (S → Bool) :=
    { toFun := fun ω l => ω l
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun τ => ⟨CSSLine.ext τ, funext fun l => by
    simp [π, CSSLine.ext, l.2]⟩
  have h := lawOf_comp_add π hπ 0 f
  simp only [add_zero] at h
  rw [← lawOf_eq_pushforward, ← lawOf_eq_pushforward, ← h]
  rfl

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-! ### The hypergraph-product code -/

/-- The stabilizer group of the blocks is that of `hgp H H`. -/
theorem stab_eq_hgpSympStab (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) :
    E.stab = hgpSympStab H := by
  rw [stab, hHX, hHZ]

/-- The checks of `hgp H H` commute: `HX HZᵀ = 0`. -/
theorem hcomm_of_hgp (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) :
    ∀ c c', ∑ q, E.HX c q * E.HZ c' q = 0 := by
  intro c c'
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) c) c'
  rw [hHX, hHZ]
  simpa [Matrix.mul_apply] using h

/-- **The halves of the points of a pair code without syndrome have zero syndrome** for
`hgp H H`. -/
theorem hgpSympCheck_half_of_pairSynFree (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hc : E.PairSynFree) (c : Fin (Nt + Ni)) {y : Symp (Qb κ ι ⊕ Qb κ ι) F2}
    (hy : y ∈ BlockCSS.cssPhase (E.code c)) :
    hgpSympCheck H *ᵥ halfL y = 0 ∧ hgpSympCheck H *ᵥ halfR y = 0 := by
  obtain ⟨hx, hz⟩ := BlockCSS.mem_cssPhase.1 hy
  obtain ⟨h1, h2⟩ := (hc c).1 _ hx
  obtain ⟨h3, h4⟩ := (hc c).2 _ hz
  rw [hHX] at h1 h2
  rw [hHZ] at h3 h4
  refine ⟨?_, ?_⟩
  · rw [hgpSympCheck, CircuitMemory.sumCheck_mulVec]
    have e1 : (halfL y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inl = fun q => Symp.x y (.inl q) :=
      funext fun q => x_halfL y q
    have e2 : (halfL y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inr = fun q => Symp.z y (.inl q) :=
      funext fun q => z_halfL y q
    rw [e1, e2, h1, h3, Sum.elim_zero_zero]
  · rw [hgpSympCheck, CircuitMemory.sumCheck_mulVec]
    have e1 : (halfR y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inl = fun q => Symp.x y (.inr q) :=
      funext fun q => x_halfR y q
    have e2 : (halfR y : Qb κ ι ⊕ Qb κ ι → F2) ∘ Sum.inr = fun q => Symp.z y (.inr q) :=
      funext fun q => z_halfR y q
    rw [e1, e2, h2, h4, Sum.elim_zero_zero]

/-! ### The controller on the record, through the tape quantities -/

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The controller's output on the record of the physical circuit is the corrected output of
the engine with the tape quantities** (Gottesman `arXiv:1310.2984v3`, §§5–6): with a fault
pattern `F` without faults on the encoding networks and a tape `ω`, the controller's final
read-out of a block live at the end is `SingleShotCSS.teleOut` of the error vectors `errX F`,
`errZ F` with the noiseless Bell records `idealRec` and the noiseless final points `idealRun` of
the tape quantities `tapeInit`, `tapeAncL`, `tapeAncR` of the extended tape, for frame maps
preserving the stabilizers and a `Z`-basis read-out vanishing on them. -/
theorem physOut_record_eq_teleOut (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hD : E.InjDisj) (hc : E.PairSynFree) {Out : Type}
    (rdo : (E.Lab → Bool) → Out) (F : (E.circ rdo).L → Fault)
    (hF : E.EncFree (CSSLine.ext F)) (ω : (E.circ rdo).L → Bool)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓ : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) {i : Fin B} (hi : E.EndLive i) :
    E.physOut decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd (CSSLine.ext ((E.circ rdo).record F ω))
        (Fin.last T, i) =
      teleOut H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁ Γ rd 0
        (E.chain.idealRec (E.tapeInit (CSSLine.ext ω)) (E.tapeAncL (CSSLine.ext ω))
          (E.tapeAncR (CSSLine.ext ω)))
        (fun m => E.chain.idealRun (E.tapeInit (CSSLine.ext ω)) (E.tapeAncR (CSSLine.ext ω)) Nt
          m.2)
        (E.errX (CSSLine.ext F)) (E.errZ (CSSLine.ext F)) (Fin.last T, i) := by
  have hcomm := E.hcomm_of_hgp hHX hHZ
  have hS := E.stab_eq_hgpSympStab hHX hHZ
  rw [E.physOut_record hHX hHZ hd hD rdo F hF ω decS decS₁ Γ rd hrdx
    (E.idealRec_record_zero rdo hd hD hcomm hc ω) hi
    (E.mulVec_rawR_record_zero_last rdo hD hcomm hc ω hi)]
  refine teleOut_congr H E.chain _ _ decS decS₁ Γ rd 0 E.stab
    ((LinearCode.ofGenerator E.HZ).comap Symp.x) (fun k s hs => by rw [hS] at hs ⊢; exact hΓ k s hs)
    (fun s hs => (E.mem_stab.1 hs).1) (fun s hs => ?_) (fun k => ?_) _ _ ?_
  · rw [hrdx]
    refine hrd _ ?_
    rw [← hS]
    exact E.mem_stab.2 ⟨hs, by rw [Symp.z_mk]; exact Submodule.zero_mem _⟩
  · rw [E.bellRecP_record_zero rdo ω]
    exact E.physBellRec_add_idealRec_mem hD hcomm _ (E.cnotAt_of_dataLive hd k)
  · rw [E.rawR_record_zero_last rdo ω i, Submodule.mem_comap, map_add]
    exact E.physFinalRec_add_idealRun_mem hD _ hi

/-! ### The tape quantities under the uniform tape -/

/-- The tape quantities read only the labels of the circuit: the points of the pairs on the
tape extended from the labels of the circuit are those on the tape. -/
theorem pairPt_ext (hT : 0 < T) (ω : E.Lab → Bool) (c : Fin (Nt + Ni)) :
    E.pairPt (CSSLine.ext fun l : E.labs => ω l) c = E.pairPt ω c := by
  unfold pairPt
  congr 1
  funext o
  simp [CSSLine.ext, E.lEP_mem_labs hT c o]

/-- **The joint read-outs of the initial points of the tape of the circuit are uniform on the
logical subspace of the initial state** (`hπ` of the protocol bound, `Spec.pushforward_tapeInit`,
on the tape of the labels of the circuit). -/
theorem pushforward_tapeInit_labs (hT : 0 < T) {O : Type} [AddCommGroup O] [Module F2 O]
    [Finite O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) :
    pushforward (fun r : E.labs → Bool => fun i => rd (E.tapeInit (CSSLine.ext r) i))
        (unifLabTape E.labs) =
      LogicalCSS.unifOn (initReadSpace rd E.init₁ E.init₂ fun j => E.code (Fin.natAdd Nt j)) := by
  rw [← pushforward_restrict_unifLabTape E.labs, ← E.pushforward_tapeInit rd]
  congr 1
  funext ω i
  simp only [tapeInit, E.pairPt_ext hT]

end SingleShotBlocks.Phys.Spec

/-! ### The engine's sector errors read the faults of the cells only -/

namespace SingleShotBlocks.Phys.Spec

open ComposableFT ConstantOverheadJointNoise SingleShotCSS

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-- **The engine's sector errors of a fault pattern** without its injected flips: the flips of
the counted locations, with the outcome flips of the checks, and the read-out flips, in the `X`
and in the `Z` picture. -/
noncomputable def engErr (F : E.Lab → Fault) :
    SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T :=
  ((E.cellE false F fun ic t => E.outFlip false F t ic.1 (.inl ic.2), E.readE false F),
    (E.cellE true F fun ic t => E.outFlip true F t ic.1 (.inr ic.2), E.readE true F))

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The engine's sector errors read the faults of the cells only**: two fault patterns that
agree on the engine cells and the read-out cells have the same sector errors without injection. -/
theorem engErr_congr {F G : E.Lab → Fault} (h : ∀ l, F (.inl l) = G (.inl l)) :
    E.engErr F = E.engErr G := by
  have hp : ∀ sec l, E.pfl sec F (.inl l) = E.pfl sec G (.inl l) := fun sec l => by
    simp only [pfl, h]
  have hs : ∀ sec t i x, E.pfl sec F (E.slotLab t i x) = E.pfl sec G (E.slotLab t i x) := by
    rintro sec t i (⟨a, j⟩ | ⟨q, j⟩) <;> exact hp _ _
  have hflip : ∀ sec t i q k, E.flipS sec F t i q k = E.flipS sec G t i q k := by
    intro sec t i q k
    simp only [flipS, gateFlip, stepFlip, dataFlip, wv, cellD, hp, hs]
  have hout : ∀ sec t i a, E.outFlip sec F t i a = E.outFlip sec G t i a := by
    intro sec t i a
    simp only [outFlip, cellA, hp]
  have hcell : ∀ sec {C : Type} (o : Fin B × C → CX ⊕ CZ),
      (E.cellE sec F fun ic t => E.outFlip sec F t ic.1 (o ic)) =
        E.cellE sec G fun ic t => E.outFlip sec G t ic.1 (o ic) := by
    intro sec C o
    funext x
    rcases x with ⟨⟨i, q⟩, k, t⟩ | ⟨ic, t⟩ | _ <;> simp only [cellE, hflip, hout]
  have hread : ∀ sec, E.readE sec F = E.readE sec G := fun sec => funext fun r => by
    simp only [readE, lR, hp]
  simp only [engErr, hcell, hread]

section Sample

variable {Ot : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Ot (Q ⊕ Q))
  (n : Fin (Nt + Ni) → ℕ)

/-- **The engine's choice of the adversary**: the sector errors without injection of the faults
`Fe` on the faulty cells of `Ψ`, no fault elsewhere. -/
noncomputable def engChoice (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells))
    (Fe : E.Cells → Fault) :
    SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T :=
  E.engErr (CSSLine.ext (E.circFault (E.faultOf (fun l => if l ∈ Ψ.toLeft then Fe l else 0) 0)))

/-- **The induced engine sample reads the fault set and the cell faults only**: the tower
residuals of a sample do not enter the engine's choice. -/
theorem engSample_eq (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.engSample X n ω = ((ω.1.1, (E.engChoice X n ω.1.1 ω.1.2.1, ω.1.2.2)), ω.2) := by
  have h := E.engErr_congr (F := CSSLine.ext (E.physFault X n ω))
    (G := CSSLine.ext (E.circFault
      (E.faultOf (fun l => if l ∈ ω.1.1.toLeft then ω.1.2.1 l else 0) 0)))
    fun l => by rw [physFault, ext_circFault, ext_circFault]; rfl
  rw [engChoice, ← h]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The physical law**: the mixture, over the samples of the joint noise of the towers, the
engine cells and the read-out cells under the fault-set law `w` and the adversary's kernel `κP`,
of the Born law of the physical circuit with read-out `rdo` and the fault pattern of the
sample. -/
noncomputable def physLaw {Out : Type} [DecidableEq Out] (rdo : (E.Lab → Bool) → Out)
    (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) (o : Out) : ℝ :=
  ∑ ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault),
    jointWeight w κP ω * (E.circ rdo).bornLaw (E.physFault X n ω) o

set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The adversary's kernel on the engine**: the kernel `κP` on the cell faults pushed to the
engine's choice. -/
noncomputable def engKernel
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ)
    (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) :
    (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) ×
      TowerChoice (steaneTowers X n) → ℝ :=
  pushforward (fun x => (E.engChoice X n Ψ x.1, x.2)) (κP Ψ)

end Sample

end SingleShotBlocks.Phys.Spec

/-! ### Pushing the adversary's kernel to the engine -/

namespace SingleShotBlocks.Phys.Spec

open ComposableFT ConstantOverheadJointNoise SingleShotCSS

/-- Summing a function of a pushed coordinate against a weight is summing it against the
pushforward of the weight. -/
theorem sum_mul_comp_eq_sum_pushforward {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) (μ : α → ℝ) (g : β → ℝ) :
    ∑ x, μ x * g (f x) = ∑ y, pushforward f μ y * g y := by
  simp only [pushforward, sum_mul]
  rw [← sum_fiberwise univ f fun x => μ x * g (f x)]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- **Pushing a kernel along a map of the choice**: summing against a weight `w Ψ κ(Ψ, x) ρ(r)`
a function of the sample with the choice `x` replaced by `f Ψ x` is summing the function against
the weight with the kernel pushed along `f Ψ`. -/
theorem sum_kernel_map {A X X' R : Type*} [Fintype A] [Fintype X] [Fintype X'] [DecidableEq X']
    [Fintype R] (w : A → ℝ) (κ : A → X → ℝ) (ρ : R → ℝ) (f : A → X → X')
    (g : (A × X') × R → ℝ) :
    ∑ ω : (A × X) × R, w ω.1.1 * κ ω.1.1 ω.1.2 * ρ ω.2 * g ((ω.1.1, f ω.1.1 ω.1.2), ω.2) =
      ∑ ω : (A × X') × R, w ω.1.1 * pushforward (f ω.1.1) (κ ω.1.1) ω.1.2 * ρ ω.2 * g ω := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun Ψ _ => ?_
  have e : ∀ (c : ℝ) (y : X'),
      ∑ r, w Ψ * c * ρ r * g ((Ψ, y), r) = c * ∑ r, w Ψ * ρ r * g ((Ψ, y), r) := fun c y => by
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by ring
  simp only [e]
  exact sum_mul_comp_eq_sum_pushforward (f Ψ) (κ Ψ) fun y => ∑ r, w Ψ * ρ r * g ((Ψ, y), r)

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX] [DecidableEq CX]
  [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  {Ot : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Ot (Q ⊕ Q)) (n : Fin (Nt + Ni) → ℕ)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The law of a function of the induced engine sample** (Gottesman `arXiv:1310.2984v3`, §7):
under the joint noise with the adversary's kernel `κP` on the cell faults and an independent
tape law `ν`, a function of the induced engine sample and the tape has the law of the same
function under the joint noise with the pushed kernel `engKernel κP`. -/
theorem pushforward_engSample (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ)
    {R β : Type} [Fintype R] [DecidableEq β] (ν : R → ℝ)
    (Φ : JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) × R → β) :
    pushforward (fun ωr : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault) × R =>
        Φ (E.engSample X n ωr.1, ωr.2)) (fun ωr => jointWeight w κP ωr.1 * ν ωr.2) =
      pushforward Φ (fun ωr => jointWeight w (E.engKernel X n κP) ωr.1 * ν ωr.2) := by
  rw [pushforward_prod_eq_mixture (fun ωr => Φ (E.engSample X n ωr.1, ωr.2)) (jointWeight w κP) ν,
    pushforward_prod_eq_mixture Φ (jointWeight w (E.engKernel X n κP)) ν]
  funext o
  simp only [E.engSample_eq]
  exact sum_kernel_map w κP recWeight (fun Ψ x => (E.engChoice X n Ψ x.1, x.2))
    (fun ω' => pushforward (fun r => Φ (ω', r)) ν o)

set_option synthInstance.maxSize 4096 in
open Classical in
/-- The pushed kernel is a probability kernel. -/
theorem engKernel_nonneg
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ} (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) :
    ∀ Ψ x, 0 ≤ E.engKernel X n κP Ψ x :=
  fun Ψ _ => sum_nonneg fun x _ => hκ0 Ψ x

set_option synthInstance.maxSize 4096 in
open Classical in
/-- The pushed kernel has total weight one. -/
theorem sum_engKernel
    {κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ} (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x)
    (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) (Ψ : Finset (JointLoc (steaneTowers X n) E.Cells)) :
    ∑ x, E.engKernel X n κP Ψ x = 1 :=
  (isProbDist_pushforward _ ⟨hκ0 Ψ, hκ1 Ψ⟩).sum_eq_one

end SingleShotBlocks.Phys.Spec

/-! ### The physical law of the hypergraph-product engine -/

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF ComposableFT ConstantOverheadJointNoise

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

/-- **The controller's final read-outs** at the read-out points `fin`: the classical output of
the controller (`physOut`) on a record, with the `Z` decoders `zDecS decS`, `zDecS₁ decS₁`. -/
def ctrl (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2) {O : Type*} [AddCommGroup O]
    [Module F2 O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (fin : Finset (Fin (T + 1) × Fin B))
    (rec : E.Lab → Bool) : fin → O :=
  fun m => E.physOut decS decS₁ (zDecS decS) (zDecS₁ decS₁) Γ rd rec m.1

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The derived frame reading of the physical law** (Gottesman `arXiv:1310.2984v3`, §§5–7):
the physical law of the controller's final read-outs at the points `fin`, all at the end on
blocks live at the end, is the law, under the joint noise and an independent uniform tape on the
labels of the circuit, of the corrected output `teleOut` of the noiseless Bell records and final
points of the tape quantities and of the error vectors `errX`, `errZ` of the fault pattern of the
sample. -/
theorem physLaw_eq_frame (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H)
    (hd : E.DataLive) (hD : E.InjDisj) (hc : E.PairSynFree)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (Γ : Fin Nt → Symp (Qb κ ι) F2 →ₗ[F2] Symp (Qb κ ι) F2)
    (hΓ : ∀ k, ∀ v ∈ hgpSympStab H, Γ k v ∈ hgpSympStab H) {O : Type} [AddCommGroup O]
    [Module F2 O] [DecidableEq O] (rd : Symp (Qb κ ι) F2 →ₗ[F2] O)
    (hrd : ∀ s ∈ hgpSympStab H, rd s = 0) (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0))
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    {Ot : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Ot (Qb κ ι ⊕ Qb κ ι))
    (n : Fin (Nt + Ni) → ℕ) (w : Finset (JointLoc (steaneTowers X n) E.Cells) → ℝ)
    (κP : Finset (JointLoc (steaneTowers X n) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers X n) → ℝ) :
    E.physLaw X n (E.ctrl decS decS₁ Γ rd fin) w κP =
      pushforward
        (fun ωr : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault) × (E.labs → Bool) =>
          fun m : fin => teleOut H E.chain (stagger E.slot E.τX) (stagger E.slot E.τZ) decS decS₁
            Γ rd 0
            (E.chain.idealRec (E.tapeInit (CSSLine.ext ωr.2)) (E.tapeAncL (CSSLine.ext ωr.2))
              (E.tapeAncR (CSSLine.ext ωr.2)))
            (fun m => E.chain.idealRun (E.tapeInit (CSSLine.ext ωr.2))
              (E.tapeAncR (CSSLine.ext ωr.2)) Nt m.2)
            (E.errX (CSSLine.ext (E.physFault X n ωr.1)))
            (E.errZ (CSSLine.ext (E.physFault X n ωr.1))) m.1)
        (fun ωr => jointWeight w κP ωr.1 * unifLabTape E.labs ωr.2) := by
  rw [pushforward_prod_eq_mixture (Ω := JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    _ (jointWeight w κP) (unifLabTape E.labs)]
  funext o
  refine sum_congr rfl fun ω _ => ?_
  rw [E.bornLaw_circ (E.ctrl decS decS₁ Γ rd fin) (E.physFault X n ω), lawOf_eq_pushforward]
  congr 2
  funext r m
  obtain ⟨⟨t, i⟩, hm⟩ := m
  obtain ⟨rfl, hi⟩ := hfinL _ hm
  exact E.physOut_record_eq_teleOut hHX hHZ hd hD hc _ _ (E.encFree_physFault X n ω) r decS
    decS₁ Γ hΓ rd hrd hrdx hi

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical Relation SingleShot CircuitMemory FTQCLean.Tower in
/-- **The physical law of a chain of teleported gates is close to the logical Born law**
(Gottesman `arXiv:1310.2984v3`, Theorem 1 and §§5–7). Under the joint noise of the towers of the
ancilla pairs of the gates `G` and of the initial pairs `V0` at level `ℓ`, the engine cells and
the read-out cells, with a fault-set law `w` local stochastic of rate `p` and an adversary's
kernel `κP` choosing Pauli faults on the faulty cells, the law of the controller's final
read-outs of the physical circuit at the points `fin` is within `ε` in total variation of the
Born law of the logical circuit on the logical CSS state of the logical subspace of the initial
state, the joint read-outs of the points of the CSS states of the initial pair codes `V0 j`
placed on their blocks (`initReadSpace`), given the tower-and-extraction bound `TeleTowerBound`
over the `Nt + Ni` towers. The residual subspace of the tower of initial pair `j` is the image
of the points of the CSS state of `V0 j`. -/
theorem tvDist_physLaw_le {s K' Vd ℓ : ℕ} {p ε : ℝ}
    (h : TeleTowerBound H (E.s * E.S₀) T B s K' Vd ℓ (Nt + Ni) p ε) (hVd : 1 ≤ Vd)
    (hNt : 0 < Nt) (hHX : E.HX = hgpHX H H) (hHZ : E.HZ = hgpHZ H H) (hd : E.DataLive)
    (hc : E.PairSynFree)
    (hI : ∀ j, E.init₁ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₁ ∧
      E.init₁ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₂ ∧ E.init₂ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₁ ∧
        E.init₂ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₂)
    (hinj : Function.Injective (Sum.elim E.init₁ E.init₂))
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (hsX : ∀ l, #(E.effXE l) ≤ s) (hsZ : ∀ l, #(E.effZE l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l => e ∈ E.effXE l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l => e ∈ E.effZE l) ≤ K')
    (G : Fin Nt → HGPCSSGate H) (hA : ∀ k, E.code (Fin.castAdd Ni k) = (G k).anc)
    {O : Type} [AddCommGroup O] [Module F2 O] [Fintype O] [DecidableEq O]
    (rd : Symp (Qb κ ι) F2 →ₗ[F2] O) (hrd : ∀ s ∈ hgpSympStab H, rd s = 0)
    (hrdx : ∀ v, rd v = rd (Symp.mk (Symp.x v) 0)) (Me : Fin Nt → O ≃ₗ[F2] O)
    (hM : ∀ j v, hgpSympCheck H *ᵥ v = 0 → rd ((G j).frame v) = Me j (rd v))
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (hV0 : ∀ j, E.code (Fin.natAdd Nt j) = V0 j)
    (fin : Finset (Fin (T + 1) × Fin B)) (hfinL : ∀ m ∈ fin, m.1 = Fin.last T ∧ E.EndLive m.2)
    (hlive : ∀ m ∈ fin, E.chain.liveRun Nt m.2 = 1)
    (w : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) → ℝ)
    (hw : IsLocalStochastic w fun _ => p)
    (κP : Finset (JointLoc (steaneTowers
      (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) E.Cells) →
      (E.Cells → Fault) × TowerChoice (steaneTowers
        (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) fun _ => ℓ) → ℝ)
    (hκ0 : ∀ Ψ x, 0 ≤ κP Ψ x) (hκ1 : ∀ Ψ, ∑ x, κP Ψ x = 1) :
    tvDist
      (E.physLaw (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k)) (fun _ => ℓ)
        (E.ctrl decS decS₁ (fun k => (G k).frame) rd fin) w κP)
      (pushforward (fun y : Fin B → O => fun m : fin => y m.1.2)
        fun y => ‖LogicalCSS.permVec (E.chain.logicalCirc Me Nt)
          (LogicalCSS.cssVec (initReadSpace rd E.init₁ E.init₂ V0)) y‖ ^ 2) ≤ ε := by
  have hT := E.chain.pos_rounds hNt
  have hSp0 : ∀ j, ∀ v ∈ (BlockCSS.cssPhase (V0 j)).map pairSymp.toLinearMap,
      hgpSympCheck H *ᵥ fstBlock v = 0 ∧ hgpSympCheck H *ᵥ sndBlock v = 0 ∧
        (fun i => rd (initBlock E.init₁ E.init₂ (Pi.single j (fstBlock v))
          (Pi.single j (sndBlock v)) i)) ∈ initReadSpace rd E.init₁ E.init₂ V0 := by
    intro j v hv
    obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.1 hv
    rw [LinearEquiv.coe_coe, fstBlock_pairSymp_eq_halfL, sndBlock_pairSymp_eq_halfR]
    have hq' : q ∈ BlockCSS.cssPhase (E.code (Fin.natAdd Nt j)) := by
      rw [hV0 j]
      exact hq
    obtain ⟨h1, h2⟩ := E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc _ hq'
    exact ⟨h1, h2, initRead_single_mem rd _ _ V0 hq⟩
  have hπ : pushforward (fun r : E.labs → Bool => fun i => rd (E.tapeInit (CSSLine.ext r) i))
      (unifLabTape E.labs) = LogicalCSS.unifOn (initReadSpace rd E.init₁ E.init₂ V0) := by
    rw [E.pushforward_tapeInit_labs hT rd, funext hV0]
  have hD := E.injDisj_of hNt hI hinj
  have hfin : ∀ m ∈ fin, E.chain.period * Nt ≤ m.1 := fun m hm => by
    rw [(hfinL m hm).1, Fin.val_last]
    exact E.chain.period_mul_le
  refine le_of_eq_of_le ?_ (h.tvDist_born_init_le hVd E.chain hNt fin (stagger E.slot E.τX)
    (stagger E.slot E.τZ) decS hdecS decS₁ hdecS₁ _ E.effXE E.effZE hsX hsZ hKX hKZ G rd hrd Me
    hM _ E.init₁ E.init₂ hI hinj V0 _ hSp0
    (fun j v hv => Submodule.mem_map.2 ⟨_, cssState_mem _ v hv, rfl⟩) w hw (E.engKernel _ _ κP)
    (E.engKernel_nonneg _ _ hκ0) (E.sum_engKernel _ _ hκ0 hκ1) (unifLabTape E.labs)
    (isProbDist_unifLabTape _) (fun r => E.tapeInit (CSSLine.ext r))
    (fun r i => E.hgpSympCheck_tapeInit
      (fun j _ hy => E.hgpSympCheck_half_of_pairSynFree hHX hHZ hc _ hy) _ i)
    (fun r => E.tapeAncL (CSSLine.ext r)) (fun r => E.tapeAncR (CSSLine.ext r))
    (fun r j => E.frame_tapeAncL_add_tapeAncR_mem G hA _ j)
    hπ hfin hlive)
  congr 1
  rw [E.physLaw_eq_frame hHX hHZ hd hD hc decS decS₁ _ (fun k => (G k).frame_mem_hgpSympStab) rd
    hrd hrdx fin hfinL]
  simp only [← E.initTeleErrX_engSample hNt G V0 ℓ, ← E.initTeleErrZ_engSample hNt G V0 ℓ]
  rw [← E.pushforward_engSample]

end SingleShotBlocks.Phys.Spec
