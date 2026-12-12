/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysFaultRecord
import FTQCLean.FT.Tower.PhysFaultSupport
import FTQCLean.FT.Tower.PhysFaultInject

/-!
# The faults of the physical circuit in the shape of the engine's failure event

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`,
`FTQCLean.FT.Tower.PhysCircuit`; Gottesman `arXiv:1310.2984v3`, §5 for the syndrome extraction,
§6 for the teleported gates and §7 for the noise of the ancilla factory), this file puts the error
vectors `Spec.errX`, `Spec.errZ` of a fault pattern in the shape of the failure event of
`SingleShotCSS.TeleTowerBound`: the restriction of the flips of the counted locations to the
effects of the faulty cells, the injected errors of the pairs along the placements of the engine,
and the flips of the faulty read-outs.

## Main definitions

* `Spec.DataLive`: the data block of every gate is live when the gate starts.
* `Spec.Cells`: the counted locations of the run (engine cells and read-outs).
* `Spec.faultOf`: the fault pattern on all labels with given faults on the counted locations and
  given errors of the pairs on the injection waits, without faults on the encoding networks.
* `Spec.physFault`: the fault pattern of a sample of the joint noise of the engine and the towers:
  the adversary's faults on the faulty counted locations, the residual error of tower `c` on the
  injection waits of pair `c` (`SingleShotCirc.towerAnc`).
* `Spec.engSample`: the sample of the engine's joint noise it induces.

## Main statements

* `Spec.measuredG_dead`, `Spec.measuredG_errX_dead`, `Spec.measuredG_errZ_dead`: the engine's
  syndromes vanish on blocks that are not live when the two blocks of every link are live in its
  round (`Spec.LinkLive`); in the `Z` sector this needs `Spec.DataLive`.
* `Spec.partner_injective`, `Spec.partner_live`: the conditions on the transversal `CNOT`s used
  by `PhysEff.mult_effX_le` and `PhysEff.effX_live`.
* `Spec.errX_eq_event`, `Spec.errZ_eq_event`: the error vectors in the shape of the event.
* `Spec.injDisj_of`: the pairs injected in one round act on disjoint blocks, from the conditions
  on the initial pairs of `SingleShotCSS.TeleTowerBound.teleChain_init`.
* `Spec.encFree_physFault`, `Spec.errX_physFault`, `Spec.errZ_physFault`,
  `Spec.initTeleErrX_engSample`, `Spec.initTeleErrZ_engSample`: for a sample of the joint noise,
  the encoding networks are fault-free and the error vectors are the sector errors
  `SingleShotCSS.initTeleErrX`, `SingleShotCSS.initTeleErrZ` of the induced engine sample.

## The `Z` sector on dead blocks

In the `Z` sector the engine (`TeleChain.mat true`) adds the error of the first ancilla block of a
gate onto its data block in the round of the transversal `CNOT`, whether or not the data block
holds a code block (`Spec.dataG_dead`). The circuit does nothing on a dead block and the
controller reads `0` there, so the two agree only when the data block of every gate is live when
the gate starts (`Spec.DataLive`). That condition is a hypothesis of `Spec.measuredG_errZ_dead`.

This file adds no restriction beyond the scope restriction of
`FTQCLean.FT.Tower.PhysCircuit`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §§5–7.
-/

open Finset Matrix CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit CircuitMemory
  ConstantOverheadJointNoise

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### Dead blocks -/

/-- **The data block of every gate is live when the gate starts** (Gottesman
`arXiv:1310.2984v3`, §6: a gate is teleported out of a block that holds a code block). -/
def DataLive : Prop :=
  ∀ k : Fin Nt, E.liveN (E.chain.period * k) (E.chain.gate k).data = true

theorem liveN_data_cnot (hd : E.DataLive) (k : Fin Nt) :
    E.liveN (E.chain.period * k + 1) (E.chain.gate k).data = true :=
  E.liveN_succ (hd k) (E.not_killAt_period_mul_add_one k _)

/-- Under `DataLive` the transversal `CNOT` of every gate acts. -/
theorem cnotAt_of_dataLive (hd : E.DataLive) (k : Fin Nt) :
    E.CnotAt (E.chain.period * k + 1) k :=
  ⟨rfl, E.liveN_data_cnot hd k, E.liveN_anc₁ k⟩

/-- **The engine's syndromes vanish on a block that is not live** (Gottesman
`arXiv:1310.2984v3`, §6: a block is reset when it is measured and when a pair is injected on it),
when the flips of the data and of the outcomes vanish on blocks that are not live and the two
blocks of every link are live in its round; in the `Z` sector (`sec = true`) under `DataLive`. -/
theorem measuredG_dead (hL : E.LinkLive) (sec : Bool) {C : Type} (Hm : Matrix C Q F2)
    (τ : Fin B × C → Fin B × Q → Fin (E.s * E.S₀))
    (x : ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T → F2)
    (hx : ∀ i q k (t : Fin T), E.live t i = false → x (.inl ((i, q), k, t)) = 0)
    (hxo : ∀ (ic : Fin B × C) (t : Fin T), E.live t ic.1 = false → x (.inr (.inl (ic, t))) = 0)
    (hex : sec = false ∨ E.DataLive) {t : Fin T} {i : Fin B} (hl : E.live t i = false)
    (c : C) :
    measuredG (bdiag Hm) τ (fun t => blin (E.chain.mat sec t)) x t (i, c) = 0 := by
  have hd : ∀ q, dataG (fun t => blin (E.chain.mat sec t)) x (t + 1) (i, q) = 0 := by
    intro q
    refine E.dataG_dead hL sec x hx t t.isLt i q hl (hex.imp id fun h k hk => ?_)
    have h1 := E.liveN_data_cnot h k
    rw [hk.1, hk.2] at h1
    exact absurd h1 (by simpa [live] using hl)
  unfold measuredG
  rw [hxo (i, c) t hl, add_zero]
  refine sum_eq_zero fun p _ => ?_
  obtain ⟨i', q⟩ := p
  by_cases hp : i = i'
  · subst hp
    have h1 := congrFun (dataG_succ (fun t => blin (E.chain.mat sec t)) x t) (i, q)
    have hr : roundFlip x (i, q) t = 0 := sum_eq_zero fun k _ => hx i q k t hl
    simp only [Pi.add_apply, hr, add_zero] at h1
    have h2 : blin (E.chain.mat sec t) (dataG (fun t => blin (E.chain.mat sec t)) x t) (i, q) =
        0 := by rw [← h1, hd q]
    have h3 : ∑ k : Fin (E.s * E.S₀ + 1) with k.val ≤ (τ (i, c) (i, q)).val,
        x (.inl ((i, q), k, t)) = 0 := sum_eq_zero fun k _ => hx i q k t hl
    simp only [h2, h3, add_zero, mul_zero]
  · simp [bdiag, hp]

/-! ### Disjoint injections -/

/-- **The pairs injected in one round act on disjoint blocks** when the initial pairs avoid the
ancilla blocks of the first gate and use distinct blocks, the conditions of
`SingleShotCSS.TeleTowerBound.teleChain_init` (Gottesman `arXiv:1310.2984v3`, §6). -/
theorem injDisj_of (hNt : 0 < Nt)
    (hI : ∀ j, E.init₁ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₁ ∧ E.init₁ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₂ ∧
      E.init₂ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₁ ∧ E.init₂ j ≠ (E.chain.gate ⟨0, hNt⟩).anc₂)
    (hinj : Function.Injective (Sum.elim E.init₁ E.init₂)) : E.InjDisj := by
  intro c c' i hr h h'
  have hk0 : ∀ k : Fin Nt, E.chain.period * k = 0 → k = ⟨0, hNt⟩ := fun k hk =>
    Fin.ext ((Nat.mul_eq_zero.1 hk).resolve_left E.chain.period_pos.ne')
  have hcross : ∀ (k : Fin Nt) (j : Fin Ni), E.chain.period * k = 0 →
      ((E.chain.gate k).anc₁ = i ∨ (E.chain.gate k).anc₂ = i) →
      (E.init₁ j = i ∨ E.init₂ j = i) → False := by
    intro k j hk ha hb
    obtain rfl := hk0 k hk
    obtain ⟨a, b, c, d⟩ := hI j
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> simp_all
  rcases E.pairRound_cases c with ⟨k, rfl, hk, h1, h2⟩ | ⟨j, rfl, hj, h1, h2⟩ <;>
    rcases E.pairRound_cases c' with ⟨k', rfl, hk', h1', h2'⟩ | ⟨j', rfl, hj', h1', h2'⟩
  · rw [hk, hk'] at hr
    rw [Fin.ext (E.chain.eq_of_period_mul_add_eq (r := 0) hr)]
  · rw [h1, h2] at h
    rw [h1', h2'] at h'
    exact (hcross k j' (by rw [← hk, hr, hj']) h h').elim
  · rw [h1, h2] at h
    rw [h1', h2'] at h'
    exact (hcross k' j (by rw [← hk', ← hr, hj]) h' h).elim
  · rw [h1, h2] at h
    rw [h1', h2'] at h'
    have : j = j' := by
      rcases h with h | h <;> rcases h' with h' | h'
      · exact Sum.inl_injective (hinj (by simp [h, h']))
      · exact absurd (hinj (a₁ := .inl j) (a₂ := .inr j') (by simp [h, h'])) (by simp)
      · exact absurd (hinj (a₁ := .inr j) (a₂ := .inl j') (by simp [h, h'])) (by simp)
      · exact Sum.inr_injective (hinj (by simp [h, h']))
    rw [this]

/-! ### The fault pattern of a sample of the joint noise -/

/-- **The counted locations of the run**: the engine cells and the read-outs. -/
abbrev Cells : Type :=
  EngineLoc Q (CX ⊕ CZ) B T E.S₀ E.s ⊕ RLoc (Fin B) Q T

/-- **The fault pattern with given faults `Fe` on the counted locations and given errors `a c`
of the pairs** on the injection waits (its `X` and `Z` parts on the qubit of each wait), and no
fault on the encoding networks and the initial preparations (Gottesman `arXiv:1310.2984v3`, §7:
the ancilla pairs come out of the factory with errors, the encoding networks stand for the
factory and are not counted). -/
def faultOf (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    E.Lab → Fault
  | .inl l => Fe l
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => 0
  | .inr (.inr (.inr (.inl (c, o)))) =>
    (((decide (a c (xCoord o) = 1), false), false), ((decide (a c (zCoord o) = 1), false), false))
  | .inr (.inr (.inr (.inr _))) => 0

theorem encFree_faultOf (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) :
    E.EncFree (E.faultOf Fe a) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem bf_decide_eq_one (v : F2) : bf (decide (v = 1)) = v := by
  revert v
  decide

/-- The injected error of pair `c` in `faultOf` is `a c`. -/
theorem injVec_faultOf (Fe : E.Cells → Fault) (a : Fin (Nt + Ni) → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)
    (c : Fin (Nt + Ni)) : E.injVec (E.faultOf Fe a) c = a c := by
  funext y
  obtain ⟨z, rfl⟩ := (Equiv.sumSumSumComm Q Q Q Q).surjective y
  rcases z with o | o
  · exact (E.injVec_xCoord _ c o).trans (bf_decide_eq_one _)
  · exact (E.injVec_zCoord _ c o).trans (bf_decide_eq_one _)

/-! ### The transversal `CNOT`s -/

/-- A block with a partner is the data block of a gate or the control block of a link acting in
that round, and the partner is the target of that transversal `CNOT`. -/
theorem exists_of_partner_eq_some {t : Fin T} {i i' : Fin B} (h : E.partner t i = some i') :
    (∃ k, E.CnotAt t k ∧ (E.chain.gate k).data = i ∧ (E.chain.gate k).anc₁ = i') ∨
      ∃ k e, E.LinkAt t k e ∧ e.1 = i ∧ e.2 = i' := by
  by_cases hc : ∃ k, E.CnotAt t k ∧ (E.chain.gate k).data = i
  · obtain ⟨k, hk, rfl⟩ := hc
    rw [E.partner_eq hk, Option.some.injEq] at h
    exact Or.inl ⟨k, hk, rfl, h⟩
  by_cases hl : ∃ k e, E.LinkAt t k e ∧ e.1 = i
  · obtain ⟨k, e, hk, rfl⟩ := hl
    rw [E.partner_eq_link hk, Option.some.injEq] at h
    exact Or.inr ⟨k, e, hk, rfl, h⟩
  rw [partner, dite_eq_right hc, dite_eq_right hl] at h
  exact absurd h (by simp)

/-- **A block is the partner of at most one block** (the hypothesis `hp` of
`PhysEff.mult_effX_le`). -/
theorem partner_injective :
    ∀ t i₁ i₂ i', E.partner t i₁ = some i' → E.partner t i₂ = some i' → i₁ = i₂ := by
  intro t i₁ i₂ i' h₁ h₂
  rcases E.exists_of_partner_eq_some h₁ with ⟨k₁, hk₁, rfl, -⟩ | ⟨k₁, e₁, hk₁, rfl, h₁'⟩ <;>
    rcases E.exists_of_partner_eq_some h₂ with ⟨k₂, hk₂, rfl, -⟩ | ⟨k₂, e₂, hk₂, rfl, h₂'⟩
  · rw [E.cnotAt_unique hk₁ hk₂]
  · exact absurd hk₂ (E.not_linkAt_of_cnotAt hk₁)
  · exact absurd hk₁ (E.not_linkAt_of_cnotAt hk₂)
  · rw [(E.linkAt_unique hk₁ hk₂).2]

/-- **The partner of a block is live** (the hypothesis `hpl` of `PhysEff.effX_live`). -/
theorem partner_live : ∀ t i i', E.partner t i = some i' → E.live t i' = true := by
  intro t i i' h
  rcases E.exists_of_partner_eq_some h with ⟨k, hk, -, rfl⟩ | ⟨k, e, hk, -, rfl⟩
  · exact hk.2.2
  · exact hk.2.2.2

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! ### Dead blocks in the error vectors -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The engine's syndromes of the `X` sector vanish on dead blocks**, when the two blocks of
every link are live in its round. -/
theorem measuredG_errX_dead (hL : E.LinkLive) (F : E.Lab → Fault) {t : Fin T} {i : Fin B}
    (hl : E.live t i = false) (c : CX) :
    measuredG (bdiag E.HX) (stagger E.slot E.τX) (fun t => blin (E.chain.mat false t))
      (E.errX F).1 t (i, c) = 0 :=
  E.measuredG_dead hL false E.HX _ _
    (fun i q k t h => E.errE_eq_zero false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2))
      i q k t h)
    (fun ic t h => by simp [errE, cellE, injE, outFlip, h]) (Or.inl rfl) hl c

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The engine's syndromes of the `Z` sector vanish on dead blocks**, when the two blocks of
every link are live in its round and the data block of every gate is live when the gate starts. -/
theorem measuredG_errZ_dead (hL : E.LinkLive) (hd : E.DataLive) (F : E.Lab → Fault) {t : Fin T}
    {i : Fin B} (hl : E.live t i = false) (c : CZ) :
    measuredG (bdiag E.HZ) (stagger E.slot E.τZ) (fun t => blin (E.chain.mat true t))
      (E.errZ F).1 t (i, c) = 0 :=
  E.measuredG_dead hL true E.HZ _ _
    (fun i q k t h => E.errE_eq_zero true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2))
      i q k t h)
    (fun ic t h => by simp [errE, cellE, injE, outFlip, h]) (Or.inr hd) hl c

/-! ### The error vectors in the shape of the failure event -/

/-- **The `X`-sector error vector in the shape of the failure event** (Gottesman
`arXiv:1310.2984v3`, §§5–7): for a fault pattern vanishing on the counted locations outside `A`,
the flips of the counted locations restricted to the effects of the faulty cells, plus the
injected errors of the pairs along the placements of the engine, with the flips of the faulty
read-outs. -/
theorem errX_eq_event (hT : 0 < T) (G : E.Lab → Fault) (A : Finset E.Cells)
    (hA : ∀ l, G (.inl l) ≠ 0 → l ∈ A) :
    E.errX G =
      (restrictTo (A.toLeft.biUnion E.effXE)
          (E.cellE false G fun ic t => E.outFlip false G t ic.1 (.inl ic.2)) +
        ∑ c, pairInjX (Fin.append (fun k => E.chain.pl k) (initPl hT E.init₁ E.init₂) c)
          (E.injVec G c),
        readFlip A (E.readE false G)) := by
  have h1 := E.cellE_X_eq_restrictTo G A fun l hl => hA _ hl
  have h2 := E.readE_eq_readFlip G false A fun r hr => hA _ hr
  have h3 := E.injE_false_eq (C := CX) G hT
  rw [E.injPl_eq_append hT] at h3
  refine Prod.ext ?_ ?_
  · dsimp only [errX]
    rw [← h1, h3]
  · exact h2

/-- **The `Z`-sector error vector in the shape of the failure event**. -/
theorem errZ_eq_event (hT : 0 < T) (G : E.Lab → Fault) (A : Finset E.Cells)
    (hA : ∀ l, G (.inl l) ≠ 0 → l ∈ A) :
    E.errZ G =
      (restrictTo (A.toLeft.biUnion E.effZE)
          (E.cellE true G fun ic t => E.outFlip true G t ic.1 (.inr ic.2)) +
        ∑ c, pairInjZ (Fin.append (fun k => E.chain.pl k) (initPl hT E.init₁ E.init₂) c)
          (E.injVec G c),
        readFlip A (E.readE true G)) := by
  have h1 := E.cellE_Z_eq_restrictTo G A fun l hl => hA _ hl
  have h2 := E.readE_eq_readFlip G true A fun r hr => hA _ hr
  have h3 := E.injE_true_eq (C := CZ) G hT
  rw [E.injPl_eq_append hT] at h3
  refine Prod.ext ?_ ?_
  · dsimp only [errZ]
    rw [← h1, h3]
  · exact h2

/-! ### The circuit fault pattern of a sample -/

/-- **The injection waits occur in the program** when there is a round. -/
theorem lI_mem_labs (hT : 0 < T) (c : Fin (Nt + Ni)) (o : Q ⊕ Q) : E.lI c o ∈ E.labs := by
  have hr := E.pairRound_lt hT c
  refine E.mem_labs (y := (E.lI c o, Op.wait (E.pairEmb c o))) ?_
  simp only [prog, roundsUpTo, List.mem_append, List.mem_flatMap, List.mem_range]
  refine Or.inl (Or.inr ⟨E.pairRound c, hr, ?_⟩)
  rw [dite_eq_left hr]
  simp only [roundProg, injSeg, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, ?_⟩))))
  rw [ite_eq_left rfl]
  simp [waitProg]

/-- **The fault pattern of the circuit** from a pattern on all labels. -/
def circFault (G : E.Lab → Fault) : E.labs → Fault :=
  fun l => G l.1

theorem ext_circFault (G : E.Lab → Fault) (l : E.Lab) :
    CSSLine.ext (E.circFault G) l = if l ∈ E.labs then G l else 0 := by
  unfold CSSLine.ext circFault
  split_ifs <;> rfl

theorem encFree_ext_circFault {G : E.Lab → Fault} (hG : E.EncFree G) :
    E.EncFree (CSSLine.ext (E.circFault G)) :=
  ⟨fun c o => by rw [ext_circFault, hG.1 c o, ite_self],
    fun c pr => by rw [ext_circFault, hG.2 c pr, ite_self]⟩

theorem injVec_ext_circFault (hT : 0 < T) (G : E.Lab → Fault) (c : Fin (Nt + Ni)) :
    E.injVec (CSSLine.ext (E.circFault G)) c = E.injVec G c := by
  funext y
  simp only [injVec, ext_circFault, E.lI_mem_labs hT, ite_true]

section Sample

variable {Out : Type} (X : Fin (Nt + Ni) → FTQCLean.Tower.OutCirc Out (Q ⊕ Q))
  (n : Fin (Nt + Ni) → ℕ)

/-- **The fault pattern of a sample of the joint noise** of the engine and the towers (Gottesman
`arXiv:1310.2984v3`, §7): the adversary's fault on every faulty counted location, no fault on the
other counted locations, the residual error of tower `c` (`SingleShotCirc.towerAnc`) on the
injection waits of pair `c`, and no fault on the encoding networks and the initial preparations;
restricted to the labels of the circuit. This is the fault pattern of the intermediate circuit
`Spec.circ` of `Spec.physLaw`, whose law is that of the engine fed by the faulted towers
(`Spec.towerLaw_eq_physLaw`). -/
noncomputable def physFault (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.labs → Fault :=
  E.circFault (E.faultOf (fun l => if l ∈ ω.1.1.toLeft then ω.1.2.1 l else 0) (towerAnc X n ω))

/-- **The encoding networks are fault-free** in the fault pattern of a sample. -/
theorem encFree_physFault (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.EncFree (CSSLine.ext (E.physFault X n ω)) :=
  E.encFree_ext_circFault (E.encFree_faultOf _ _)

theorem physFault_inl_ne_zero (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault))
    (l : E.Cells) (h : CSSLine.ext (E.physFault X n ω) (.inl l) ≠ 0) : l ∈ ω.1.1.toLeft := by
  by_contra hl
  refine h ?_
  rw [physFault, ext_circFault]
  split_ifs
  · exact ite_eq_right hl
  · rfl

theorem injVec_physFault (hT : 0 < T)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) (c : Fin (Nt + Ni)) :
    E.injVec (CSSLine.ext (E.physFault X n ω)) c = towerAnc X n ω c := by
  rw [physFault, E.injVec_ext_circFault hT, injVec_faultOf]

/-- **The `X`-sector error vector of a sample of the joint noise** (Gottesman
`arXiv:1310.2984v3`, §§5–7), in the shape of `SingleShotCSS.initTeleErrX`: the flips of the
counted locations restricted to the effects of the faulty cells, the residuals of the towers of
the initial pairs and of the ancilla pairs injected along their placements, and the flips of the
faulty read-outs. -/
theorem errX_physFault (hT : 0 < T)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.errX (CSSLine.ext (E.physFault X n ω)) =
      (restrictTo (ω.1.1.toLeft.toLeft.biUnion E.effXE)
          (E.cellE false (CSSLine.ext (E.physFault X n ω)) fun ic t =>
            E.outFlip false (CSSLine.ext (E.physFault X n ω)) t ic.1 (.inl ic.2)) +
        ∑ j, pairInjX (initPl hT E.init₁ E.init₂ j) (towerAnc X n ω (Fin.natAdd Nt j)) +
        ∑ k, pairInjX (E.chain.pl k) (towerAnc X n ω (Fin.castAdd Ni k)),
        readFlip ω.1.1.toLeft (E.readE false (CSSLine.ext (E.physFault X n ω)))) := by
  rw [E.errX_eq_event hT _ ω.1.1.toLeft (E.physFault_inl_ne_zero X n ω)]
  simp only [E.injVec_physFault X n hT, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [add_comm (∑ k : Fin Nt, _), add_assoc]

/-- **The `Z`-sector error vector of a sample of the joint noise**, in the shape of
`SingleShotCSS.initTeleErrZ`. -/
theorem errZ_physFault (hT : 0 < T)
    (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    E.errZ (CSSLine.ext (E.physFault X n ω)) =
      (restrictTo (ω.1.1.toLeft.toLeft.biUnion E.effZE)
          (E.cellE true (CSSLine.ext (E.physFault X n ω)) fun ic t =>
            E.outFlip true (CSSLine.ext (E.physFault X n ω)) t ic.1 (.inr ic.2)) +
        ∑ j, pairInjZ (initPl hT E.init₁ E.init₂ j) (towerAnc X n ω (Fin.natAdd Nt j)) +
        ∑ k, pairInjZ (E.chain.pl k) (towerAnc X n ω (Fin.castAdd Ni k)),
        readFlip ω.1.1.toLeft (E.readE true (CSSLine.ext (E.physFault X n ω)))) := by
  rw [E.errZ_eq_event hT _ ω.1.1.toLeft (E.physFault_inl_ne_zero X n ω)]
  simp only [E.injVec_physFault X n hT, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [add_comm (∑ k : Fin Nt, _), add_assoc]

/-- **The sample of the engine's joint noise induced by a sample of the physical noise**: the
same fault path, tower faults and tower records, and as the adversary's choice at the counted
locations the flips of the counted locations and of the read-outs of the fault pattern of the
sample, in both sectors. -/
noncomputable def engSample (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    JointSampleOf (steaneTowers X n) E.Cells
      (SectorErr (Fin B) Q CX (E.s * E.S₀) T × SectorErr (Fin B) Q CZ (E.s * E.S₀) T) :=
  ((ω.1.1, (((E.cellE false (CSSLine.ext (E.physFault X n ω)) fun ic t =>
        E.outFlip false (CSSLine.ext (E.physFault X n ω)) t ic.1 (.inl ic.2),
      E.readE false (CSSLine.ext (E.physFault X n ω))),
    (E.cellE true (CSSLine.ext (E.physFault X n ω)) fun ic t =>
        E.outFlip true (CSSLine.ext (E.physFault X n ω)) t ic.1 (.inr ic.2),
      E.readE true (CSSLine.ext (E.physFault X n ω)))), ω.1.2.2)), ω.2)

/-- The towers see the same sample. -/
theorem towerAnc_engSample (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    towerAnc X n (E.engSample X n ω) = towerAnc X n ω :=
  rfl

theorem towerReg_engSample (ω : JointSampleOf (steaneTowers X n) E.Cells (E.Cells → Fault)) :
    towerReg X n (E.engSample X n ω) = towerReg X n ω :=
  rfl

end Sample

end SingleShotBlocks.Phys.Spec

namespace SingleShotBlocks.Phys.Spec

open SingleShotCSS HGPSSF FTQCLean.Tower

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2}
  {B T Nt Ni : ℕ} (E : Spec B T Nt Ni (Qb κ ι) (κ × ι) (ι × κ))

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The physical `X`-sector errors are the engine's sector errors of the induced sample**
(Gottesman `arXiv:1310.2984v3`, §§5–7): `SingleShotCSS.initTeleErrX` of `engSample ω`, with the
effects `effXE` of the counted locations, is `errX` of the fault pattern of `ω`, for the towers
of the ancilla pairs of the gates `G` followed by those of the initial pairs `V0`. -/
theorem initTeleErrX_engSample (hNt : 0 < Nt) (G : Fin Nt → HGPCSSGate H)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (ℓ : ℕ)
    (ω : JointSampleOf (steaneTowers (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
      fun _ => ℓ) E.Cells (E.Cells → Fault)) :
    initTeleErrX E.chain hNt G V0 ℓ E.init₁ E.init₂ E.effXE (E.engSample _ _ ω) =
      E.errX (CSSLine.ext (E.physFault _ _ ω)) := by
  rw [E.errX_physFault _ _ (E.chain.pos_rounds hNt) ω]
  rfl

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The physical `Z`-sector errors are the engine's sector errors of the induced sample**. -/
theorem initTeleErrZ_engSample (hNt : 0 < Nt) (G : Fin Nt → HGPCSSGate H)
    (V0 : Fin Ni → LinearCode F2 (Qb κ ι ⊕ Qb κ ι)) (ℓ : ℕ)
    (ω : JointSampleOf (steaneTowers (fun k => cssState (Fin.append (fun k => (G k).anc) V0 k))
      fun _ => ℓ) E.Cells (E.Cells → Fault)) :
    initTeleErrZ E.chain hNt G V0 ℓ E.init₁ E.init₂ E.effZE (E.engSample _ _ ω) =
      E.errZ (CSSLine.ext (E.physFault _ _ ω)) := by
  rw [E.errZ_physFault _ _ (E.chain.pos_rounds hNt) ω]
  rfl

end SingleShotBlocks.Phys.Spec
