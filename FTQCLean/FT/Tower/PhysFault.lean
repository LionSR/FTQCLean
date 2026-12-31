/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysCircuitLaw
import FTQCLean.FT.SingleShotPhysEff

/-!
# The engine error vectors of a fault pattern of the physical circuit

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`,
`FTQCLean.FT.Tower.PhysCircuit`; Gottesman `arXiv:1310.2984v3`, §5 for the syndrome extraction
and §6 for the teleported gates), this file defines, for an arbitrary fault pattern
`F : E.Lab → Fault` at zero tape, the error vectors of the two sectors of the engine of
`FTQCLean.FT.SingleShotCircuitGates` (`Spec.errX`, `Spec.errZ`, as `SingleShotCirc.SectorErr`),
and proves the facts about the engine needed to compare it with the circuit.

## The two pictures

A picture `sec : Bool` is the `X` picture (`false`, bases `E.basis`, the `X` parts of the faults,
the readers are the ancillas of `HX`) or the `Z` picture (`true`, opposite bases, the `Z` parts,
the readers are the ancillas of `HZ`). The engine sees the gate steps `E.chain.mat sec t` of the
chain (`TeleChain.mat`, the transversal `CNOT` reversed in the `Z` picture).

## The flips

Round `t`, block `i`, qubit `q`; the engine index `k : Fin (s S₀ + 1)` of a data flip:

* `k = 0` (`Spec.gateFlip`): the fault of the gate-step location of `q`: the wait of a block
  outside the transversal `CNOT`s, the control part (first qubit) of the transversal `CNOT` of a
  gate on its data block and of a link on its control block, the target part (second qubit) of
  that `CNOT` on its first ancilla block, respectively on the target block of the link; plus the
  injected error (`Spec.injFlip`): the fault of the injection wait on `q` of a pair injected in
  round `t` on block `i`;
* `k = J + 1` (`Spec.stepFlip`): the wait of the idle data qubit at step `J` outside the slot of
  `i`, and inside the slot the flip `CSSTower.ExtProg.dataFlip` of step `J - slot i · S₀`
  (fault of the wait, data part of the fault of the `CNOT`, hook errors of the writers);
* in addition, at the last index `k = s S₀` (`Spec.bwFlipN`): the fault of the boundary wait of
  `q` at the read-out time step of round `t + 1`, when block `i` carries a code block across the
  boundary `t + 1` (`Spec.WaitAt`, `Spec.bwFlip`). No check of round `t` sees it, and it enters the
  data before the gate step of round `t + 1`, as the wait does in the circuit.

All of them vanish on blocks that are not live in round `t`, except the injection, which only
acts on blocks injected in round `t`. The outcome flip of a reader ancilla (`Spec.outFlip`) is
the parity of its faults before its measurement and the flip of its measurement; the read-out
flip of a transversal measurement is the flip of its record.

## Main statements

* `Spec.errX`, `Spec.errZ`: the error vectors of the two sectors.
* `SingleShotBlocks.TeleChain.blin_mat_of_forall`, `blin_mat_reset0`, `blin_mat_reset2`,
  `blin_mat_tgt`: the gate step of the chain on one block.
* `Spec.dataG_dead`: when the two blocks of every link are live in its round (`Spec.LinkLive`),
  the engine carries no error on a block that is not live, except on the data block of a gate
  without transversal `CNOT` in the `Z` sector, in the round of that `CNOT`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §5 (error correction) and §6
(gates).
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

namespace SingleShotBlocks

/-! ### The gate steps of a chain on one block -/

namespace TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt) {Q : Type*}

theorem mod_period_mul_add {k r : ℕ} (hr : r < C.period) : (C.period * k + r) % C.period = r := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- A round `period k + r` with `0 < r < period` is not of the form `period k'`. -/
theorem period_mul_add_ne {k k' r : ℕ} (h0 : 0 < r) (hr : r < C.period) :
    C.period * k + r ≠ C.period * k' := fun h => by
  have := C.mod_period_mul_add (k := k) hr
  rw [h, Nat.mul_mod_right] at this
  omega

theorem period_mul_add_ne_add {k k' r r' : ℕ} (hr : r < C.period) (hr' : r' < C.period)
    (hne : r ≠ r') : C.period * k + r ≠ C.period * k' + r' := fun h => by
  have h1 := C.mod_period_mul_add (k := k) hr
  rw [h, C.mod_period_mul_add hr'] at h1
  exact hne h1.symm

theorem eq_of_period_mul_add_eq {k k' r : ℕ} (h : C.period * k + r = C.period * k' + r) :
    k = k' :=
  Nat.eq_of_mul_eq_mul_left C.period_pos (by omega)

/-- **The gate step keeps the error of a block** that is not reset and not the target of the
transversal `CNOT` of a gate or of a link in that round. -/
theorem blin_mat_of_forall (rev : Bool) {t : ℕ} {i : Fin B}
    (h0 : ∀ k : Fin Nt, C.start + C.period * k = t → i ≠ (C.gate k).anc₁ ∧ i ≠ (C.gate k).anc₂)
    (h1 : ∀ k : Fin Nt, C.start + C.period * k + 1 = t → i ≠ (C.gate k).tgt rev)
    (h2 : ∀ k : Fin Nt, C.start + C.period * k + 2 = t →
      i ≠ (C.gate k).data ∧ i ≠ (C.gate k).anc₁)
    (h3 : ∀ k : Fin Nt, C.start + C.period * k + 3 = t → ∀ e, C.link k = some e →
      i ≠ (linkPair rev e).2)
    (u : Fin B × Q → F2) (q : Q) : blin (C.mat rev t) u (i, q) = u (i, q) := by
  unfold mat
  split_ifs with h hr3
  · have ht : C.period * ((t - C.start) / C.period) + (t - C.start) % C.period = t - C.start :=
      Nat.div_add_mod _ C.period
    have hs := h.1
    set k : Fin Nt := ⟨(t - C.start) / C.period, h.2⟩ with hk
    rcases hl : C.link k with _ | e
    · rw [C.linkMat_of_none rev hl, blin_resetSetMat_empty]
    · rw [C.linkMat_of_some rev hl]
      refine blin_cnotLayerMat_ne (fun c hc => h3 k (by simp only [hk]; omega) e hl ?_) u q
      exact congrArg Prod.snd (mem_singleton.1 hc)
  · have ht : C.period * ((t - C.start) / C.period) + (t - C.start) % C.period = t - C.start :=
      Nat.div_add_mod _ C.period
    have hs := h.1
    set k : Fin Nt := ⟨(t - C.start) / C.period, h.2⟩ with hk
    unfold TeleGate.stepMat
    split_ifs with r0 r1 r2
    · obtain ⟨a1, a2⟩ := h0 k (by simp only [hk]; omega)
      rw [blin_resetSetMat, ite_eq_right (by simp [a1, a2])]
    · refine blin_cnotLayerMat_ne (fun c hc => h1 k (by simp only [hk]; omega) ?_) u q
      exact (Prod.mk.inj (mem_singleton.1 hc)).2
    · obtain ⟨a1, a2⟩ := h2 k (by simp only [hk]; omega)
      rw [blin_resetSetMat, ite_eq_right (by simp [a1, a2])]
    · rw [blin_resetSetMat]
      simp
  · rw [blin_resetSetMat]
    simp

/-- The injection round of step `k` resets its ancilla blocks. -/
theorem blin_mat_reset0 (rev : Bool) (k : Fin Nt) {i : Fin B}
    (hi : i = (C.gate k).anc₁ ∨ i = (C.gate k).anc₂) (u : Fin B × Q → F2) (q : Q) :
    blin (C.mat rev (C.start + C.period * k)) u (i, q) = 0 := by
  have hm := C.mat_mul_add rev k.isLt (r := 0) C.period_pos (by decide)
  rw [add_zero] at hm
  rw [hm, TeleGate.stepMat_zero, blin_resetSetMat,
    ite_eq_left (by rcases hi with rfl | rfl <;> simp)]

/-- The measurement round of step `k` resets its measured blocks. -/
theorem blin_mat_reset2 (rev : Bool) (k : Fin Nt) {i : Fin B}
    (hi : i = (C.gate k).data ∨ i = (C.gate k).anc₁) (u : Fin B × Q → F2) (q : Q) :
    blin (C.mat rev (C.start + C.period * k + 2)) u (i, q) = 0 := by
  have hm := C.mat_mul_add rev k.isLt (r := 2) (by have := C.three_le_period; omega)
    (by decide)
  rw [hm, TeleGate.stepMat_two, blin_resetSetMat,
    ite_eq_left (by rcases hi with rfl | rfl <;> simp)]

/-- The transversal `CNOT` of step `k` adds the error of its control to its target. -/
theorem blin_mat_tgt (rev : Bool) (k : Fin Nt) (u : Fin B × Q → F2) (q : Q) :
    blin (C.mat rev (C.start + C.period * k + 1)) u ((C.gate k).tgt rev, q) =
      u ((C.gate k).tgt rev, q) + u ((C.gate k).ctl rev, q) := by
  have hm := C.mat_mul_add rev k.isLt (r := 1) (by have := C.three_le_period; omega)
    (by decide)
  rw [hm, TeleGate.stepMat_one]
  exact blin_cnotLayerMat_target (isCnotLayer_singleton ((C.gate k).ctl_ne_tgt rev))
    (mem_singleton_self _) u q

end TeleChain

namespace Phys

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

/-! ### Rounds of injections, transversal `CNOT`s and measurements -/

theorem pairRound_cases (c : Fin (Nt + Ni)) :
    (∃ k : Fin Nt, c = Fin.castAdd Ni k ∧ E.pairRound c = E.chain.start + E.chain.period * k ∧
      E.pairFst c = (E.chain.gate k).anc₁ ∧ E.pairSnd c = (E.chain.gate k).anc₂) ∨
    (∃ j : Fin Ni, c = Fin.natAdd Nt j ∧ E.pairRound c = E.chain.period * j ∧
      E.pairFst c = E.init₁ j ∧
      E.pairSnd c = E.init₂ j) := by
  induction c using Fin.addCases with
  | left k => exact Or.inl ⟨k, rfl, by simp [pairRound], by simp [pairFst], by simp [pairSnd]⟩
  | right j => exact Or.inr ⟨j, rfl, by simp [pairRound], by simp [pairFst], by simp [pairSnd]⟩

/-- No pair is injected in a round `start + period k + r`, `0 < r < period`. -/
theorem not_bornAt_period_mul_add {k r : ℕ} (h0 : 0 < r) (hr : r < E.chain.period) (i : Fin B) :
    ¬ E.BornAt (E.chain.start + E.chain.period * k + r) i := by
  rintro ⟨c, hc, -⟩
  rw [E.chain.start_add_mul] at hc
  rcases E.pairRound_cases c with ⟨k', -, h, -⟩ | ⟨j, -, h, -⟩
  · rw [E.chain.start_add_mul] at h
    exact E.chain.period_mul_add_ne h0 hr (hc.symm.trans h)
  · exact E.chain.period_mul_add_ne h0 hr (hc.symm.trans h)

/-- No block is measured in a round `start + period k + 1`. -/
theorem not_killAt_period_mul_add_one (k : ℕ) (i : Fin B) :
    ¬ E.KillAt (E.chain.start + E.chain.period * k + 1) i := by
  rintro ⟨k', hk', -⟩
  have h3 := E.chain.three_le_period
  exact E.chain.period_mul_add_ne_add (k := k') (k' := k) (r := 2) (r' := 1) (by omega)
    (by omega) (by omega) (by omega)

/-- No block is measured and no pair is injected in the round of a link. -/
theorem not_killAt_of_linkAt {t : ℕ} {k : Fin Nt} {e : Fin B × Fin B} (h : E.LinkAt t k e)
    (i : Fin B) : ¬ E.KillAt t i ∧ ¬ E.BornAt t i := by
  have h4 := E.chain.four_le_period
  rw [← h.1]
  refine ⟨fun ⟨k', hk', _⟩ => E.chain.period_mul_add_ne_add (k := k') (k' := k) (r := 2) (r' := 3)
    (by omega) (by omega) (by omega) (by omega),
    E.not_bornAt_period_mul_add (by omega) (by omega) i⟩

/-- No block is in a transversal `CNOT` of a gate in the round of a link, and conversely. -/
theorem not_inCnot_of_linkAt {t : ℕ} {k : Fin Nt} {e : Fin B × Fin B} (h : E.LinkAt t k e)
    (i : Fin B) : ¬ E.InCnot t i := fun ⟨_, hk, _⟩ => E.not_linkAt_of_cnotAt hk h

theorem not_inLink_of_cnotAt {t : ℕ} {k : Fin Nt} (h : E.CnotAt t k) (i : Fin B) :
    ¬ E.InLink t i := fun ⟨_, _, he, _⟩ => E.not_linkAt_of_cnotAt h he

/-- **A live block that is not injected was live in the round before** and is not measured. -/
theorem liveN_pred {t : ℕ} {i : Fin B} (h : E.liveN t i = true) (hb : ¬ E.BornAt t i) :
    ∃ m, t = m + 1 ∧ E.liveN m i = true ∧ ¬ E.KillAt t i := by
  cases t with
  | zero => simp [liveN, hb] at h
  | succ m =>
    simp only [liveN, hb, decide_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    exact ⟨m, rfl, h.1, h.2⟩

/-- A block that is not live and not injected in round `t + 1` was not live in round `t`, unless
it is measured in round `t + 1`. -/
theorem liveN_succ_eq_false {t : ℕ} {i : Fin B} (h : E.liveN (t + 1) i = false) :
    ¬ E.BornAt (t + 1) i ∧ (E.liveN t i = false ∨ E.KillAt (t + 1) i) := by
  simp only [liveN, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
    Bool.not_eq_false', decide_eq_true_eq] at h
  exact h

/-- In the round of the transversal `CNOT` of step `k`, its first ancilla block is live. -/
theorem liveN_anc₁ (k : Fin Nt) :
    E.liveN (E.chain.start + E.chain.period * k + 1) (E.chain.gate k).anc₁ = true :=
  E.liveN_anc_of_le k (Or.inl rfl)

/-- A block of the transversal `CNOT` of round `t` was live in round `t - 1`. -/
theorem liveN_pred_of_cnotAt {t : ℕ} {k : Fin Nt} (h : E.CnotAt t k) {i : Fin B}
    (hi : i = (E.chain.gate k).data ∨ i = (E.chain.gate k).anc₁) :
    E.liveN (E.chain.start + E.chain.period * k) i = true := by
  have hl : E.liveN t i = true := by rcases hi with rfl | rfl; exacts [h.2.1, h.2.2]
  rw [← h.1] at hl
  obtain ⟨m, hm, hl', -⟩ := E.liveN_pred hl
    (E.not_bornAt_period_mul_add one_pos (by have := E.chain.three_le_period; omega) i)
  rw [show E.chain.start + E.chain.period * k = m by omega]
  exact hl'

/-- At most one transversal `CNOT` acts in a round. -/
theorem cnotAt_unique {t : ℕ} {k k' : Fin Nt} (h : E.CnotAt t k) (h' : E.CnotAt t k') : k = k' :=
  Fin.ext (E.chain.eq_of_period_mul_add_eq (r := 1) (by have := h.1.trans h'.1.symm; omega))

/-- A block measured at the boundary `t` is killed there. -/
theorem killAt_of_readAt {t : ℕ} {i : Fin B} (h : E.ReadAt t i) : E.KillAt t i := by
  obtain ⟨k, -, hk, hi⟩ := h
  exact ⟨k, hk, hi⟩

/-! ### The two pictures -/

/-- The bases of the locations in the picture `sec`: `X` picture (`false`) or `Z` picture
(`true`, the opposite bases). -/
def pbas (sec : Bool) (l : E.Lab) : Bool :=
  bif sec then !E.basis l else E.basis l

/-- The part of the fault of a location seen by the picture `sec`. -/
def pfl (sec : Bool) (F : E.Lab → Fault) (l : E.Lab) : PF :=
  bif sec then (F l).2 else (F l).1

/-- The readers of the picture `sec`: the ancillas of `HX` in the `X` picture, of `HZ` in the
`Z` picture. -/
def rdS (sec : Bool) (a : CX ⊕ CZ) : Bool :=
  bif sec then !a.isLeft else a.isLeft

@[simp] theorem pbas_false : E.pbas false = E.basis := rfl
@[simp] theorem pbas_true : E.pbas true = fun l => !E.basis l := rfl

/-- The pictures of the ancillas follow `CSSTower.ExtProg.ancBasis` with the readers `rdS`. -/
theorem pbas_slotLab (sec : Bool) (t : Fin T) (i : Fin B) (a : CX ⊕ CZ) (j : Fin E.S₀) :
    E.pbas sec (E.slotLab t i (.anc a j)) = ancBasis (rdS sec) a j := by
  cases sec
  · exact E.slotBasis t i a j
  · exact (E.slotBasis t i).not a j

/-- The bases of the data cells: `false` in the `X` picture, `true` in the `Z` picture. -/
theorem pbas_cellD (sec : Bool) (t : Fin T) (i : Fin B) (q : Q) (J : Fin (E.s * E.S₀ + 1)) :
    E.pbas sec (E.cellD t i q J) = sec := by
  cases sec <;> rfl

/-! ### Linearity -/

theorem pfl_add (sec : Bool) (F G : E.Lab → Fault) (l : E.Lab) :
    E.pfl sec (F + G) l = E.pfl sec F l + E.pfl sec G l := by
  cases sec <;> rfl

theorem bf_pfl_add_fst (sec : Bool) (F G : E.Lab → Fault) (l : E.Lab) :
    F2.ofBool (E.pfl sec (F + G) l).1.1 = F2.ofBool (E.pfl sec F l).1.1 + F2.ofBool (E.pfl sec G
      l).1.1 := by
  rw [E.pfl_add]
  exact bf_add _ _

theorem bf_pfl_add_snd (sec : Bool) (F G : E.Lab → Fault) (l : E.Lab) :
    F2.ofBool (E.pfl sec (F + G) l).1.2 = F2.ofBool (E.pfl sec F l).1.2 + F2.ofBool (E.pfl sec G
      l).1.2 := by
  rw [E.pfl_add]
  exact bf_add _ _

theorem bf_pfl_add_rec (sec : Bool) (F G : E.Lab → Fault) (l : E.Lab) :
    F2.ofBool (E.pfl sec (F + G) l).2 = F2.ofBool (E.pfl sec F l).2 + F2.ofBool (E.pfl sec G l).2 :=
      by
  rw [E.pfl_add]
  exact bf_add _ _

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! ### The flips of a fault pattern -/

/-- **The flip of the gate step** on qubit `q` of block `i` in round `t` (engine index `0`): the
wait of a block outside the transversal `CNOT`s, the first-qubit part of the fault of the `CNOT`
of a gate on its data block and of a link on its control block, the second-qubit part on the first
ancilla block of the gate, respectively on the target block of the link. -/
noncomputable def gateFlip (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B) (q : Q) :
    F2 :=
  (if E.InCnot t i ∨ E.InLink t i then 0 else F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1) +
    (∑ k : Fin Nt, if E.CnotAt t k then
      (if (E.chain.gate k).data = i then F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 else 0)
        +
      (if (E.chain.gate k).anc₁ = i then
        F2.ofBool (E.pfl sec F (E.cellD t (E.chain.gate k).data q E.gateJ)).1.2 else 0)
    else 0) +
    ∑ k : Fin Nt, ∑ e : Fin B × Fin B, if E.LinkAt t k e then
      (if e.1 = i then F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 else 0) +
      (if e.2 = i then F2.ofBool (E.pfl sec F (E.cellD t e.1 q E.gateJ)).1.2 else 0)
    else 0

/-- **The injected flip** on qubit `q` of block `i` in round `t`: the fault of the injection
wait of a pair injected in round `t` on block `i`. -/
noncomputable def injFlip (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B) (q : Q) :
    F2 :=
  ∑ c : Fin (Nt + Ni), if E.pairRound c = t then
    (if E.pairFst c = i then F2.ofBool (E.pfl sec F (E.lI c (.inl q))).1.1 else 0) +
    (if E.pairSnd c = i then F2.ofBool (E.pfl sec F (E.lI c (.inr q))).1.1 else 0)
  else 0

/-- **The flip of the boundary wait** on qubit `q` of block `i` at the round boundary `t`: the
fault of the wait at the read-out time step of round `t` of a block carrying a code block across
that boundary (`Spec.WaitAt`), zero on the other blocks. -/
noncomputable def bwFlip (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B) (q : Q) : F2 :=
  if E.WaitAt t i then F2.ofBool (E.pfl sec F (E.lR t.castSucc i q)).1.1 else 0

/-- **The flip of the boundary wait at the boundary `n`** on qubit `q` of block `i`, for any
natural number `n`: `Spec.bwFlip` for `n < T`, zero at the boundary `T` after the last round
(where no block waits). The engine adds the flip of the boundary `t + 1` at the last index `s S₀`
of round `t`, after every check of that round and before the gate step of round `t + 1`. -/
noncomputable def bwFlipN (sec : Bool) (F : E.Lab → Fault) (n : ℕ) (i : Fin B) (q : Q) : F2 :=
  if h : n < T then E.bwFlip sec F ⟨n, h⟩ i q else 0

/-- **The flip of the extraction step `J`** on qubit `q` of block `i` in round `t` (engine
index `J + 1`): inside the slot of `i` the flip `dataFlip` of the slot step, outside it the
fault of the wait. -/
noncomputable def stepFlip (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B) (q : Q)
    (J : ℕ) : F2 :=
  if h : E.slot i * E.S₀ ≤ J ∧ J < (E.slot i + 1) * E.S₀ then
    dataFlip (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (rdS sec) (E.pfl sec F) 0
      ⟨J - E.slot i * E.S₀, by rw [add_one_mul] at h; omega⟩ q
  else if h' : J < E.s * E.S₀ then F2.ofBool (E.pfl sec F (E.cellD t i q ⟨J, by omega⟩)).1.1 else 0

/-- **The data flip at the engine index `k`** on qubit `q` of block `i` in round `t`, zero on
blocks that are not live (the injection apart): the flip of the gate step at the index `0`, of
the extraction step `k - 1` at the other indices, and in addition at the last index `s S₀` the
flip of the boundary wait at the boundary `t + 1` (`Spec.bwFlipN`). -/
noncomputable def flipS (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B) (q : Q)
    (k : Fin (E.s * E.S₀ + 1)) : F2 :=
  if E.live t i then
    (if (k : ℕ) = 0 then E.gateFlip sec F t i q else E.stepFlip sec F t i q (k - 1)) +
      (if (k : ℕ) = E.s * E.S₀ then E.bwFlipN sec F (t + 1) i q else 0)
  else 0

/-- **The outcome flip of the ancilla `a`** of block `i` in round `t`: its faults before its
measurement and the flip of its measurement. -/
noncomputable def outFlip (sec : Bool) (F : E.Lab → Fault) (t : Fin T) (i : Fin B)
    (a : CX ⊕ CZ) : F2 :=
  if E.live t i then
    (∑ j : Fin E.S₀ with j.val < E.S₀ - 1, F2.ofBool (E.pfl sec F (E.cellA t i a j)).1.1) +
      F2.ofBool (E.pfl sec F (E.cellA t i a (lastStep E.evenOrder.two_le))).2
  else 0

/-- **The flips of the counted locations** in the picture `sec`, with the outcome flips `out` of
the checks `C`. -/
noncomputable def cellE (sec : Bool) (F : E.Lab → Fault) {C : Type} (out : Fin B × C → Fin T → F2) :
    ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T → F2
  | .inl ((i, q), k, t) => E.flipS sec F t i q k
  | .inr (.inl (ic, t)) => out ic t
  | .inr (.inr _) => 0

/-- **The injected flips** in the picture `sec`, at the engine index `0`. -/
noncomputable def injE (sec : Bool) (F : E.Lab → Fault) {C : Type} :
    ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T → F2
  | .inl ((i, q), k, t) => if (k : ℕ) = 0 then E.injFlip sec F t i q else 0
  | .inr _ => 0

/-- **The read-out flips** in the picture `sec`: the flips of the records of the transversal
measurements; zero at the read-out locations that host a boundary wait, which records nothing
(its fault acts on the data, `Spec.bwFlip`). -/
def readE (sec : Bool) (F : E.Lab → Fault) : RLoc (Fin B) Q T → F2 :=
  fun r => if (r.1 : ℕ) < T ∧ E.WaitAt r.1 r.2.1 then 0
    else F2.ofBool (E.pfl sec F (E.lR r.1 r.2.1 r.2.2)).2

/-- **The error vector of the `X` sector** of the fault pattern `F`: the flips of the counted
locations in the `X` picture, the injected `X` errors, and the read-out flips of the `Z`
measurements. -/
noncomputable def errX (F : E.Lab → Fault) : SectorErr (Fin B) Q CX (E.s * E.S₀) T :=
  (E.cellE false F (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) + E.injE false F,
    E.readE false F)

/-- **The error vector of the `Z` sector** of the fault pattern `F`: the flips of the counted
locations in the `Z` picture, the injected `Z` errors, and the read-out flips of the `X`
measurements. -/
noncomputable def errZ (F : E.Lab → Fault) : SectorErr (Fin B) Q CZ (E.s * E.S₀) T :=
  (E.cellE true F (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) + E.injE true F,
    E.readE true F)

/-! ### The flip of the gate step -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The flip of the gate step outside the transversal `CNOT`s is the fault of the wait. -/
theorem gateFlip_of_not_inCnot (sec : Bool) (F : E.Lab → Fault) {t : Fin T} {i : Fin B}
    (hc : ¬ E.InCnot t i) (hl : ¬ E.InLink t i) (q : Q) :
    E.gateFlip sec F t i q = F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 := by
  unfold gateFlip
  rw [ite_eq_right (not_or.2 ⟨hc, hl⟩), sum_eq_zero, sum_eq_zero, add_zero, add_zero]
  · intro k _
    refine sum_eq_zero fun e _ => ite_eq_right_iff.2 fun he => ?_
    rw [ite_eq_right fun h => hl ⟨k, e, he, Or.inl h⟩,
      ite_eq_right fun h => hl ⟨k, e, he, Or.inr h⟩, add_zero]
  · intro k _
    refine ite_eq_right_iff.2 fun hk => ?_
    rw [ite_eq_right fun h => hc ⟨k, hk, Or.inl h⟩, ite_eq_right fun h => hc ⟨k, hk, Or.inr h⟩,
      add_zero]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The flip of the gate step on a block of the transversal `CNOT` of a gate. -/
theorem gateFlip_of_cnotAt (sec : Bool) (F : E.Lab → Fault) {t : Fin T} {k : Fin Nt}
    (hk : E.CnotAt t k) {i : Fin B} (hik : (E.chain.gate k).data = i ∨ (E.chain.gate k).anc₁ = i)
    (q : Q) : E.gateFlip sec F t i q =
      (if (E.chain.gate k).data = i then F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 else 0)
        +
      (if (E.chain.gate k).anc₁ = i then
        F2.ofBool (E.pfl sec F (E.cellD t (E.chain.gate k).data q E.gateJ)).1.2 else 0) := by
  unfold gateFlip
  rw [ite_eq_left (Or.inl ⟨k, hk, hik⟩), zero_add, sum_eq_single k, ite_eq_left hk,
    sum_eq_zero, add_zero]
  · exact fun k' _ => sum_eq_zero fun e _ =>
      ite_eq_right_iff.2 fun he => absurd he (E.not_linkAt_of_cnotAt hk)
  · exact fun k' _ hk' => ite_eq_right fun h => hk' (E.cnotAt_unique h hk)
  · simp

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The flip of the gate step on a block of the transversal `CNOT` of a link: the first-qubit part
of its fault on the control, the second-qubit part on the target. -/
theorem gateFlip_of_linkAt (sec : Bool) (F : E.Lab → Fault) {t : Fin T} {k : Fin Nt}
    {e : Fin B × Fin B} (hk : E.LinkAt t k e) {i : Fin B} (hie : e.1 = i ∨ e.2 = i) (q : Q) :
    E.gateFlip sec F t i q =
      (if e.1 = i then F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 else 0) +
      (if e.2 = i then F2.ofBool (E.pfl sec F (E.cellD t e.1 q E.gateJ)).1.2 else 0) := by
  unfold gateFlip
  rw [ite_eq_left (Or.inr ⟨k, e, hk, hie⟩), zero_add, sum_eq_zero, zero_add, sum_eq_single k,
    sum_eq_single e, ite_eq_left hk]
  · exact fun e' _ he' => ite_eq_right fun h => he' (E.linkAt_unique h hk).2
  · simp
  · exact fun k' _ hk' => sum_eq_zero fun e' _ =>
      ite_eq_right fun h => hk' (E.linkAt_unique h hk).1
  · simp
  · exact fun k' _ => ite_eq_right_iff.2 fun h => absurd hk (E.not_linkAt_of_cnotAt h)

/-! ### Injections act on injected blocks only -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem injFlip_eq_zero {sec : Bool} {F : E.Lab → Fault} {t : Fin T} {i : Fin B}
    (h : ¬ E.BornAt t i) (q : Q) : E.injFlip sec F t i q = 0 := by
  refine sum_eq_zero fun c _ => ?_
  by_cases h1 : E.pairRound c = t
  · have h2 : E.pairFst c ≠ i := fun h2 => h ⟨c, h1, Or.inl h2⟩
    have h3 : E.pairSnd c ≠ i := fun h3 => h ⟨c, h1, Or.inr h3⟩
    simp [h1, h2, h3]
  · simp [h1]

omit [DecidableEq CX] [DecidableEq CZ] in
theorem flipS_eq_zero {sec : Bool} {F : E.Lab → Fault} {t : Fin T} {i : Fin B}
    (h : E.live t i = false) (q : Q) (k : Fin (E.s * E.S₀ + 1)) : E.flipS sec F t i q k = 0 := by
  simp [flipS, h]

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem live_of_bornAt {t : Fin T} {i : Fin B} (h : E.BornAt t i) : E.live t i = true :=
  E.liveN_of_bornAt h

/-! ### The engine on blocks that are not live -/

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- The gate step of round `t` on block `i`: a reset, the target of the transversal `CNOT` of a
gate or of a link, or the identity on a block that is not measured in round `t`. -/
theorem blin_mat_cases (sec : Bool) (t : ℕ) (i : Fin B) (u : Fin B × Q → F2) (q : Q) :
    blin (E.chain.mat sec t) u (i, q) = 0 ∨
      (∃ k : Fin Nt, E.chain.start + E.chain.period * k + 1 = t ∧
        i = (E.chain.gate k).tgt sec) ∨
      (∃ (k : Fin Nt) (e : Fin B × Fin B), E.chain.start + E.chain.period * k + 3 = t ∧
        E.chain.link k = some e ∧ i = (TeleChain.linkPair sec e).2) ∨
      (blin (E.chain.mat sec t) u (i, q) = u (i, q) ∧ ¬ E.KillAt t i) := by
  by_cases h0 : ∃ k : Fin Nt, E.chain.start + E.chain.period * k = t ∧
      (i = (E.chain.gate k).anc₁ ∨ i = (E.chain.gate k).anc₂)
  · obtain ⟨k, rfl, hi⟩ := h0
    exact Or.inl (E.chain.blin_mat_reset0 sec k hi u q)
  by_cases h2 : ∃ k : Fin Nt, E.chain.start + E.chain.period * k + 2 = t ∧
      (i = (E.chain.gate k).data ∨ i = (E.chain.gate k).anc₁)
  · obtain ⟨k, rfl, hi⟩ := h2
    exact Or.inl (E.chain.blin_mat_reset2 sec k hi u q)
  by_cases h1 : ∃ k : Fin Nt, E.chain.start + E.chain.period * k + 1 = t ∧
      i = (E.chain.gate k).tgt sec
  · exact Or.inr (Or.inl h1)
  by_cases h3 : ∃ (k : Fin Nt) (e : Fin B × Fin B), E.chain.start + E.chain.period * k + 3 = t ∧
      E.chain.link k = some e ∧ i = (TeleChain.linkPair sec e).2
  · exact Or.inr (Or.inr (Or.inl h3))
  push Not at h0 h1 h2 h3
  refine Or.inr (Or.inr (Or.inr ⟨E.chain.blin_mat_of_forall sec
    (fun k hk => ⟨fun h => (h0 k hk).1 h, fun h => (h0 k hk).2 h⟩)
    (fun k hk h => h1 k hk h) (fun k hk => ⟨fun h => (h2 k hk).1 h, fun h => (h2 k hk).2 h⟩)
    (fun k hk e he h => h3 k e hk he h) u q, ?_⟩))
  rintro ⟨k, hk, hi | hi⟩
  · exact (h2 k hk).1 hi.symm
  · exact (h2 k hk).2 hi.symm

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
/-- **The engine carries no error on a block that is not live** (Gottesman `arXiv:1310.2984v3`,
§6: a block is reset when it is measured and when a pair is injected on it), when the flips vanish
on blocks that are not live and the two blocks of every link are live in its round. The exception
is the `Z` sector on the data block of a gate whose transversal `CNOT` did not act because that
block was not live: the engine still adds the error of the first ancilla block onto it in that
round (it is reset in the next one). -/
theorem dataG_dead (hL : E.LinkLive) (sec : Bool) {κ : Type*}
    (x : ExtLoc (Fin B × Q) κ (E.s * E.S₀) T → F2)
    (hx : ∀ i q k (t : Fin T), E.live t i = false → x (.inl ((i, q), k, t)) = 0) :
    ∀ (t : ℕ), t < T → ∀ (i : Fin B) (q : Q), E.liveN t i = false →
      (sec = false ∨ ∀ k : Fin Nt,
        ¬ (E.chain.start + E.chain.period * k + 1 = t ∧ (E.chain.gate k).data = i)) →
      dataG (fun t => blin (E.chain.mat sec t)) x (t + 1) (i, q) = 0 := by
  intro t
  induction t with
  | zero => ?_
  | succ m ih => ?_
  all_goals
    intro ht i q hl hex
    have hs := dataG_succ (fun t => blin (E.chain.mat sec t)) x ⟨_, ht⟩
    simp only at hs
    rw [hs, Pi.add_apply]
    have hr : roundFlip x (i, q) ⟨_, ht⟩ = 0 :=
      sum_eq_zero fun k _ => hx i q k ⟨_, ht⟩ hl
    rw [hr, add_zero]
    rcases E.blin_mat_cases sec _ i (dataG (fun t => blin (E.chain.mat sec t)) x _) q with
      h | ⟨k, hk, hi⟩ | ⟨k, e, hk, he, hi⟩ | ⟨h, hK⟩
    · exact h
    · exfalso
      cases sec
      · have := E.liveN_anc₁ k
        rw [hk, ← show (E.chain.gate k).tgt false = (E.chain.gate k).anc₁ from rfl, ← hi,
          hl] at this
        exact Bool.false_ne_true this
      · rcases hex with h | h
        · exact absurd h (by decide)
        · exact h k ⟨hk, hi.symm⟩
    · exfalso
      obtain ⟨h1, h2⟩ := hL k e he
      rw [hk] at h1 h2
      cases sec
      · simp only [TeleChain.linkPair, Bool.false_eq_true, ↓reduceIte] at hi
        rw [hi, h2] at hl
        exact absurd hl (by decide)
      · simp only [TeleChain.linkPair, ↓reduceIte, Prod.snd_swap] at hi
        rw [hi, h1] at hl
        exact absurd hl (by decide)
    rw [h]
  · rfl
  · obtain ⟨-, hm | hk⟩ := E.liveN_succ_eq_false hl
    · refine ih (by omega) i q hm ?_
      rcases hex with h | h
      · exact Or.inl h
      · refine Or.inr fun k ⟨hk, hi⟩ => hK ⟨k, by omega, Or.inl hi⟩
    · exact absurd hk hK

end Spec

end Phys

end SingleShotBlocks
