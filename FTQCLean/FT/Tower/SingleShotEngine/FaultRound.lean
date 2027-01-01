/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.FaultGate

/-!
# The rounds of the physical circuit and the engine

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`), at
zero tape, with fault-free encoding networks, pairwise disjoint injections and links between live
blocks (`Spec.LinkLive`), this file computes one picture of every round on the live blocks
(Gottesman `arXiv:1310.2984v3`, §5 for the staggered extraction, §6 for the teleported gates) and
identifies it with the engine (`SingleShotCirc.dataG`, `SingleShotCirc.measuredG`).

## Main statements

* `SingleShotBlocks.Phys.Spec.bf_run_extSeg_dat`: the extraction of a round on the data of a live
  block adds the flips of its steps.
* `SingleShotBlocks.Phys.Spec.bf_run_extSeg_rec`: the record of a reader of a live block.
* `SingleShotBlocks.Phys.Spec.roundFlip_errE`: the engine flips of a round.
* `SingleShotBlocks.Phys.Spec.bf_pst_dat`: **the data after every round on its live blocks is the
  engine's `dataG`**, in either picture.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §5 (error correction) and §6
(gates).
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [DecidableEq CX] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ) (sec : Bool) (F : E.Lab → Fault)

/-! ### The waits of the idle data qubits -/

/-- The flip of the wait of the idle data qubit `q` of block `i` at the extraction step `J` of
round `t`. -/
noncomputable def idleFlip (t : Fin T) (i : Fin B) (q : Q) (J : ℕ) : F2 :=
  if h : J < E.s * E.S₀ then F2.ofBool (E.pfl sec F (E.cellD t i q ⟨J, by omega⟩)).1.1 else 0

theorem bf_run_idleStep (t : Fin T) (i : Fin B) (J : ℕ) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.idleStep t i J) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + E.idleFlip sec F t i q J := by
  unfold idleStep idleFlip
  split_ifs with h
  · exact bf_run_waitProg (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2) (nodup_toList _) s
      (mem_toList.2 (mem_univ q))
  · exact (add_zero _).symm

theorem bf_run_idle (t : Fin T) (i : Fin B) (q : Q) (f : ℕ → ℕ) (n : ℕ)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) ((List.range n).flatMap fun J => E.idleStep t i (f J)) (E.pfl sec
      F)
      0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + ∑ J ∈ range n, E.idleFlip sec F t i q (f J) := by
  induction n generalizing s with
  | zero => exact (add_zero _).symm
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, run_append, sum_range_succ, ← add_assoc, ← ih s]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact E.bf_run_idleStep sec F t i (f n) q _

/-! ### The extraction of a block -/

variable [Fintype CX] [Fintype CZ]

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The flips of the extraction steps** split into the waits before the slot of the block,
the flips of the slot, and the waits after it. -/
theorem sum_stepFlip (t : Fin T) (i : Fin B) (q : Q) :
    ∑ J ∈ range (E.s * E.S₀), E.stepFlip sec F t i q J =
      ∑ J ∈ range (E.slot i * E.S₀), E.idleFlip sec F t i q J +
        ∑ j, dataFlip (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (rdS sec) (E.pfl sec F)
          0 j q +
        ∑ J ∈ range (E.s * E.S₀ - (E.slot i + 1) * E.S₀),
          E.idleFlip sec F t i q ((E.slot i + 1) * E.S₀ + J) := by
  have hs : (E.slot i + 1) * E.S₀ ≤ E.s * E.S₀ :=
    Nat.mul_le_mul_right _ (E.slot i).isLt
  rw [show E.s * E.S₀ = E.slot i * E.S₀ + E.S₀ + (E.s * E.S₀ - (E.slot i + 1) * E.S₀) by
      rw [add_one_mul] at hs ⊢; omega, sum_range_add, sum_range_add]
  rw [← show E.s * E.S₀ = E.slot i * E.S₀ + E.S₀ + (E.s * E.S₀ - (E.slot i + 1) * E.S₀) by
      rw [add_one_mul] at hs ⊢; omega]
  congr 1
  · congr 1
    · refine sum_congr rfl fun J hJ => ?_
      rw [mem_range] at hJ
      unfold stepFlip idleFlip
      rw [dite_eq_right fun h => by omega]
    · rw [sum_range]
      refine sum_congr rfl fun j _ => ?_
      unfold stepFlip
      rw [dite_eq_left ⟨by omega, by rw [add_one_mul]; omega⟩]
      congr 1
      exact Fin.ext (by simp)
  · refine sum_congr rfl fun J _ => ?_
    rw [show E.slot i * E.S₀ + E.S₀ + J = (E.slot i + 1) * E.S₀ + J by rw [add_one_mul]]
    unfold stepFlip idleFlip
    rw [dite_eq_right fun h => by rw [add_one_mul] at h; omega]

/-- **The extraction of block `i`** on its data: the flips of all its steps (Gottesman
`arXiv:1310.2984v3`, §5). -/
theorem bf_run_extBlk_dat (t : Fin T) (i : Fin B) (q : Q) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.extBlk t i) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + ∑ J ∈ range (E.s * E.S₀), E.stepFlip sec F t i q J := by
  unfold extBlk
  rw [run_append, run_append, E.bf_run_idle sec F t i q, E.sum_stepFlip sec F t i q]
  have h := toF_run_slotProg_dat (H := cssH E.HX E.HZ) (τ := cssτ E.τX E.τZ)
    (lab := E.slotLab t i) (W := slotQubits t i) (rd := rdS sec) (F := E.pfl sec F) (ω := 0)
    (s := run (E.pbas sec) ((List.range (E.slot i * E.S₀)).flatMap (E.idleStep t i))
      (E.pfl sec F) 0 s) E.evenOrder.sched (E.slotLab_injective t i) (E.pbas_slotLab sec t i) q
  simp only [toF_apply] at h
  have h' := E.bf_run_idle sec F t i q (fun J => J) (E.slot i * E.S₀) s
  change F2.ofBool (_ : Bool) = _ at h
  erw [h, h']
  ring

/-- The qubits of block `i` in round `t`: its data qubits and its ancillas of round `t`. -/
def blockQ (t : Fin T) (i : Fin B) : Set (Qubit B T Q CX CZ) :=
  {r | (∃ q, r = .inl (i, q)) ∨ ∃ a, r = .inr (t, i, a)}

omit [Fintype Q] [DecidableEq Q] [DecidableEq CX] [DecidableEq CZ] [Fintype CX] [Fintype CZ] in
theorem blockQ_disj (t : Fin T) (a b : Fin B) (hab : a ≠ b) :
    ∀ r ∈ blockQ (Q := Q) (CX := CX) (CZ := CZ) t a, r ∉ blockQ t b := by
  rintro r (⟨q, rfl⟩ | ⟨c, rfl⟩) (⟨q', h⟩ | ⟨c', h⟩)
  · exact hab (Prod.mk.inj (Sum.inl.inj h)).1
  · simp at h
  · simp at h
  · exact hab (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1

omit [DecidableEq CX] [DecidableEq CZ] in
theorem supp_extBlk (t : Fin T) (i : Fin B) :
    ∀ x ∈ (if E.live t i = true then E.extBlk t i else []), ∀ r ∈ x.2.supp, r ∈ blockQ t i := by
  intro x hx r hr
  split_ifs at hx
  · simp only [extBlk, List.mem_append, List.mem_flatMap, List.mem_range] at hx
    have hidle : ∀ J, x ∈ E.idleStep t i J → r ∈ blockQ t i := by
      intro J hxJ
      unfold idleStep at hxJ
      split_ifs at hxJ
      · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hxJ
        exact Or.inl ⟨q, List.mem_singleton.1 hr⟩
      · simp at hxJ
    rcases hx with (⟨J, -, hx⟩ | hx) | ⟨J, -, hx⟩
    · exact hidle J hx
    · obtain ⟨j, -, hxj⟩ := mem_progUpTo _ _ _ _ hx
      rcases mem_supp_of_mem_layer hxj hr with ⟨a, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
    · exact hidle _ hx
  · simp at hx

/-- **The extraction of round `t`** on the data of a live block: the flips of all its steps. -/
theorem bf_run_extSeg_dat (t : Fin T) {i : Fin B} (hi : E.live t i = true) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.extSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + ∑ J ∈ range (E.s * E.S₀), E.stepFlip sec F t i q J := by
  unfold extSeg
  rw [run_flatMap_v_local (E.supp_extBlk t) (blockQ_disj t) (List.nodup_finRange B) s
    (List.mem_finRange i) _ (Or.inl ⟨q, rfl⟩), ite_eq_left hi]
  exact E.bf_run_extBlk_dat sec F t i q s

/-- **The record of a reader of a live block** after the extraction of round `t` (Gottesman
`arXiv:1310.2984v3`, §5): the parity of the data it reads, each with the waits before the slot
and the flips of the slot before its `CNOT`, plus the faults on the ancilla. -/
theorem bf_run_extSeg_rec (t : Fin T) {i : Fin B} (hi : E.live t i = true) {a : CX ⊕ CZ}
    (ha : rdS sec a = true) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.extSeg t) (E.pfl sec F) 0 s).r
      (E.cellA t i a (lastStep E.evenOrder.two_le))) =
      (∑ q, cssH E.HX E.HZ a q * (F2.ofBool (s.v (.inl (i, q))) +
          ∑ J ∈ range (E.slot i * E.S₀), E.idleFlip sec F t i q J +
          ∑ j : Fin E.S₀ with j.val < (cssτ E.τX E.τZ a q).val,
            dataFlip (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (rdS sec)
              (E.pfl sec F) 0 j q)) +
        (∑ j : Fin E.S₀ with j.val < E.S₀ - 1, F2.ofBool (E.pfl sec F (E.cellA t i a j)).1.1) +
        F2.ofBool (E.pfl sec F (E.cellA t i a (lastStep E.evenOrder.two_le))).2 := by
  unfold extSeg
  rw [run_flatMap_r_local (E.supp_extBlk t) (blockQ_disj t) ?_ (List.nodup_finRange B) s
    (List.mem_finRange i), ite_eq_left hi]
  · unfold extBlk
    rw [run_append, BlockProg.run_r_of_notMem]
    · rw [run_append]
      have h := bf_run_slotProg_rec (H := cssH E.HX E.HZ) (τ := cssτ E.τX E.τZ)
        (lab := E.slotLab t i) (W := slotQubits t i) (rd := rdS sec) (F := E.pfl sec F) (ω := 0)
        (s := run (E.pbas sec) ((List.range (E.slot i * E.S₀)).flatMap (E.idleStep t i))
          (E.pfl sec F) 0 s) E.evenOrder.sched (E.slotLab_injective t i) (E.pbas_slotLab sec t i) ha
      refine h.trans ?_
      simp only [toF_apply]
      congr 2
      refine sum_congr rfl fun q _ => ?_
      congr 2
      exact E.bf_run_idle sec F t i q (fun J => J) (E.slot i * E.S₀) s
    · intro hx
      obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hx
      obtain ⟨J, -, hxJ⟩ := List.mem_flatMap.1 hx
      obtain ⟨q, hJ, hq⟩ := E.fst_idleStep hxJ
      rw [hxl] at hq
      simp [cellA, cellD] at hq
  · intro b hb x hx hxl
    split_ifs at hx
    · rcases E.fst_extBlk hx with ⟨q, J, -, hq⟩ | ⟨a', j, hq⟩
      · rw [hq] at hxl
        simp [cellA, cellD] at hxl
      · rw [hq] at hxl
        simp only [cellA, Sum.inl.injEq, Prod.mk.injEq] at hxl
        exact hb hxl.2.1
    · simp at hx

/-! ### The engine flips of a round -/

/-- The engine error of the counted locations and the injections in the picture `sec`. -/
noncomputable def errE {C : Type} (out : Fin B × C → Fin T → F2) :
    ExtLoc (Fin B × Q) (Fin B × C) (E.s * E.S₀) T → F2 :=
  E.cellE sec F out + E.injE sec F

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The engine flips of round `t`** on a block: the flips of the gate step and of the
extraction steps on a live block, the flip of its boundary wait at the boundary `t + 1`, and the
injected flip. -/
theorem roundFlip_errE {C : Type} (out : Fin B × C → Fin T → F2) (i : Fin B) (q : Q)
    (t : Fin T) :
    roundFlip (E.errE sec F out) (i, q) t =
      (if E.live t i then E.gateFlip sec F t i q +
        ∑ J ∈ range (E.s * E.S₀), E.stepFlip sec F t i q J + E.bwFlipN sec F (t + 1) i q
        else 0) + E.injFlip sec F t i q := by
  unfold roundFlip errE
  simp only [Pi.add_apply, sum_add_distrib]
  congr 1
  · simp only [cellE, flipS]
    split_ifs with h
    · have hb : ∑ k : Fin (E.s * E.S₀ + 1), (if (k : ℕ) = E.s * E.S₀ then
          E.bwFlipN sec F (t + 1) i q else 0) = E.bwFlipN sec F (t + 1) i q := by
        rw [sum_eq_single (Fin.last _)]
        · simp
        · intro k _ hk
          exact ite_eq_right fun h' => hk (Fin.ext h')
        · simp
      rw [sum_add_distrib, hb, Fin.sum_univ_succ, sum_range]
      simp
    · simp
  · simp only [injE]
    rw [Fin.sum_univ_succ]
    simp

omit [DecidableEq CX] [DecidableEq CZ] in
theorem errE_eq_zero {C : Type} (out : Fin B × C → Fin T → F2) (i : Fin B) (q : Q)
    (k : Fin (E.s * E.S₀ + 1)) (t : Fin T) (h : E.live t i = false) :
    E.errE sec F out (.inl ((i, q), k, t)) = 0 := by
  have hb : ¬ E.BornAt t i := fun hb => by rw [E.live_of_bornAt hb] at h; exact absurd h (by decide)
  simp only [errE, Pi.add_apply, cellE, injE, E.flipS_eq_zero h, E.injFlip_eq_zero hb, ite_self,
    add_zero]

/-! ### The data after every round -/

/-- **The state of the physical circuit after `n` rounds** in the picture `sec`, at zero tape. -/
noncomputable def pst (n : ℕ) : PSt (Qubit B T Q CX CZ) E.Lab :=
  run (E.pbas sec) (E.initSeg ++ E.roundsUpTo n) (E.pfl sec F) 0 0

/-- **The data of the physical circuit after every round is the engine's** on the blocks live in
that round (Gottesman `arXiv:1310.2984v3`, §5 and §6), once the fault of the boundary wait at the
next boundary is added: the picture `sec` of the circuit at zero tape, with fault-free encoding
networks, disjoint injections and links between live blocks, plus the flip of the boundary wait
of the boundary `n` (which the circuit applies at the read-out time step of round `n` and the
engine at the last index of round `n - 1`), is `SingleShotCirc.dataG` of the engine gate steps
`TeleChain.mat sec` and the errors `errE`. -/
theorem bf_pst_dat (hF : E.EncFree F) (hL : E.LinkLive) {C : Type}
    (out : Fin B × C → Fin T → F2) :
    ∀ n m (i : Fin B) (q : Q), n = m + 1 → m < T → E.liveN m i = true →
      F2.ofBool ((E.pst sec F n).v (.inl (i, q))) + E.bwFlipN sec F n i q =
        dataG (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) n (i, q) := by
  intro n
  induction n with
  | zero => intro m i q h; omega
  | succ n ih =>
    intro m i q hm hmT hl
    obtain rfl : n = m := by omega
    have hpst : E.pst sec F (n + 1) = run (E.pbas sec) (E.roundProg ⟨n, hmT⟩) (E.pfl sec F) 0
        (E.pst sec F n) := by
      rw [pst, pst, roundsUpTo_succ, dite_eq_left hmT, ← List.append_assoc, run_append]
    have hds := dataG_succ (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) ⟨n, hmT⟩
    simp only at hds
    rw [hpst, roundProg_eq, run_append, E.bf_run_extSeg_dat sec F ⟨n, hmT⟩ hl,
      E.gate_step sec F hF hL ⟨n, hmT⟩ _ _ ?_ ?_ ?_ hl, hds, Pi.add_apply,
      E.roundFlip_errE sec F out i q ⟨n, hmT⟩]
    · change _ = _ + ((if E.liveN n i then _ else _) + _)
      rw [hl, ite_eq_left rfl]
      ring
    · intro h0 p
      rw [show n = 0 from h0]
      rfl
    · intro m' i' q' hm' hl'
      have h := ih m' i' q' hm' (by omega) hl'
      rwa [bwFlipN, dite_eq_left hmT] at h
    · intro m' i' q' hm' hl' hsec
      simp only at hm'
      subst hm'
      exact E.dataG_dead hL sec _ (fun i q k t h => E.errE_eq_zero sec F out i q k t h) m'
        (by omega) i' q' hl' hsec

end SingleShotBlocks.Phys.Spec
