/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.FaultRound

/-!
# The records of the physical circuit and the engine

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`), at
zero tape, with fault-free encoding networks, pairwise disjoint injections and links between live
blocks (`Spec.LinkLive`), this file identifies the records of the circuit with the quantities of
the engine (Gottesman `arXiv:1310.2984v3`, §5 for the syndromes, §6 for the read-outs of the
teleported gates).

## Main statements

* `SingleShotBlocks.Phys.Spec.phys_dataX`, `phys_dataZ`: the data after every round on its live
  blocks is the engine's `dataG` of `errX F` (gates `TeleChain.mat false`) and of `errZ F` (gates
  `TeleChain.mat true`, the transposes).
* `SingleShotBlocks.Phys.Spec.phys_measuredX`, `phys_measuredZ`: the record of a check of a live
  block is the engine's `measuredG` with the staggered schedule.
* `SingleShotBlocks.Phys.Spec.phys_readout`, `phys_final`: the records of the transversal
  measurements are the engine's data plus the read-out flips, in the picture of the basis of the
  measurement.
* `SingleShotBlocks.Phys.Spec.record_circ_zero`: the record of the circuit at zero tape is the
  run of the picture of the basis of each measurement.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §5 (error correction) and §6
(gates).
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

namespace SingleShotBlocks.Phys.Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)
  (sec : Bool) (F : E.Lab → Fault)

/-! ### Records persist -/

omit [DecidableEq CX] [DecidableEq CZ] in
theorem roundsUpTo_add (a b : ℕ) :
    E.roundsUpTo (a + b) = E.roundsUpTo a ++
      (List.range b).flatMap fun j => if h : a + j < T then E.roundProg ⟨a + j, h⟩ else [] := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, roundsUpTo_succ, ih, List.range_succ, List.flatMap_append,
      List.append_assoc]
    simp

theorem pst_succ (t : Fin T) :
    E.pst sec F (t + 1) = run (E.pbas sec) (E.roundProg t) (E.pfl sec F) 0 (E.pst sec F t) := by
  rw [pst, pst, roundsUpTo_succ, dite_eq_left t.isLt, ← List.append_assoc, run_append]

/-- **A record of round `t` is not written after round `t`.** -/
theorem run_prog_r (t : Fin T) {l : E.Lab} (hl : E.labRound l = t) (hp : E.labPart l = 1) :
    (run (E.pbas sec) E.prog (E.pfl sec F) 0 0).r l = (E.pst sec F (t + 1)).r l := by
  have h := E.roundsUpTo_add (t + 1) (T - (t + 1))
  rw [show (t : ℕ) + 1 + (T - (t + 1)) = T by omega] at h
  rw [pst, prog, h]
  simp only [List.append_assoc]
  rw [← List.append_assoc, run_append, BlockProg.run_r_of_notMem]
  intro hx
  rw [List.map_append, List.mem_append] at hx
  rcases hx with hx | hx <;> obtain ⟨x, hx', hxl⟩ := List.mem_map.1 hx
  · obtain ⟨j, -, hx'⟩ := List.mem_flatMap.1 hx'
    split_ifs at hx'
    · have := (mem_roundProg hx').1
      rw [hxl, hl] at this
      simp only at this
      omega
    · simp at hx'
  · simp only [finalSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx'
    obtain ⟨i, hx'⟩ := hx'
    split_ifs at hx'
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx'
      rw [← hxl] at hp
      simp [labPart, lR] at hp
    · simp at hx'

/-! ### The transversal measurements -/

omit [Fintype CX] [Fintype CZ] in
/-- **A transversal measurement** of qubit `q` of block `i` records its incoming bit and the
flip of the measurement, in a picture in which it is a `Z` measurement, when block `i` does not
wait at the boundary `b` (a boundary wait records nothing, `Spec.readE`). -/
theorem bf_run_measBlocks (P : Fin B → Prop) [DecidablePred P] (b : Fin (T + 1)) {i : Fin B}
    (hi : P i) (q : Q) (s : PSt (Qubit B T Q CX CZ) E.Lab)
    (hb : E.pbas sec (E.lR b i q) = false) (hw : ¬ ((b : ℕ) < T ∧ E.WaitAt b i)) :
    F2.ofBool ((run (E.pbas sec) ((List.finRange B).flatMap fun i => if P i then
      measProg (fun q => E.lR b i q) (fun q => (.inl (i, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList else []) (E.pfl sec F) 0 s).r (E.lR b i q)) =
      F2.ofBool (s.v (.inl (i, q))) + E.readE sec F (b, (i, q)) := by
  have hU : ∀ i', ∀ x ∈ (if P i' then measProg (fun q => E.lR b i' q)
      (fun q => (.inl (i', q) : Qubit B T Q CX CZ)) (univ : Finset Q).toList else []),
      ∀ r ∈ x.2.supp, r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (i', q)} := by
    intro i' x hx r hr
    split_ifs at hx
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx
      exact ⟨q', List.mem_singleton.1 hr⟩
    · simp at hx
  have hd : ∀ a b : Fin B, a ≠ b → ∀ r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (a, q)},
      r ∉ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (b, q)} := by
    rintro a b hab r ⟨q, rfl⟩ ⟨q', h⟩
    exact hab (Prod.mk.inj (Sum.inl.inj h)).1
  rw [run_flatMap_r_local hU hd ?_ (List.nodup_finRange B) s (List.mem_finRange i),
    ite_eq_left hi]
  · have hP : (measProg (fun q => E.lR b i q) (fun q => (.inl (i, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList).Pairwise SuppDisj := by
      refine List.pairwise_map.2 ((nodup_toList _).imp fun {a b} hab r hr hr' => ?_)
      simp only [Op.supp, List.mem_singleton] at hr hr'
      exact hab (Prod.mk.inj (Sum.inl.inj (hr.symm.trans hr'))).2
    have hn : ((measProg (fun q => E.lR b i q) (fun q => (.inl (i, q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList).map Prod.fst).Nodup := by
      simp only [measProg, List.map_map]
      refine (nodup_toList _).map fun a b h => ?_
      simpa [lR] using h
    rw [run_r_of_pairwise _ hP hn _ _ s (x := (E.lR b i q, .meas (.inl (i, q))))
      (List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩)]
    simp only
    rw [hb, bf_step_meas_r, readE, ite_eq_right hw]
  · intro b' hb' x hx hxl
    split_ifs at hx
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx
      simp only [lR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hxl
      exact hb' hxl.2.1
    · simp at hx

/-! ### The data after every round -/

/-- **The `X` data of the circuit after every round** plus the `X` part of the fault of the
boundary wait at the next boundary is the engine's `dataG` of `errX F` on the blocks live in that
round (Gottesman `arXiv:1310.2984v3`, §5 and §6). -/
theorem phys_dataX (hF : E.EncFree F) (hL : E.LinkLive) (m : ℕ) (hm : m < T)
    {i : Fin B} (hi : E.liveN m i = true) (q : Q) :
    F2.ofBool ((run E.basis (E.initSeg ++ E.roundsUpTo (m + 1)) (fun l => (F l).1) 0 0).v
      (.inl (i, q))) + E.bwFlipN false F (m + 1) i q =
      dataG (fun t => blin (E.chain.mat false t)) (E.errX F).1 (m + 1) (i, q) :=
  E.bf_pst_dat false F hF hL _ (m + 1) m i q rfl hm hi

/-- **The `Z` data of the circuit after every round** plus the `Z` part of the fault of the
boundary wait at the next boundary is the engine's `dataG` of `errZ F` with the transposed gate
steps, on the blocks live in that round (Gottesman `arXiv:1310.2984v3`, §5 and §6). -/
theorem phys_dataZ (hF : E.EncFree F) (hL : E.LinkLive) (m : ℕ) (hm : m < T)
    {i : Fin B} (hi : E.liveN m i = true) (q : Q) :
    F2.ofBool ((run (fun l => !E.basis l) (E.initSeg ++ E.roundsUpTo (m + 1)) (fun l => (F l).2) 0
      0).v (.inl (i, q))) + E.bwFlipN true F (m + 1) i q =
      dataG (fun t => blin (E.chain.mat false t).transpose) (E.errZ F).1 (m + 1) (i, q) := by
  simp only [TeleChain.mat_transpose]
  exact E.bf_pst_dat true F hF hL _ (m + 1) m i q rfl hm hi

/-! ### The syndromes -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The engine flips of round `t` up to the index `σ + j` on a live block. -/
theorem sum_errE_le {C : Type} (out : Fin B × C → Fin T → F2) (t : Fin T) {i : Fin B}
    (hi : E.live t i = true) (q : Q) {τ : ℕ} (hτ : τ < E.S₀) :
    ∑ k : Fin (E.s * E.S₀ + 1) with k.val ≤ E.slot i * E.S₀ + τ,
      E.errE sec F out (.inl ((i, q), k, t)) =
      E.gateFlip sec F t i q + E.injFlip sec F t i q +
        ∑ J ∈ range (E.slot i * E.S₀), E.idleFlip sec F t i q J +
        ∑ j : Fin E.S₀ with j.val < τ,
          dataFlip (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (rdS sec) (E.pfl sec F)
            0 j q := by
  have hs : (E.slot i + 1) * E.S₀ ≤ E.s * E.S₀ := Nat.mul_le_mul_right _ (E.slot i).isLt
  rw [add_one_mul] at hs
  rw [sum_filter, Fin.sum_univ_succ]
  simp only [errE, Pi.add_apply, cellE, injE, flipS, hi, Fin.val_zero, Fin.val_succ,
    ite_true, Nat.add_one_ne_zero, ite_false, add_zero, Nat.add_sub_cancel, zero_le]
  have e : ∀ x : Fin (E.s * E.S₀), (if (x : ℕ) + 1 ≤ E.slot i * E.S₀ + τ then
      E.stepFlip sec F t i q x + (if (x : ℕ) + 1 = E.s * E.S₀ then E.bwFlipN sec F (t + 1) i q
        else 0) else 0) =
      if (x : ℕ) + 1 ≤ E.slot i * E.S₀ + τ then E.stepFlip sec F t i q x else 0 := fun x => by
    split_ifs <;> first | (exfalso; omega) | simp
  simp only [show ¬ (0 = E.s * E.S₀) by omega, ↓reduceIte, add_zero, e]
  rw [show ∑ J : Fin (E.s * E.S₀), (if (J : ℕ) + 1 ≤ E.slot i * E.S₀ + τ then
      E.stepFlip sec F t i q J else 0) =
      ∑ J ∈ range (E.slot i * E.S₀ + τ), E.stepFlip sec F t i q J by
    rw [← sum_range (fun J => if J + 1 ≤ E.slot i * E.S₀ + τ then E.stepFlip sec F t i q J
      else 0), ← sum_filter]
    congr 1
    ext J
    simp only [mem_filter, mem_range]
    omega]
  have hI : ∑ J ∈ range (E.slot i * E.S₀), E.stepFlip sec F t i q J =
      ∑ J ∈ range (E.slot i * E.S₀), E.idleFlip sec F t i q J := by
    refine sum_congr rfl fun J hJ => ?_
    rw [mem_range] at hJ
    unfold stepFlip idleFlip
    rw [dite_eq_right fun h => by omega]
  have hDt : ∑ J ∈ range τ, E.stepFlip sec F t i q (E.slot i * E.S₀ + J) =
      ∑ j : Fin E.S₀ with j.val < τ,
        dataFlip (cssH E.HX E.HZ) (cssτ E.τX E.τZ) (E.slotLab t i) (rdS sec) (E.pfl sec F)
          0 j q := by
    symm
    refine sum_bij (fun (j : Fin E.S₀) _ => j.val) ?_ ?_ ?_ ?_
    · intro j hj
      simpa using hj
    · intro a _ b _ h
      exact Fin.ext h
    · intro J hJ
      rw [mem_range] at hJ
      exact ⟨⟨J, by omega⟩, by simpa using hJ, rfl⟩
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    unfold stepFlip
    rw [dite_eq_left ⟨by omega, by rw [add_one_mul]; omega⟩]
    congr 1
    exact Fin.ext (by simp)
  rw [sum_range_add, hI, hDt]
  ring

/-- The data entering the extraction of round `t` on a live block. -/
theorem bf_gate_pst (hF : E.EncFree F) (hL : E.LinkLive) {C : Type}
    (out : Fin B × C → Fin T → F2) (t : Fin T) {i : Fin B} (hi : E.live t i = true) (q : Q) :
    F2.ofBool ((run (E.pbas sec) (E.gateSeg t) (E.pfl sec F) 0 (E.pst sec F t)).v (.inl (i, q))) =
      blin (E.chain.mat sec t) (dataG (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) t)
        (i, q) + E.gateFlip sec F t i q + E.injFlip sec F t i q := by
  refine E.gate_step sec F hF hL t _ _ ?_ ?_ ?_ hi q
  · intro h0 p
    rw [h0]
    rfl
  · intro m' i' q' hm' hl'
    have h := E.bf_pst_dat sec F hF hL out _ m' i' q' rfl (by omega) hl'
    rw [← hm', bwFlipN, dite_eq_left t.isLt] at h
    exact h
  · intro m' i' q' hm' hl' hsec
    rw [hm']
    exact E.dataG_dead hL sec _ (fun i q k t h => E.errE_eq_zero sec F out i q k t h) m'
      (by omega) i' q' hl' hsec

/-- **The record of a reader of a live block** in the picture `sec` is the engine's measured
outcome (Gottesman `arXiv:1310.2984v3`, §5): the parity of the engine data after the gate step
with the engine flips up to its staggered step, plus its outcome flip. -/
theorem bf_prog_cellA (hF : E.EncFree F) (hL : E.LinkLive) {C : Type}
    (out : Fin B × C → Fin T → F2) (t : Fin T) {i : Fin B} (hi : E.live t i = true)
    {a : CX ⊕ CZ} (ha : rdS sec a = true) :
    F2.ofBool ((run (E.pbas sec) E.prog (E.pfl sec F) 0 0).r
      (E.cellA t i a (lastStep E.evenOrder.two_le))) =
      (∑ q, cssH E.HX E.HZ a q *
        (blin (E.chain.mat sec t) (dataG (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) t)
          (i, q) +
        ∑ k : Fin (E.s * E.S₀ + 1) with k.val ≤ E.slot i * E.S₀ + cssτ E.τX E.τZ a q,
          E.errE sec F out (.inl ((i, q), k, t)))) + E.outFlip sec F t i a := by
  rw [E.run_prog_r sec F t rfl rfl, pst_succ, roundProg_eq, run_append,
    E.bf_run_extSeg_rec sec F t hi ha]
  simp only [E.bf_gate_pst sec F hF hL out t hi, outFlip, hi, ite_true,
    E.sum_errE_le sec F out t hi _ (cssτ E.τX E.τZ a _).isLt]
  rw [add_assoc]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  ring

/-- **The syndrome records of the `X` picture** (Gottesman `arXiv:1310.2984v3`, §5): the record
of the check `c` of `HX` of a live block `i` in round `t` is the engine's `measuredG` of
`errX F`, with the block-diagonal check matrix and the staggered schedule `stagger slot τX`. -/
theorem phys_measuredX (hF : E.EncFree F) (hL : E.LinkLive) (t : Fin T)
    {i : Fin B} (hi : E.live t i = true) (c : CX) :
    F2.ofBool ((run E.basis E.prog (fun l => (F l).1) 0 0).r
      (E.cellA t i (.inl c) (lastStep E.evenOrder.two_le))) =
      measuredG (bdiag E.HX) (stagger E.slot E.τX) (fun t => blin (E.chain.mat false t))
        (E.errX F).1 t (i, c) := by
  have h := E.bf_prog_cellA false F hF hL
    (fun ic t => E.outFlip false F t ic.1 (.inl ic.2)) t hi
    (a := .inl c) rfl
  refine h.trans ?_
  unfold measuredG
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp only [bdiag, cssH_inl, cssτ_inl, stagger_val, ite_true]
    congr 1
    simp [errX, cellE, injE]
  · intro b _ hb
    simp [bdiag, Ne.symm hb]
  · simp

/-- **The syndrome records of the `Z` picture** (Gottesman `arXiv:1310.2984v3`, §5): the record
of the check `c` of `HZ` of a live block `i` in round `t` is the engine's `measuredG` of
`errZ F`, with the transposed gate steps and the staggered schedule `stagger slot τZ`. -/
theorem phys_measuredZ (hF : E.EncFree F) (hL : E.LinkLive) (t : Fin T)
    {i : Fin B} (hi : E.live t i = true) (c : CZ) :
    F2.ofBool ((run (fun l => !E.basis l) E.prog (fun l => (F l).2) 0 0).r
      (E.cellA t i (.inr c) (lastStep E.evenOrder.two_le))) =
      measuredG (bdiag E.HZ) (stagger E.slot E.τZ) (fun t => blin (E.chain.mat false t).transpose)
        (E.errZ F).1 t (i, c) := by
  have h := E.bf_prog_cellA true F hF hL
    (fun ic t => E.outFlip true F t ic.1 (.inr ic.2)) t hi
    (a := .inr c) rfl
  refine h.trans ?_
  simp only [TeleChain.mat_transpose]
  unfold measuredG
  rw [Fintype.sum_prod_type, sum_eq_single i]
  · simp only [bdiag, cssH_inr, cssτ_inr, stagger_val, ite_true]
    congr 1
    simp [errZ, cellE, injE]
  · intro b _ hb
    simp [bdiag, Ne.symm hb]
  · simp

/-! ### The read-outs -/

/-- **The Bell read-outs** (Gottesman `arXiv:1310.2984v3`, §6): the record of the transversal
measurement of qubit `q` of block `i` at the round boundary `t`, in the picture `sec` in which it
is a `Z` measurement, is the engine data entering round `t` plus the read-out flip. -/
theorem phys_readout (hF : E.EncFree F) (hL : E.LinkLive) {C : Type}
    (out : Fin B × C → Fin T → F2) (t : Fin T) {i : Fin B} (hr : E.ReadAt t i) (q : Q)
    (hb : E.pbas sec (E.lR t.castSucc i q) = false) :
    F2.ofBool ((run (E.pbas sec) E.prog (E.pfl sec F) 0 0).r (E.lR t.castSucc i q)) =
      dataG (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) t (i, q) +
        E.readE sec F (t.castSucc, (i, q)) := by
  have hl : E.labRound (E.lR t.castSucc i q) = t := rfl
  have hp : E.labPart (E.lR t.castSucc i q) = 1 := by simp [labPart, lR, t.isLt.ne]
  rw [E.run_prog_r sec F t hl hp, pst_succ, roundProg]
  have hne : ∀ (P : List (E.Lab × Op (Qubit B T Q CX CZ))),
      (∀ x ∈ P, E.labKind x.1 ≠ 0) → ∀ s : PSt (Qubit B T Q CX CZ) E.Lab,
      (run (E.pbas sec) P (E.pfl sec F) 0 s).r (E.lR t.castSucc i q) = s.r (E.lR t.castSucc i q) :=
    fun P hP s => BlockProg.run_r_of_notMem _ _ _ _ _ fun hx => by
      obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hx
      exact hP x hx (by rw [hxl]; rfl)
  rw [run_append, hne, run_append, hne, run_append, hne, run_append, hne, run_append, hne]
  · have hw : ¬ E.WaitAt t i := E.not_waitAt_of_readAt hr
    obtain ⟨k, hk, hkt, hki⟩ := hr
    have hm : E.liveN (E.chain.start + E.chain.period * k + 1) i = true := by
      rcases hki with rfl | rfl
      exacts [hk.2.1, hk.2.2]
    rw [readSeg, run_append]
    refine (E.bf_run_measBlocks sec F (fun i => E.ReadAt t i) t.castSucc ⟨k, hk, hkt, hki⟩ q _
      hb fun h => hw h.2).trans ?_
    rw [E.run_bwSeg_v sec F hw, ← E.bf_pst_dat sec F hF hL out t _ i q (by omega) (by omega) hm,
      bwFlipN, dite_eq_left t.isLt, bwFlip, ite_eq_right hw, add_zero]
  · intro x hx
    obtain ⟨c, -, hq⟩ := fst_injSeg hx
    rcases hq with ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩ <;> rw [ho] <;> simp [labKind, lEP, lEC, lI]
  · intro x hx
    obtain ⟨k', q', -, hq⟩ := fst_cnotSeg hx
    rw [hq]
    simp only [labKind, cellD]
    split_ifs <;> decide
  · intro x hx
    obtain ⟨k', e', q', -, hq⟩ := fst_linkSeg hx
    rw [hq]
    simp only [labKind, cellD]
    split_ifs <;> decide
  · intro x hx
    obtain ⟨i', q', -, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    simp only [labKind, cellD]
    split_ifs <;> decide
  · intro x hx
    obtain ⟨i', -, ⟨q', J, -, hq⟩ | ⟨a', j, hq⟩⟩ := fst_extSeg hx <;> rw [hq] <;>
      simp only [labKind, cellD, cellA] <;> (try split_ifs) <;> decide

/-- **The final read-outs**: the record of the final measurement of qubit `q` of a block live at
the end, in the picture `sec` in which it is a `Z` measurement, is the engine data after the last
round plus the read-out flip. -/
theorem phys_final (hF : E.EncFree F) (hL : E.LinkLive) {C : Type}
    (out : Fin B × C → Fin T → F2) {i : Fin B} (hi : E.EndLive i) (q : Q)
    (hb : E.pbas sec (E.lR (Fin.last T) i q) = false) :
    F2.ofBool ((run (E.pbas sec) E.prog (E.pfl sec F) 0 0).r (E.lR (Fin.last T) i q)) =
      dataG (fun t => blin (E.chain.mat sec t)) (E.errE sec F out) T (i, q) +
        E.readE sec F (Fin.last T, (i, q)) := by
  rw [prog, run_append]
  refine (E.bf_run_measBlocks sec F (fun i => E.EndLive i) (Fin.last T) hi q _ hb
    fun h => lt_irrefl T h.1).trans ?_
  have h := E.bf_pst_dat sec F hF hL out T (T - 1) i q (by have := hi.1; omega)
    (by have := hi.1; omega) hi.2
  rw [bwFlipN, dite_eq_right (lt_irrefl T), add_zero] at h
  exact congrArg (· + _) h

/-! ### The circuit -/

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The record of the circuit at zero tape** on a label is the run of the picture of the basis
of its operation: the `Z` picture for `X` measurements, the `X` picture otherwise, with the faults
extended by `0` to the labels outside the program. -/
theorem record_circ_zero (F : (E.circ rdo).L → Fault) (l : (E.circ rdo).L) :
    (E.circ rdo).record F 0 l =
      (run (E.pbas (E.basis l.val)) E.prog
        (E.pfl (E.basis l.val) (CSSLine.ext F)) 0 0).r l.val := by
  rw [E.record_circ rdo F 0 l]
  have h0 : (CSSLine.ext (0 : (E.circ rdo).L → Bool) : E.Lab → Bool) = 0 := by
    funext y
    simp only [CSSLine.ext]
    split_ifs <;> rfl
  have h1 : (CSSLine.ext fun l => (F l).1 : E.Lab → PF) = E.pfl false (CSSLine.ext F) := by
    funext y
    simp only [CSSLine.ext, pfl, Bool.cond_false]
    split_ifs <;> rfl
  have h2 : (CSSLine.ext fun l => (F l).2 : E.Lab → PF) = E.pfl true (CSSLine.ext F) := by
    funext y
    simp only [CSSLine.ext, pfl, Bool.cond_true]
    split_ifs <;> rfl
  rw [h0, h1, h2]
  cases E.basis l.val <;> rfl

end SingleShotBlocks.Phys.Spec
