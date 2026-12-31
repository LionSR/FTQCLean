/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhysFault

/-!
# The gate step of a round of the physical circuit

For the physical circuit of one run of the single-shot engine (`SingleShotBlocks.Phys.Spec`,
`FTQCLean.FT.Tower.PhysCircuit`), this file computes one picture of the gate step of a round
(Gottesman `arXiv:1310.2984v3`, §6, the teleported gates): the transversal measurements of the
round boundary, the injections of the pairs, the transversal `CNOT`s of the gate and of the link
(Gottesman §6, lines 439–443) and the waits, at zero tape and with fault-free encoding networks.
On every live block the result is the gate step of the engine (`TeleChain.mat`) applied to the
incoming errors, plus the flip of the gate step and the injected error at the engine index `0`
(`Spec.gateFlip`, `Spec.injFlip`).

## Main statements

* `SingleShotBlocks.Phys.run_flatMap_v_local`, `run_flatMap_r_local`: a run of programs on
  disjoint sets of qubits, read on one of them.
* `SingleShotBlocks.Phys.Spec.gate_step`: **the gate step of a round on a live block.**

The hypotheses `Spec.EncFree` (no faults on the noiseless encoding networks) and
`Spec.LinkLive` (the two blocks of every link are live in its round, as the engine assumes when it
applies the link) are used; at most one pair is injected in a round
(`Spec.pairRound_injective`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, §5 (error correction) and §6
(gates).
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc ConstantOverheadCircuit

namespace SingleShotBlocks

/-! ### The gate step of a chain away from the target -/

namespace TeleChain

variable {B T Nt : ℕ} (C : TeleChain B T Nt) {Q : Type*}

/-- The transversal `CNOT` of step `k` keeps the error of every block but its target. -/
theorem blin_mat_cnot_ne (rev : Bool) (k : Fin Nt) {i : Fin B} (hi : i ≠ (C.gate k).tgt rev)
    (u : Fin B × Q → F2) (q : Q) :
    blin (C.mat rev (C.start + C.period * k + 1)) u (i, q) = u (i, q) := by
  have hp := C.three_le_period
  refine C.blin_mat_of_forall rev
    (fun k' hk' => absurd (show C.period * k + 1 = C.period * k' by omega)
      (C.period_mul_add_ne one_pos (by omega)))
    (fun k' hk' => ?_)
    (fun k' hk' => absurd (show C.period * k' + 2 = C.period * k + 1 by omega)
      (C.period_mul_add_ne_add (by omega) (by omega) (by omega)))
    (fun k' hk' => absurd (show C.period * k' + 3 = C.period * k + 1 by omega)
      (C.period_mul_add_ne_add (by have := C.four_le_period; omega) (by omega) (by omega))) u q
  obtain rfl : k' = k := Fin.ext (C.eq_of_period_mul_add_eq (r := 1) (by omega))
  exact hi

end TeleChain

namespace Phys

/-! ### Runs of programs on disjoint sets of qubits -/

section Local

variable {R L α : Type} [DecidableEq R] [DecidableEq L] (β : L → Bool) (F : L → PF)
  (ω : L → Bool)

/-- A run of a program on the qubits `U` depends only on the incoming bits of `U`. -/
theorem run_v_congr_on {U : Set R} {P : List (L × Op R)} (hP : ∀ x ∈ P, ∀ r ∈ x.2.supp, r ∈ U)
    {s s' : PSt R L} (h : ∀ r ∈ U, s.v r = s'.v r) :
    ∀ r ∈ U, (run β P F ω s).v r = (run β P F ω s').v r := by
  induction P generalizing s s' with
  | nil => exact h
  | cons x P ih =>
    refine ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) fun r hr => ?_
    by_cases hx : r ∈ x.2.supp
    · exact step_v_congr_of_supp _ _ _ _ _
        (fun r' hr' => h r' (hP x List.mem_cons_self r' hr')) hx
    · rw [BlockProg.step_v_of_notMem _ _ _ _ _ _ hx, BlockProg.step_v_of_notMem _ _ _ _ _ _ hx]
      exact h r hr

/-- The record of a run of a program on the qubits `U` depends only on the incoming bits of `U`
and the incoming record. -/
theorem run_r_congr_on {U : Set R} {P : List (L × Op R)} (hP : ∀ x ∈ P, ∀ r ∈ x.2.supp, r ∈ U)
    {s s' : PSt R L} (h : ∀ r ∈ U, s.v r = s'.v r) {l : L} (hl : s.r l = s'.r l) :
    (run β P F ω s).r l = (run β P F ω s').r l := by
  induction P generalizing s s' with
  | nil => exact hl
  | cons x P ih =>
    refine ih (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (fun r hr => ?_) ?_
    · by_cases hx : r ∈ x.2.supp
      · exact step_v_congr_of_supp _ _ _ _ _
          (fun r' hr' => h r' (hP x List.mem_cons_self r' hr')) hx
      · rw [BlockProg.step_v_of_notMem _ _ _ _ _ _ hx,
          BlockProg.step_v_of_notMem _ _ _ _ _ _ hx]
        exact h r hr
    · by_cases hx : l = x.1
      · subst hx
        exact step_r_congr_of_supp _ _ _ _ _
          (fun r' hr' => h r' (hP x List.mem_cons_self r' hr')) hl
      · rw [BlockProg.step_r_of_ne _ _ _ _ _ _ hx, BlockProg.step_r_of_ne _ _ _ _ _ _ hx]
        exact hl

variable {β F ω}

/-- **A run of programs on disjoint sets of qubits**, read on the qubits of one of them, is the
run of that program alone. -/
theorem run_flatMap_v_local {g : α → List (L × Op R)} {U : α → Set R}
    (hU : ∀ a, ∀ x ∈ g a, ∀ r ∈ x.2.supp, r ∈ U a) (hd : ∀ a b, a ≠ b → ∀ r ∈ U a, r ∉ U b) :
    ∀ {l : List α}, l.Nodup → ∀ (s : PSt R L) {a : α}, a ∈ l → ∀ r ∈ U a,
      (run β (l.flatMap g) F ω s).v r = (run β (g a) F ω s).v r := by
  intro l
  induction l with
  | nil => intro _ _ a ha; simp at ha
  | cons b l ih =>
    intro hl s a ha r hr
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, run_append]
    by_cases hab : a = b
    · subst hab
      refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hx' => ?_
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
      exact hd a c (fun h => hl.1 (h ▸ hc)) r hr (hU c x hxc r hx')
    · rw [ih hl.2 _ ((List.mem_cons.1 ha).resolve_left hab) r hr]
      refine run_v_congr_on β F ω (hU a) (fun r' hr' => ?_) r hr
      exact BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hx' =>
        hd a b hab r' hr' (hU b x hx r' hx')

/-- **A run of programs on disjoint sets of qubits**, read on a record cell written only by one of
them, is the run of that program alone. -/
theorem run_flatMap_r_local {g : α → List (L × Op R)} {U : α → Set R}
    (hU : ∀ a, ∀ x ∈ g a, ∀ r ∈ x.2.supp, r ∈ U a) (hd : ∀ a b, a ≠ b → ∀ r ∈ U a, r ∉ U b)
    {a : α} {lb : L} (hlb : ∀ b, b ≠ a → ∀ x ∈ g b, x.1 ≠ lb) :
    ∀ {l : List α}, l.Nodup → ∀ (s : PSt R L), a ∈ l →
      (run β (l.flatMap g) F ω s).r lb = (run β (g a) F ω s).r lb := by
  intro l
  induction l with
  | nil => intro _ _ ha; simp at ha
  | cons b l ih =>
    intro hl s ha
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, run_append]
    by_cases hab : a = b
    · subst hab
      refine BlockProg.run_r_of_notMem _ _ _ _ _ fun hx => ?_
      obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hx
      obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
      exact hlb c (fun h => hl.1 (h ▸ hc)) x hxc hxl
    · rw [ih hl.2 _ ((List.mem_cons.1 ha).resolve_left hab)]
      refine run_r_congr_on β F ω (hU a) (fun r' hr' => ?_) ?_
      · exact BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hx' =>
          hd a b hab r' hr' (hU b x hx r' hx')
      · refine BlockProg.run_r_of_notMem _ _ _ _ _ fun hx => ?_
        obtain ⟨x, hx, hxl⟩ := List.mem_map.1 hx
        exact hlb b (Ne.symm hab) x hx hxl

/-- **Waits** add the faults of their labels. -/
theorem bf_run_waitProg {lab : α → L} {e : α → R} (he : Function.Injective e) {l : List α}
    (hl : l.Nodup) (s : PSt R L) {a : α} (ha : a ∈ l) :
    F2.ofBool ((run β (waitProg lab e l) F ω s).v (e a)) =
      F2.ofBool (s.v (e a)) + F2.ofBool (F (lab a)).1.1 := by
  have hP : (waitProg lab e l).Pairwise SuppDisj := by
    refine List.pairwise_map.2 (hl.imp fun {a b} hab r hr hr' => ?_)
    simp only [Op.supp, List.mem_singleton] at hr hr'
    exact hab (he (hr.symm.trans hr'))
  rw [run_v_of_pairwise β hP F ω s (List.mem_map.2 ⟨a, ha, rfl⟩) (by simp [Op.supp])]
  exact bf_step_wait _ _ _ _ _ _

theorem run_waitProg_v_of_notMem {lab : α → L} {e : α → R} {l : List α} (s : PSt R L) {r : R}
    (h : ∀ a ∈ l, e a ≠ r) : (run β (waitProg lab e l) F ω s).v r = s.v r :=
  BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha (List.mem_singleton.1 hr).symm

/-- **The encoding network without faults and without tape** leaves its qubits at `0` in either
picture. -/
theorem run_encProg_zero {Q' : Type} [Fintype Q'] [DecidableEq Q'] {V : LinearCode F2 Q'}
    (D : FTQCLean.Tower.PivotBasis V) {γ : L → Bool} {lp : Q' → L} {lc : D.pairs → L}
    (hb : EncBasis D γ lp lc ∨ EncBasis D (fun l => !γ l) lp lc) (e : Q' ↪ R) (s : PSt R L)
    (j : Q') : F2.ofBool ((run γ (encProg D e lp lc) 0 0 s).v (e j)) = 0 := by
  rcases hb with hb | hb
  · have h := toF_run_encProg_x D γ 0 (e := e) hb s j
    rw [toF_apply] at h
    rw [h]
    simp [FTQCLean.Tower.PivotBasis.encX, FTQCLean.Tower.PivotBasis.pivIn]
  · have h := toF_run_encProg_z D (fun l => !γ l) 0 (e := e) hb s j
    simp only [Bool.not_not, toF_apply] at h
    rw [h]
    simp [FTQCLean.Tower.PivotBasis.encZ, FTQCLean.Tower.PivotBasis.offIn]

end Local

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  [DecidableEq CX] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-- **The encoding networks are fault-free**: the faults vanish on their preparations and
`CNOT`s. -/
def EncFree (F : E.Lab → Fault) : Prop :=
  (∀ c o, F (E.lEP c o) = 0) ∧ ∀ c pr, F (E.lEC c pr) = 0

/-! ### The operations of the segments of the gate step -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The operations of the transversal measurements of round `t`: the measurement of a data qubit
of a block measured at the boundary `t`, labelled by its read-out location. -/
theorem mem_measSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.measSeg t) :
    ∃ i q, E.ReadAt t i ∧ x = (E.lR t.castSucc i q, .meas (.inl (i, q))) := by
  simp only [measSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, q, h, rfl⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The operations of the boundary waits of round `t`: the wait on a data qubit of a block that
carries a code block across the boundary `t`, labelled by its read-out location. -/
theorem mem_bwSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.bwSeg t) :
    ∃ i q, E.WaitAt t i ∧ x = (E.lR t.castSucc i q, .wait (.inl (i, q))) := by
  simp only [bwSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, q, h, rfl⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The operations of the read-out time step of round `t`**: the transversal measurement of a
qubit of a block measured at the boundary `t`, or the boundary wait of a qubit of a block that
carries a code block across it, each labelled by the read-out location of the qubit. -/
theorem mem_readSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.readSeg t) :
    ∃ i q, (E.ReadAt t i ∧ x = (E.lR t.castSucc i q, .meas (.inl (i, q)))) ∨
      (E.WaitAt t i ∧ x = (E.lR t.castSucc i q, .wait (.inl (i, q)))) := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, q, h, rfl⟩ := E.mem_bwSeg hx
    exact ⟨i, q, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨i, q, h, rfl⟩ := E.mem_measSeg hx
    exact ⟨i, q, Or.inl ⟨h, rfl⟩⟩

omit [DecidableEq CX] [DecidableEq CZ] in
theorem mem_cnotSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.cnotSeg t) :
    ∃ k q, E.CnotAt t k ∧ x.2.supp =
      [.inl ((E.chain.gate k).data, q), .inl ((E.chain.gate k).anc₁, q)] := by
  simp only [cnotSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨k, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨k, q, h, rfl⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The transversal `CNOT` of round `t` is that of the unique gate acting in it. -/
theorem cnotSeg_eq {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) :
    E.cnotSeg t = cnotProg (fun q => E.cellD t (E.chain.gate k).data q E.gateJ)
      (fun q => .inl ((E.chain.gate k).data, q)) (fun q => .inl ((E.chain.gate k).anc₁, q))
      (fun _ h => (E.chain.gate k).data_ne_anc₁ (Prod.mk.inj (Sum.inl.inj h)).1)
      (univ : Finset Q).toList := by
  unfold cnotSeg
  rw [flatMap_eq_of_unique (List.nodup_finRange Nt) (List.mem_finRange k)
    fun k' _ hk' => ite_eq_right_iff.2 fun h => absurd (E.cnotAt_unique h hk) hk']
  exact ite_eq_left_iff.2 fun h => absurd hk h

/-! ### The gate step on one block -/

variable (sec : Bool) (F : E.Lab → Fault)

/-- The transversal measurements leave the blocks that are not measured. -/
theorem run_measSeg_v {t : Fin T} {i : Fin B} (hi : ¬ E.ReadAt t i) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    (run (E.pbas sec) (E.measSeg t) (E.pfl sec F) 0 s).v (.inl (i, q)) = s.v (.inl (i, q)) := by
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  obtain ⟨i', q', h, rfl⟩ := E.mem_measSeg hx
  simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hr
  exact hi (hr.1 ▸ h)

/-- **The boundary waits of round `t`** add their faults to the data of the blocks that carry a
code block across the boundary `t`, and leave the other blocks. -/
theorem bf_run_bwSeg (t : Fin T) (i : Fin B) (q : Q) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.bwSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + E.bwFlip sec F t i q := by
  have hU : ∀ i', ∀ x ∈ (if E.WaitAt t i' then
      waitProg (fun q => E.lR t.castSucc i' q) (fun q => (.inl (i', q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList else []), ∀ r ∈ x.2.supp,
      r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (i', q)} := by
    intro i' x hx r hr
    split_ifs at hx
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx
      exact ⟨q', List.mem_singleton.1 hr⟩
    · simp at hx
  have hd : ∀ a b : Fin B, a ≠ b → ∀ r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (a, q)},
      r ∉ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (b, q)} := by
    rintro a b hab r ⟨q, rfl⟩ ⟨q', h⟩
    exact hab (Prod.mk.inj (Sum.inl.inj h)).1
  unfold bwSeg bwFlip
  rw [run_flatMap_v_local hU hd (List.nodup_finRange B) s (List.mem_finRange i) _
    ⟨q, rfl⟩]
  split_ifs with h
  · exact bf_run_waitProg (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2) (nodup_toList _) s
      (mem_toList.2 (mem_univ q))
  · simp

/-- **The read-out time step on a block that is not measured** adds the fault of its boundary
wait, if it waits there (`Spec.bwFlip`). -/
theorem bf_run_readSeg_v {t : Fin T} {i : Fin B} (hi : ¬ E.ReadAt t i) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.readSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + E.bwFlip sec F t i q := by
  rw [readSeg, run_append, E.run_measSeg_v sec F hi, E.bf_run_bwSeg]

/-- The boundary waits leave the blocks that do not wait. -/
theorem run_bwSeg_v {t : Fin T} {i : Fin B} (hi : ¬ E.WaitAt t i) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    (run (E.pbas sec) (E.bwSeg t) (E.pfl sec F) 0 s).v (.inl (i, q)) = s.v (.inl (i, q)) := by
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  obtain ⟨i', q', h, rfl⟩ := E.mem_bwSeg hx
  simp only [Op.supp, List.mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at hr
  exact hi (hr.1 ▸ h)

/-- The transversal `CNOT` leaves the blocks outside it. -/
theorem run_cnotSeg_v {t : Fin T} {i : Fin B} (hi : ¬ E.InCnot t i) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    (run (E.pbas sec) (E.cnotSeg t) (E.pfl sec F) 0 s).v (.inl (i, q)) = s.v (.inl (i, q)) := by
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  obtain ⟨k, q', h, hs⟩ := E.mem_cnotSeg hx
  rw [hs] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, Prod.mk.injEq] at hr
  rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hi ⟨k, h, Or.inl h1.symm⟩
  · exact hi ⟨k, h, Or.inr h1.symm⟩

omit [DecidableEq CX] [DecidableEq CZ] in
theorem mem_linkSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.linkSeg t) :
    ∃ k e q, E.LinkAt t k e ∧ x.2.supp = [.inl (e.1, q), .inl (e.2, q)] := by
  simp only [linkSeg, List.mem_flatMap, List.mem_finRange, mem_toList, mem_univ, true_and] at hx
  obtain ⟨k, e, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨k, e, q, h, rfl⟩
  · simp at hx

/-- The transversal `CNOT`s of the links leave the blocks outside them. -/
theorem run_linkSeg_v {t : Fin T} {i : Fin B} (hi : ¬ E.InLink t i) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    (run (E.pbas sec) (E.linkSeg t) (E.pfl sec F) 0 s).v (.inl (i, q)) = s.v (.inl (i, q)) := by
  refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
  obtain ⟨k, e, q', h, hs⟩ := E.mem_linkSeg hx
  rw [hs] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, Prod.mk.injEq] at hr
  rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hi ⟨k, e, h, Or.inl h1.symm⟩
  · exact hi ⟨k, e, h, Or.inr h1.symm⟩

omit [DecidableEq CX] [DecidableEq CZ] in
theorem pairwise_cnotProg {t : Fin T} {a b : Fin B} (hab : a ≠ b) :
    (cnotProg (fun q => E.cellD t a q E.gateJ) (fun q => (.inl (a, q) : Qubit B T Q CX CZ))
      (fun q => .inl (b, q)) (fun _ h => hab (Prod.mk.inj (Sum.inl.inj h)).1)
      (univ : Finset Q).toList).Pairwise SuppDisj := by
  refine List.pairwise_map.2 ((nodup_toList _).imp fun {x y} hxy r hr hr' => ?_)
  simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr hr'
  rcases hr with rfl | rfl <;> rcases hr' with h | h <;> simp_all

/-- **A transversal `CNOT`** from block `a` to block `b`, on its control, in the picture `sec`:
the control receives the target in the `Z` picture, and the first-qubit part of the fault. -/
theorem bf_run_cnotProg_fst {t : Fin T} {a b : Fin B} (hab : a ≠ b) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (cnotProg (fun q => E.cellD t a q E.gateJ)
      (fun q => (.inl (a, q) : Qubit B T Q CX CZ)) (fun q => .inl (b, q))
      (fun _ h => hab (Prod.mk.inj (Sum.inl.inj h)).1) (univ : Finset Q).toList)
      (E.pfl sec F) 0 s).v (.inl (a, q))) =
      F2.ofBool (s.v (.inl (a, q))) + (if sec then F2.ofBool (s.v (.inl (b, q))) else 0) +
        F2.ofBool (E.pfl sec F (E.cellD t a q E.gateJ)).1.1 := by
  rw [run_v_of_pairwise _ (E.pairwise_cnotProg hab) _ _ _
    (List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩) (by simp [Op.supp])]
  simp only [pbas_cellD, Pi.zero_apply]
  exact bf_step_cnot_fst _ _ _ _ _ _

/-- **A transversal `CNOT`** from block `a` to block `b`, on its target, in the picture `sec`:
the target receives the control in the `X` picture, and the second-qubit part of the fault. -/
theorem bf_run_cnotProg_snd {t : Fin T} {a b : Fin B} (hab : a ≠ b) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (cnotProg (fun q => E.cellD t a q E.gateJ)
      (fun q => (.inl (a, q) : Qubit B T Q CX CZ)) (fun q => .inl (b, q))
      (fun _ h => hab (Prod.mk.inj (Sum.inl.inj h)).1) (univ : Finset Q).toList)
      (E.pfl sec F) 0 s).v (.inl (b, q))) =
      F2.ofBool (s.v (.inl (b, q))) + (if sec then 0 else F2.ofBool (s.v (.inl (a, q)))) +
        F2.ofBool (E.pfl sec F (E.cellD t a q E.gateJ)).1.2 := by
  rw [run_v_of_pairwise _ (E.pairwise_cnotProg hab) _ _ _
    (List.mem_map.2 ⟨q, mem_toList.2 (mem_univ q), rfl⟩) (by simp [Op.supp])]
  simp only [pbas_cellD, Pi.zero_apply]
  exact bf_step_cnot_snd _ _ _ _ _ _

/-- **The transversal `CNOT`** on the data block, in the picture `sec`: the data block receives
the first ancilla block in the `Z` picture, and the first-qubit part of the fault. -/
theorem bf_run_cnotSeg_data {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.cnotSeg t) (E.pfl sec F) 0 s).v (.inl ((E.chain.gate k).data,
      q))) =
      F2.ofBool (s.v (.inl ((E.chain.gate k).data, q))) +
        (if sec then F2.ofBool (s.v (.inl ((E.chain.gate k).anc₁, q))) else 0) +
        F2.ofBool (E.pfl sec F (E.cellD t (E.chain.gate k).data q E.gateJ)).1.1 := by
  rw [E.cnotSeg_eq hk]
  exact E.bf_run_cnotProg_fst sec F (E.chain.gate k).data_ne_anc₁ q s

/-- **The transversal `CNOT`** on the first ancilla block, in the picture `sec`: it receives the
data block in the `X` picture, and the second-qubit part of the fault. -/
theorem bf_run_cnotSeg_anc {t : Fin T} {k : Fin Nt} (hk : E.CnotAt t k) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.cnotSeg t) (E.pfl sec F) 0 s).v (.inl ((E.chain.gate k).anc₁,
      q))) =
      F2.ofBool (s.v (.inl ((E.chain.gate k).anc₁, q))) +
        (if sec then 0 else F2.ofBool (s.v (.inl ((E.chain.gate k).data, q)))) +
        F2.ofBool (E.pfl sec F (E.cellD t (E.chain.gate k).data q E.gateJ)).1.2 := by
  rw [E.cnotSeg_eq hk]
  exact E.bf_run_cnotProg_snd sec F (E.chain.gate k).data_ne_anc₁ q s

/-- **The waits of the gate step** add their faults on the live blocks outside the transversal
`CNOT`s, and leave the other blocks. -/
theorem bf_run_gwaitSeg {t : Fin T} (i : Fin B) (q : Q) (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.gwaitSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      F2.ofBool (s.v (.inl (i, q))) + if E.live t i = true ∧ ¬ E.InCnot t i ∧ ¬ E.InLink t i then
        F2.ofBool (E.pfl sec F (E.cellD t i q E.gateJ)).1.1 else 0 := by
  have hU : ∀ i', ∀ x ∈ (if E.live t i' = true ∧ ¬ E.InCnot t i' ∧ ¬ E.InLink t i' then
      waitProg (fun q => E.cellD t i' q E.gateJ) (fun q => (.inl (i', q) : Qubit B T Q CX CZ))
        (univ : Finset Q).toList else []), ∀ r ∈ x.2.supp,
      r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (i', q)} := by
    intro i' x hx r hr
    split_ifs at hx
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hx
      exact ⟨q', List.mem_singleton.1 hr⟩
    · simp at hx
  have hd : ∀ a b : Fin B, a ≠ b → ∀ r ∈ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (a, q)},
      r ∉ {r : Qubit B T Q CX CZ | ∃ q, r = .inl (b, q)} := by
    rintro a b hab r ⟨q, rfl⟩ ⟨q', h⟩
    exact hab (Prod.mk.inj (Sum.inl.inj h)).1
  unfold gwaitSeg
  rw [run_flatMap_v_local hU hd (List.nodup_finRange B) s (List.mem_finRange i) _
    ⟨q, rfl⟩]
  split_ifs with h
  · exact bf_run_waitProg (fun a b h => (Prod.mk.inj (Sum.inl.inj h)).2) (nodup_toList _) s
      (mem_toList.2 (mem_univ q))
  · simp

/-- **The injections of round `t`**: a block on which no pair is injected is left, and a block on
which the pair `c` is injected carries the faults of the injection waits (the encoding network,
fault-free and at zero tape, prepares the zero error). -/
theorem bf_run_injSeg (hF : E.EncFree F) {t : Fin T} (i : Fin B) (q : Q)
    (s : PSt (Qubit B T Q CX CZ) E.Lab) :
    F2.ofBool ((run (E.pbas sec) (E.injSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      if E.BornAt t i then E.injFlip sec F t i q else F2.ofBool (s.v (.inl (i, q))) := by
  set U : Fin (Nt + Ni) → Set (Qubit B T Q CX CZ) := fun c =>
    {r | E.pairRound c = t ∧ ∃ o, r = E.pairEmb c o} with hUdef
  have hU : ∀ c, ∀ x ∈ (if E.pairRound c = t then
      encProg (E.enc c) (E.pairEmb c) (E.lEP c) (fun pr => E.lEC c pr.val) ++
        waitProg (E.lI c) (E.pairEmb c) (univ : Finset (Q ⊕ Q)).toList else []),
      ∀ r ∈ x.2.supp, r ∈ U c := by
    intro c x hx r hr
    split_ifs at hx with h
    · refine ⟨h, ?_⟩
      simp only [encProg, prepProg, cnotProg, waitProg, List.mem_append, List.mem_map] at hx
      rcases hx with (⟨o, -, rfl⟩ | ⟨pr, -, rfl⟩) | ⟨o, -, rfl⟩
      · exact ⟨o, List.mem_singleton.1 hr⟩
      · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      · exact ⟨o, List.mem_singleton.1 hr⟩
    · simp at hx
  have hemb : ∀ c o, E.pairEmb c o = .inl (Sum.elim (fun _ => E.pairFst c)
      (fun _ => E.pairSnd c) o, Sum.elim id id o) := by
    intro c o
    cases o <;> rfl
  have hd : ∀ a b, a ≠ b → ∀ r ∈ U a, r ∉ U b := by
    rintro a b hab r ⟨ha, o, rfl⟩ ⟨hb, o', h⟩
    rw [hemb, hemb] at h
    have h1 := (Prod.mk.inj (Sum.inl.inj h)).1
    have hA : E.pairFst a = Sum.elim (fun _ => E.pairFst a) (fun _ => E.pairSnd a) o ∨
        E.pairSnd a = Sum.elim (fun _ => E.pairFst a) (fun _ => E.pairSnd a) o := by
      cases o <;> simp
    exact hab (E.pairRound_injective (ha.trans hb.symm))
  unfold injSeg
  by_cases hb : E.BornAt t i
  · rw [ite_eq_left hb]
    obtain ⟨c, hc, hci⟩ := hb
    have ho : ∃ o, E.pairEmb c o = .inl (i, q) ∧
        F2.ofBool (E.pfl sec F (E.lI c o)).1.1 = E.injFlip sec F t i q := by
      have hne := E.pairFst_ne_pairSnd c
      have hsum : E.injFlip sec F t i q =
          (if E.pairFst c = i then F2.ofBool (E.pfl sec F (E.lI c (.inl q))).1.1 else 0) +
          (if E.pairSnd c = i then F2.ofBool (E.pfl sec F (E.lI c (.inr q))).1.1 else 0) := by
        unfold injFlip
        rw [sum_eq_single c, ite_eq_left hc]
        · intro c' _ hc'
          by_cases h' : E.pairRound c' = t
          · rw [ite_eq_left h']
            exact absurd (E.pairRound_injective (h'.trans hc.symm)) hc'
          · rw [ite_eq_right h']
        · simp
      rcases hci with h | h
      · refine ⟨.inl q, by rw [hemb]; simp [h], ?_⟩
        rw [hsum, ite_eq_left h, ite_eq_right fun h' => hne (h.trans h'.symm), add_zero]
      · refine ⟨.inr q, by rw [hemb]; simp [h], ?_⟩
        rw [hsum, ite_eq_left h, ite_eq_right fun h' => hne (h'.trans h.symm), zero_add]
    obtain ⟨o, ho, hv⟩ := ho
    rw [← ho, run_flatMap_v_local hU hd (List.nodup_finRange _) s (List.mem_finRange c) _
      ⟨hc, o, rfl⟩, ite_eq_left hc, run_append, ← hv,
      bf_run_waitProg (E.pairEmb c).injective (nodup_toList _) _ (mem_toList.2 (mem_univ o))]
    have he : run (E.pbas sec) (encProg (E.enc c) (E.pairEmb c) (E.lEP c)
        (fun pr => E.lEC c pr.val)) (E.pfl sec F) 0 s =
        run (E.pbas sec) (encProg (E.enc c) (E.pairEmb c) (E.lEP c)
        (fun pr => E.lEC c pr.val)) 0 0 s := by
      refine run_congr (fun x hx => ⟨rfl, ?_, rfl⟩) s
      simp only [encProg, prepProg, cnotProg, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨o, -, rfl⟩ | ⟨pr, -, rfl⟩
      · simp only [pfl, hF.1 c o]
        cases sec <;> rfl
      · simp only [pfl, hF.2 c pr.val]
        cases sec <;> rfl
    rw [he, run_encProg_zero (E.enc c) ?_ (E.pairEmb c) s o, zero_add]
    cases sec
    · exact Or.inl (E.encBasis c)
    · exact Or.inr (by simpa using E.encBasis c)
  · rw [ite_eq_right hb]
    congr 1
    refine BlockProg.run_v_of_notMem _ _ _ _ _ fun x hx hr => ?_
    obtain ⟨c, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨hc, o, ho⟩ := hU c x hx _ hr
    rw [hemb] at ho
    have h1 := (Prod.mk.inj (Sum.inl.inj ho)).1
    refine hb ⟨c, hc, ?_⟩
    cases o
    · exact Or.inl h1.symm
    · exact Or.inr h1.symm

/-! ### The gate step on a live block -/

/-- **The gate step of round `t`**: the read-outs, the injections, the transversal `CNOT`s of the
gate and of the link, and the waits. -/
noncomputable def gateSeg (t : Fin T) : List (E.Lab × Op (Qubit B T Q CX CZ)) :=
  E.readSeg t ++ E.injSeg t ++ E.cnotSeg t ++ E.linkSeg t ++ E.gwaitSeg t

variable [Fintype CX] [Fintype CZ]

omit [DecidableEq CX] [DecidableEq CZ] in
theorem roundProg_eq (t : Fin T) : E.roundProg t = E.gateSeg t ++ E.extSeg t := rfl

omit [Fintype CX] [Fintype CZ] in
/-- **The gate step of round `t` on a live block**, in the picture `sec` (Gottesman
`arXiv:1310.2984v3`, §6): the engine's gate step `TeleChain.mat` applied to the incoming errors
`u`, plus the flip of the gate step and the injected flip, when the two blocks of every link are
live in its round. The incoming errors are those of the blocks live in the round before, and
vanish on the blocks that are not live in the `X` picture and before the first round. -/
theorem gate_step (hF : E.EncFree F) (hL : E.LinkLive) (t : Fin T)
    (u : Fin B × Q → F2) (s : PSt (Qubit B T Q CX CZ) E.Lab) (h0 : (t : ℕ) = 0 → ∀ p, u p = 0)
    (hIn : ∀ m i q, (t : ℕ) = m + 1 → E.liveN m i = true →
      F2.ofBool (s.v (.inl (i, q))) + E.bwFlip sec F t i q = u (i, q))
    (hDead : ∀ m i q, (t : ℕ) = m + 1 → E.liveN m i = false → (sec = false ∨ ∀ k : Fin Nt,
      ¬ (E.chain.start + E.chain.period * k + 1 = m ∧ (E.chain.gate k).data = i)) → u (i, q) = 0)
    {i : Fin B} (hi : E.live t i = true) (q : Q) :
    F2.ofBool ((run (E.pbas sec) (E.gateSeg t) (E.pfl sec F) 0 s).v (.inl (i, q))) =
      blin (E.chain.mat sec t) u (i, q) + E.gateFlip sec F t i q + E.injFlip sec F t i q := by
  have hp := E.chain.four_le_period
  rw [gateSeg, run_append, E.bf_run_gwaitSeg, run_append, run_append]
  by_cases hb : E.BornAt t i
  · have hc : ¬ E.InCnot t i := by
      rintro ⟨k, hk, -⟩
      rw [← hk.1] at hb
      exact E.not_bornAt_period_mul_add one_pos (by omega) i hb
    have hl : ¬ E.InLink t i := fun ⟨k, e, he, _⟩ => (E.not_killAt_of_linkAt he i).2 hb
    rw [E.run_linkSeg_v sec F hl, E.run_cnotSeg_v sec F hc, run_append,
      E.bf_run_injSeg sec F hF, ite_eq_left hb, ite_eq_left ⟨hi, hc, hl⟩,
      E.gateFlip_of_not_inCnot sec F hc hl]
    have hz : blin (E.chain.mat sec t) u (i, q) = 0 := by
      obtain ⟨c, hct, hci⟩ := hb
      rcases E.pairRound_cases c with ⟨k, rfl, hr, h1, h2⟩ | ⟨j, rfl, hr, -, -⟩
      · rw [← hct, hr]
        refine E.chain.blin_mat_reset0 sec k ?_ u q
        rcases hci with h | h
        · exact Or.inl (h.symm.trans h1)
        · exact Or.inr (h.symm.trans h2)
      · -- an initial pair, injected before the first gate, on blocks not live before
        have hlt := E.period_mul_lt_start j
        rw [← hr, hct] at hlt
        rw [E.chain.mat_of_lt_start sec hlt, TeleChain.blin_resetSetMat_empty]
        rcases ht : (t : ℕ) with _ | m
        · exact h0 ht _
        · refine hDead m i q ht (E.liveN_init_eq_false (j := j) ?_ (by omega))
            (Or.inr fun k hk => by omega)
          simpa [pairFst, pairSnd] using hci
    rw [hz]
    ring
  · obtain ⟨m, hm, hlm, hK⟩ := E.liveN_pred hi hb
    rw [run_append]
    have hpre : ∀ i', ¬ E.KillAt t i' → ¬ E.BornAt t i' → ∀ q',
        F2.ofBool ((run (E.pbas sec) (E.injSeg t) (E.pfl sec F) 0
          (run (E.pbas sec) (E.readSeg t) (E.pfl sec F) 0 s)).v (.inl (i', q'))) =
          F2.ofBool (s.v (.inl (i', q'))) + E.bwFlip sec F t i' q' := by
      intro i' hk' hb' q'
      rw [E.bf_run_injSeg sec F hF, ite_eq_right hb',
        E.bf_run_readSeg_v sec F fun h' => hk' (E.killAt_of_readAt h')]
    rw [E.injFlip_eq_zero hb, add_zero]
    by_cases hc : E.InCnot t i
    · obtain ⟨k, hk, hik⟩ := hc
      have hl := E.not_inLink_of_cnotAt hk i
      rw [ite_eq_right fun h => h.2.1 ⟨k, hk, hik⟩, add_zero, E.run_linkSeg_v sec F hl]
      rw [E.gateFlip_of_cnotAt sec F hk hik]
      have ht : (t : ℕ) = E.chain.start + E.chain.period * k + 1 := hk.1.symm
      have hv : ∀ i', (i' = (E.chain.gate k).data ∨ i' = (E.chain.gate k).anc₁) → ∀ q',
          F2.ofBool ((run (E.pbas sec) (E.injSeg t) (E.pfl sec F) 0
            (run (E.pbas sec) (E.readSeg t) (E.pfl sec F) 0 s)).v (.inl (i', q'))) =
            u (i', q') := by
        intro i' hi' q'
        rw [hpre i' (by rw [ht]; exact E.not_killAt_period_mul_add_one k i')
          (by rw [ht]; exact E.not_bornAt_period_mul_add one_pos (by omega) i')]
        exact hIn _ i' q' ht (E.liveN_pred_of_cnotAt hk hi')
      have hda := (E.chain.gate k).data_ne_anc₁
      rcases hik with h | h
      · subst h
        rw [E.bf_run_cnotSeg_data sec F hk, hv _ (Or.inl rfl), hv _ (Or.inr rfl), ht]
        cases sec
        · rw [E.chain.blin_mat_cnot_ne false k (i := (E.chain.gate k).data)
            (by simpa [TeleGate.tgt] using hda)]
          simp [hda.symm]
        · have := E.chain.blin_mat_tgt true k u q
          simp only [TeleGate.tgt, TeleGate.ctl, ↓reduceIte] at this
          rw [this]
          simp [hda.symm]
      · subst h
        rw [E.bf_run_cnotSeg_anc sec F hk, hv _ (Or.inl rfl), hv _ (Or.inr rfl), ht]
        cases sec
        · have := E.chain.blin_mat_tgt false k u q
          simp only [TeleGate.tgt, TeleGate.ctl, Bool.false_eq_true, ↓reduceIte] at this
          rw [this]
          simp [hda]
        · rw [E.chain.blin_mat_cnot_ne true k (i := (E.chain.gate k).anc₁)
            (by simpa [TeleGate.tgt] using fun h => hda h.symm)]
          simp [hda]
    by_cases hl : E.InLink t i
    · obtain ⟨k, e, hk, hie⟩ := hl
      rw [ite_eq_right fun h => h.2.2 ⟨k, e, hk, hie⟩, add_zero]
      have hne := E.chain.link_ne k e hk.2.1
      rw [E.gateFlip_of_linkAt sec F hk hie]
      have ht : (t : ℕ) = E.chain.start + E.chain.period * k + 3 := hk.1.symm
      have hv : ∀ i', (i' = e.1 ∨ i' = e.2) → ∀ q',
          F2.ofBool ((run (E.pbas sec) (E.cnotSeg t) (E.pfl sec F) 0 (run (E.pbas sec) (E.injSeg t)
            (E.pfl sec F) 0 (run (E.pbas sec) (E.readSeg t) (E.pfl sec F) 0 s))).v
              (.inl (i', q'))) = u (i', q') := by
        intro i' hi' q'
        rw [E.run_cnotSeg_v sec F (E.not_inCnot_of_linkAt hk i'),
          hpre i' (E.not_killAt_of_linkAt hk i').1 (E.not_killAt_of_linkAt hk i').2]
        have hl' : E.liveN t i' = true := by
          rcases hi' with rfl | rfl
          exacts [hk.2.2.1, hk.2.2.2]
        obtain ⟨m', hm', hlm', -⟩ := E.liveN_pred hl' (E.not_killAt_of_linkAt hk i').2
        exact hIn m' i' q' hm' hlm'
      have hmat : ∀ i', blin (E.chain.mat sec t) u (i', q) =
          TeleChain.linkAdd sec e (fun i q => u (i, q)) i' q := by
        intro i'
        rw [ht, E.chain.mat_mul_add_three sec k.isLt, Fin.eta, E.chain.blin_linkMat,
          E.chain.linkApply_of_some _ hk.2.1]
      rw [E.linkSeg_eq hk, hmat]
      rcases hie with rfl | rfl
      · rw [E.bf_run_cnotProg_fst sec F hne, hv _ (Or.inl rfl), hv _ (Or.inr rfl)]
        cases sec <;> simp [TeleChain.linkAdd, TeleChain.linkPair, hne, hne.symm]
      · rw [E.bf_run_cnotProg_snd sec F hne, hv _ (Or.inl rfl), hv _ (Or.inr rfl)]
        cases sec <;> simp [TeleChain.linkAdd, TeleChain.linkPair, hne, hne.symm]
    · rw [ite_eq_left ⟨hi, hc, hl⟩, E.run_linkSeg_v sec F hl, E.run_cnotSeg_v sec F hc,
        hpre i hK hb, hIn m i q hm hlm, E.gateFlip_of_not_inCnot sec F hc hl]
      congr 1
      symm
      by_cases h1 : ∃ k : Fin Nt, E.chain.start + E.chain.period * k + 1 = t ∧
          i = (E.chain.gate k).tgt sec
      · obtain ⟨k, hk, hik⟩ := h1
        cases sec
        · simp only [TeleGate.tgt, Bool.false_eq_true, ↓reduceIte] at hik
          subst hik
          have hd : E.liveN m (E.chain.gate k).data = false := by
            by_contra hd
            rw [Bool.not_eq_false] at hd
            have hdt : E.liveN t (E.chain.gate k).data = true := by
              rw [hm]
              refine E.liveN_succ hd ?_
              rw [← hm, ← hk]
              exact E.not_killAt_period_mul_add_one k _
            exact hc ⟨k, ⟨hk, hdt, hi⟩, Or.inr rfl⟩
          have := E.chain.blin_mat_tgt false k u q
          simp only [TeleGate.tgt, TeleGate.ctl, Bool.false_eq_true, ↓reduceIte] at this
          rw [← hk, this, hDead m _ q hm hd (Or.inl rfl), add_zero]
        · simp only [TeleGate.tgt, ↓reduceIte] at hik
          subst hik
          exact (hc ⟨k, ⟨hk, hi, by rw [← hk]; exact E.liveN_anc₁ k⟩, Or.inl rfl⟩).elim
      · push Not at h1
        refine (E.chain.blin_mat_of_forall sec (fun k hk => ⟨fun h => ?_, fun h => ?_⟩)
          (fun k hk h => h1 k hk h) (fun k hk => ⟨fun h => ?_, fun h => ?_⟩)
          (fun k hk e he h => ?_) u q)
        · exact hb ⟨Fin.castAdd Ni k, by simpa [pairRound] using hk, Or.inl (by simp [pairFst, h])⟩
        · exact hb ⟨Fin.castAdd Ni k, by simpa [pairRound] using hk, Or.inr (by simp [pairSnd, h])⟩
        · exact hK ⟨k, hk, Or.inl h.symm⟩
        · exact hK ⟨k, hk, Or.inr h.symm⟩
        · have hlk := E.linkAt_of_linkLive hL he
          rw [hk] at hlk
          refine hl ⟨k, e, hlk, ?_⟩
          cases sec
          · exact Or.inr h.symm
          · exact Or.inl h.symm

end Spec

end Phys

end SingleShotBlocks
