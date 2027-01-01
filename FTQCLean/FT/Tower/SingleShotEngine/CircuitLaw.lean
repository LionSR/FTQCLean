/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SingleShotEngine.Circuit

/-!
# The law of the physical circuit of the single-shot engine

For the program `SingleShotBlocks.Phys.Spec.prog` of one run of the engine (Gottesman,
`arXiv:1310.2984v3`, Sections 5–7), written in `FTQCLean.FT.Tower.SingleShotEngine.Circuit`, this
file shows that its labels are distinct and that it prepares every qubit before a `CNOT` or a
measurement acts on it, builds the CSS circuit `Spec.circ` on the labels occurring in the program
(so that every label of the circuit occurs), and transfers the frame of the circuit class to it.

## Main statements

* `SingleShotBlocks.Phys.Spec.nodup_prog`, `Spec.prepFirst_prog`.
* `SingleShotBlocks.Phys.Spec.record_circ_add`: the record is the ideal record plus the record
  of the faults alone.
* `SingleShotBlocks.Phys.Spec.xRun_circ_r`, `Spec.zRun_circ_r`, `Spec.record_circ`: the runs and
  the record of the circuit are those of the program on all labels.

**Scope restriction (bare ancillas; sequential gates):** the circuit is that
of `FTQCLean.FT.Tower.SingleShotEngine.Circuit`: noiseless encoding networks of the pairs followed
by fault-free waits carrying the residual errors of the towers, one bare ancilla per check under any
even-overlap ordering schedule (`ExtractionSchedule.EvenOrder`), not the cat-state ancillas of
Gottesman (`arXiv:1310.2984v3`, Section 5), see
`docs/paper-gaps/gottesman_bare_ancilla_extraction.tex`; gates teleported one after another.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset CSSTower CSSTower.BlockProg CSSTower.ExtProg ExtractionSchedule
  SingleShotSpace SingleShotCirc

namespace SingleShotBlocks.Phys

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q]
  (E : Spec B T Nt Ni Q CX CZ)

variable [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ]

/-! #### The labels of the segments -/

/-- The round of a label (`0` for the initial preparations). -/
def labRound : E.Lab → ℕ
  | .inl (.inl (t, _)) => t
  | .inl (.inr (b, _)) => b
  | .inr (.inl (c, _)) => E.pairRound c
  | .inr (.inr (.inl (c, _))) => E.pairRound c
  | .inr (.inr (.inr (.inl (c, _)))) => E.pairRound c
  | .inr (.inr (.inr (.inr _))) => 0

/-- The part of a label: `0` for the initial preparations, `2` for the read-outs after the last
round, `1` for the rounds. -/
def labPart : E.Lab → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr (b, _)) => if (b : ℕ) = T then 2 else 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr (.inl _))) => 1
  | .inr (.inr (.inr (.inr _))) => 0

/-- The segment of a round of a label: `0` read-outs, `1` injections, `2` gate step, `3`
extraction. -/
def labKind : E.Lab → ℕ
  | .inl (.inr _) => 0
  | .inr _ => 1
  | .inl (.inl (_, _, .inl (_, J))) => if (J : ℕ) = E.s * E.S₀ then 2 else 3
  | .inl (.inl (_, _, .inr _)) => 3

/-- The block of an engine cell, a read-out or an initial preparation, the pair of a fault-free
label of a pair. -/
def labIdx : E.Lab → ℕ
  | .inl (.inl (_, i, _)) => i
  | .inl (.inr (_, (i, _))) => i
  | .inr (.inl (c, _)) => c
  | .inr (.inr (.inl (c, _))) => c
  | .inr (.inr (.inr (.inl (c, _)))) => c
  | .inr (.inr (.inr (.inr (i, _)))) => i

/-- The step of a data cell. -/
def labJ : E.Lab → ℕ
  | .inl (.inl (_, _, .inl (_, J))) => J
  | _ => 0

/-- The position of a label relative to the slot `σ`: a data cell before, in or after the slot
(`0`, `1`, `2`); every other label `1`. -/
def zone (σ : ℕ) : E.Lab → ℕ
  | .inl (.inl (_, _, .inl (_, J))) =>
    if (J : ℕ) < σ * E.S₀ then 0 else if (J : ℕ) < (σ + 1) * E.S₀ then 1 else 2
  | _ => 1

variable {E}

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the transversal measurements of round `t` are read-out locations of blocks
measured at the boundary `t`. -/
theorem fst_measSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.measSeg t) :
    ∃ i q, E.ReadAt t i ∧ x.1 = E.lR t.castSucc i q := by
  simp only [measSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨i, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the boundary waits of round `t` are read-out locations of blocks that carry a
code block across the boundary `t`. -/
theorem fst_bwSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.bwSeg t) :
    ∃ i q, E.WaitAt t i ∧ x.1 = E.lR t.castSucc i q := by
  simp only [bwSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨i, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the read-out time step of round `t` are the read-out locations of the boundary
`t` of the blocks measured or waiting there. -/
theorem fst_readSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.readSeg t) :
    ∃ i q, (E.ReadAt t i ∨ E.WaitAt t i) ∧ x.1 = E.lR t.castSucc i q := by
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨i, q, h, hq⟩ := fst_bwSeg hx
    exact ⟨i, q, Or.inr h, hq⟩
  · obtain ⟨i, q, h, hq⟩ := fst_measSeg hx
    exact ⟨i, q, Or.inl h, hq⟩

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem fst_injSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.injSeg t) :
    ∃ c, E.pairRound c = t ∧
      ((∃ o, x.1 = E.lEP c o) ∨ (∃ pr, x.1 = E.lEC c pr) ∨ ∃ o, x.1 = E.lI c o) := by
  simp only [injSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨c, hx⟩ := hx
  split_ifs at hx with h
  · refine ⟨c, h, ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
        exact Or.inl ⟨o, ho⟩
      · obtain ⟨pr, -, hpr⟩ := fst_mem_of_mem_map hx
        exact Or.inr (Or.inl ⟨pr.val, hpr⟩)
    · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
      exact Or.inr (Or.inr ⟨o, ho⟩)
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_cnotSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.cnotSeg t) :
    ∃ k q, E.CnotAt t k ∧ x.1 = E.cellD t (E.chain.gate k).data q E.gateJ := by
  simp only [cnotSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨k, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨k, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_linkSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.linkSeg t) :
    ∃ k e q, E.LinkAt t k e ∧ x.1 = E.cellD t e.1 q E.gateJ := by
  simp only [linkSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨k, e, -, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨k, e, q, h, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_gwaitSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.gwaitSeg t) :
    ∃ i q, E.live t i = true ∧ ¬ E.InCnot t i ∧ ¬ E.InLink t i ∧
      x.1 = E.cellD t i q E.gateJ := by
  simp only [gwaitSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨i, q, h.1, h.2.1, h.2.2, hq⟩
  · simp at hx

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem fst_idleStep {t : Fin T} {i : Fin B} {J : ℕ} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.idleStep t i J) :
    ∃ q, ∃ h : J < E.s * E.S₀, x.1 = E.cellD t i q ⟨J, by omega⟩ := by
  unfold idleStep at hx
  split_ifs at hx with h
  · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
    exact ⟨q, h, hq⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the extraction of block `i`: data cells of extraction steps and ancilla
cells of block `i` in round `t`. -/
theorem fst_extBlk {t : Fin T} {i : Fin B} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.extBlk t i) :
    (∃ q, ∃ J : Fin (E.s * E.S₀ + 1), (J : ℕ) < E.s * E.S₀ ∧ x.1 = E.cellD t i q J) ∨
      ∃ a j, x.1 = E.cellA t i a j := by
  simp only [extBlk, List.mem_append, List.mem_flatMap, List.mem_range] at hx
  rcases hx with (⟨J, -, hx⟩ | hx) | ⟨J, -, hx⟩
  · obtain ⟨q, h, hq⟩ := fst_idleStep hx
    exact Or.inl ⟨q, _, h, hq⟩
  · obtain ⟨y, hy⟩ := fst_mem_slotProg hx
    rcases y with ⟨a, j⟩ | ⟨q, j⟩
    · exact Or.inr ⟨a, j, hy⟩
    · exact Or.inl ⟨q, _, slot_mul_add_lt (E.slot i).isLt j.isLt, hy⟩
  · obtain ⟨q, h, hq⟩ := fst_idleStep hx
    exact Or.inl ⟨q, _, h, hq⟩

omit [DecidableEq CX] [DecidableEq CZ] in
theorem fst_extSeg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)} (hx : x ∈ E.extSeg t) :
    ∃ i, E.live t i = true ∧
      ((∃ q, ∃ J : Fin (E.s * E.S₀ + 1), (J : ℕ) < E.s * E.S₀ ∧ x.1 = E.cellD t i q J) ∨
        ∃ a j, x.1 = E.cellA t i a j) := by
  simp only [extSeg, List.mem_flatMap, List.mem_finRange, true_and] at hx
  obtain ⟨i, hx⟩ := hx
  split_ifs at hx with h
  · exact ⟨i, h, fst_extBlk hx⟩
  · simp at hx

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The labels of round `t`** have round `t` and part `1`. -/
theorem mem_roundProg {t : Fin T} {x : E.Lab × Op (Qubit B T Q CX CZ)}
    (hx : x ∈ E.roundProg t) : E.labRound x.1 = t ∧ E.labPart x.1 = 1 := by
  simp only [roundProg, List.mem_append] at hx
  rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
  · obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    simp [labRound, labPart, lR, t.isLt.ne]
  · obtain ⟨c, hc, h⟩ := fst_injSeg hx
    rcases h with ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩ <;> rw [ho] <;> exact ⟨hc, rfl⟩
  · obtain ⟨k, q, -, hq⟩ := fst_cnotSeg hx
    rw [hq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨k, e, q, -, hq⟩ := fst_linkSeg hx
    rw [hq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
    rw [hq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨i, -, ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq] <;> exact ⟨rfl, rfl⟩

variable (E)

/-! #### Distinct labels -/

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the transversal measurements of a round are distinct. -/
theorem nodup_measSeg (t : Fin T) : ((E.measSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_measProg]
    exact nodup_map_toList fun a b h => by simpa [lR] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the boundary waits of a round are distinct. -/
theorem nodup_bwSeg (t : Fin T) : ((E.bwSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_waitProg]
    exact nodup_map_toList fun a b h => by simpa [lR] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
/-- The labels of the read-out time step are distinct: a block measured at a boundary does not
wait there. -/
theorem nodup_readSeg (t : Fin T) : ((E.readSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_append (E.nodup_bwSeg t) (E.nodup_measSeg t)
    (fun l => ∃ i q, E.WaitAt t i ∧ l = E.lR t.castSucc i q) (fun x hx => fst_bwSeg hx) ?_
  rintro x hx ⟨i', q', hw, he⟩
  obtain ⟨i, q, hr, hq⟩ := fst_measSeg hx
  rw [hq] at he
  simp only [lR, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and] at he
  exact E.not_waitAt_of_readAt hr (he.1 ▸ hw)

omit [Fintype CX] [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] in
theorem nodup_injSeg (t : Fin T) : ((E.injSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange _) _ Fin.val_injective E.labIdx ?_ fun c => ?_
  · intro c x hx
    split_ifs at hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
          rw [ho]
          rfl
        · obtain ⟨pr, -, ho⟩ := fst_mem_of_mem_map hx
          rw [ho]
          rfl
      · obtain ⟨o, -, ho⟩ := fst_mem_of_mem_map hx
        rw [ho]
        rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [List.map_append, map_fst_encProg, map_fst_waitProg]
    have h1 := nodup_map_toList (L := E.Lab) (β := Q ⊕ Q) (lab := E.lEP c)
      fun a b h => by simpa [lEP] using h
    have h2 := nodup_map_toList (L := E.Lab) (β := (E.enc c).pairs)
      (lab := fun pr => E.lEC c pr.val) fun a b h => Subtype.ext (by simpa [lEC] using h)
    have h3 := nodup_map_toList (L := E.Lab) (β := Q ⊕ Q) (lab := E.lI c)
      fun a b h => by simpa [lI] using h
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, h2, ?_⟩, h3, ?_⟩ <;>
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map] at ha hb
      aesop (add norm [lEP, lEC, lI])

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_cnotSeg (t : Fin T) : ((E.cnotSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap_of_unique (List.nodup_finRange _) _ (fun k k' hkk hk => ?_)
    fun k => ?_
  · have hk' : E.CnotAt t k := by
      by_contra h
      exact hk (by simp [h])
    have hn : ¬ E.CnotAt t k' := fun h => hkk (Fin.ext (by
      have h1 := hk'.1
      have h2 := h.1
      have : E.chain.period * k = E.chain.period * k' := by omega
      exact Nat.eq_of_mul_eq_mul_left E.chain.period_pos this))
    simp [hn]
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_cnotProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_linkSeg (t : Fin T) : ((E.linkSeg t).map Prod.fst).Nodup := by
  by_cases h : ∃ k e, E.LinkAt t k e
  · obtain ⟨k, e, h⟩ := h
    rw [E.linkSeg_eq h, map_fst_cnotProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h
  · push Not at h
    rw [E.linkSeg_eq_nil h]
    exact List.nodup_nil

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_gwaitSeg (t : Fin T) : ((E.gwaitSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_waitProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem slotLab_injective (t : Fin T) (i : Fin B) : Function.Injective (E.slotLab t i) := by
  rintro (⟨a, j⟩ | ⟨q, j⟩) (⟨a', j'⟩ | ⟨q', j'⟩) h <;>
    simp only [slotLab, cellA, cellD, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, true_and,
      reduceCtorEq] at h
  · rw [h.1, h.2]
  · obtain ⟨rfl, h⟩ := h
    have := congrArg Fin.val h
    simp only at this
    rw [Fin.ext (by omega : (j : ℕ) = j')]

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_idleStep (t : Fin T) (i : Fin B) (J : ℕ) :
    ((E.idleStep t i J).map Prod.fst).Nodup := by
  unfold idleStep
  split_ifs
  · rw [map_fst_waitProg]
    exact nodup_map_toList fun a b h => by simpa [cellD] using h
  · simp

omit [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_extBlk (t : Fin T) (i : Fin B) : ((E.extBlk t i).map Prod.fst).Nodup := by
  have hS := E.evenOrder
  have hσ := add_one_mul (E.slot i : ℕ) E.S₀
  have hpre := nodup_fst_flatMap (List.nodup_range (n := E.slot i * E.S₀)) (E.idleStep t i)
    (key := id) Function.injective_id E.labJ (fun J x hx => by
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      rfl) fun J => E.nodup_idleStep t i J
  have hpost := nodup_fst_flatMap (List.nodup_range (n := E.s * E.S₀ - (E.slot i + 1) * E.S₀))
    (fun J => E.idleStep t i ((E.slot i + 1) * E.S₀ + J))
    (key := fun J => (E.slot i + 1) * E.S₀ + J) (add_right_injective _) E.labJ
    (fun J x hx => by
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      rfl) fun J => E.nodup_idleStep t i _
  have hslot := slotProg_nodup_of_evenOrder (W := slotQubits t i) hS (E.slotLab_injective t i)
  refine nodup_fst_append (nodup_fst_append hpre hslot (fun l => E.zone (E.slot i) l = 0)
    ?_ ?_) hpost (fun l => E.zone (E.slot i) l ≤ 1) ?_ ?_
  · intro x hx
    obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, h, hq⟩ := fst_idleStep hx
    rw [hq]
    simp [zone, cellD, List.mem_range.1 hJ]
  · intro x hx
    obtain ⟨y, hy⟩ := fst_mem_slotProg hx
    rw [hy]
    rcases y with ⟨a, j⟩ | ⟨q, j⟩
    · simp [zone, slotLab, cellA]
    · have := j.isLt
      simp only [zone, slotLab, cellD]
      split_ifs <;> first | omega | simp
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨J, hJ, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨q, h, hq⟩ := fst_idleStep hx
      rw [hq]
      simp [zone, cellD, List.mem_range.1 hJ]
    · obtain ⟨y, hy⟩ := fst_mem_slotProg hx
      rw [hy]
      rcases y with ⟨a, j⟩ | ⟨q, j⟩
      · simp [zone, slotLab, cellA]
      · simp only [zone, slotLab, cellD]
        split_ifs <;> omega
  · intro x hx
    obtain ⟨J, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨q, h, hq⟩ := fst_idleStep hx
    rw [hq]
    simp only [zone, cellD]
    split_ifs <;> omega

omit [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_extSeg (t : Fin T) : ((E.extSeg t).map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · rcases fst_extBlk hx with ⟨q, J, -, hq⟩ | ⟨a, j, hq⟩ <;> rw [hq] <;> rfl
    · simp at hx
  · exact nodup_fst_ite fun _ => E.nodup_extBlk t i

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The labels of a round are distinct.** -/
theorem nodup_roundProg (t : Fin T) : ((E.roundProg t).map Prod.fst).Nodup := by
  have hk3 : ∀ x ∈ E.extSeg t, E.labKind x.1 = 3 := by
    intro x hx
    obtain ⟨i, -, ⟨q, J, hJ, hq⟩ | ⟨a, j, hq⟩⟩ := fst_extSeg hx <;> rw [hq]
    · simp [labKind, cellD, hJ.ne]
    · rfl
  have hk2 : ∀ x ∈ E.cnotSeg t, E.labKind x.1 = 2 ∧ (∃ k, E.CnotAt t k) ∧
      ∃ i : Fin B, E.labIdx x.1 = i ∧ E.InCnot t i := by
    intro x hx
    obtain ⟨k, q, hk, hq⟩ := fst_cnotSeg hx
    rw [hq]
    exact ⟨by simp [labKind, cellD, gateJ], ⟨k, hk⟩, _, rfl, k, hk, Or.inl rfl⟩
  have hkl : ∀ x ∈ E.linkSeg t, E.labKind x.1 = 2 ∧ (∀ k, ¬ E.CnotAt t k) ∧
      ∃ i : Fin B, E.labIdx x.1 = i ∧ E.InLink t i := by
    intro x hx
    obtain ⟨k, e, q, hk, hq⟩ := fst_linkSeg hx
    rw [hq]
    exact ⟨by simp [labKind, cellD, gateJ], fun k' hk' => E.not_linkAt_of_cnotAt hk' hk,
      _, rfl, k, e, hk, Or.inl rfl⟩
  have hk0 : ∀ x ∈ E.readSeg t, E.labKind x.1 = 0 := by
    intro x hx
    obtain ⟨i, q, -, hq⟩ := fst_readSeg hx
    rw [hq]
    rfl
  have hk1 : ∀ x ∈ E.injSeg t, E.labKind x.1 = 1 := by
    intro x hx
    obtain ⟨c, -, ⟨o, ho⟩ | ⟨pr, ho⟩ | ⟨o, ho⟩⟩ := fst_injSeg hx <;> rw [ho] <;> rfl
  have hk01 : ∀ x ∈ E.readSeg t ++ E.injSeg t, E.labKind x.1 ≤ 1 := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hk0 x hx]
      omega
    · rw [hk1 x hx]
  refine nodup_fst_append (nodup_fst_append (nodup_fst_append (nodup_fst_append
    (nodup_fst_append (E.nodup_readSeg t) (E.nodup_injSeg t) (fun l => E.labKind l = 0) hk0 ?_)
    (E.nodup_cnotSeg t) (fun l => E.labKind l ≤ 1) hk01 ?_)
    (E.nodup_linkSeg t) (fun l => E.labKind l ≤ 1 ∨ ∃ k, E.CnotAt t k) ?_ ?_)
    (E.nodup_gwaitSeg t)
    (fun l => E.labKind l ≤ 1 ∨ ∃ i : Fin B, E.labIdx l = i ∧ (E.InCnot t i ∨ E.InLink t i))
    ?_ ?_) (E.nodup_extSeg t) (fun l => E.labKind l ≤ 2) ?_ ?_
  · intro x hx
    rw [hk1 x hx]
    omega
  · intro x hx
    rw [(hk2 x hx).1]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl (hk01 x hx)
    · exact Or.inr (hk2 x hx).2.1
  · intro x hx
    rintro (h | ⟨k, hk⟩)
    · rw [(hkl x hx).1] at h
      omega
    · exact (hkl x hx).2.1 k hk
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (hk01 x hx)
      · obtain ⟨i, hi, h⟩ := (hk2 x hx).2.2
        exact Or.inr ⟨i, hi, Or.inl h⟩
    · obtain ⟨i, hi, h⟩ := (hkl x hx).2.2
      exact Or.inr ⟨i, hi, Or.inr h⟩
  · intro x hx
    obtain ⟨i, q, -, hi, hi', hq⟩ := fst_gwaitSeg hx
    rw [hq]
    rintro (h | ⟨i', hi'', h' | h'⟩)
    · simp [labKind, cellD, gateJ] at h
    · exact hi (Fin.ext hi'' ▸ h')
    · exact hi' (Fin.ext hi'' ▸ h')
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact (hk01 x hx).trans (by omega)
        · rw [(hk2 x hx).1]
      · rw [(hkl x hx).1]
    · obtain ⟨i, q, -, -, -, hq⟩ := fst_gwaitSeg hx
      rw [hq]
      simp [labKind, cellD, gateJ]
  · intro x hx
    rw [hk3 x hx]
    omega

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_initSeg : (E.initSeg.map Prod.fst).Nodup := by
  rw [initSeg, map_fst_prepProg]
  exact nodup_map_toList fun a b h => by simpa [l0] using h

omit [Fintype CX] [Fintype CZ] [DecidableEq CX] [DecidableEq CZ] in
theorem nodup_finalSeg : (E.finalSeg.map Prod.fst).Nodup := by
  refine nodup_fst_flatMap (List.nodup_finRange B) _ Fin.val_injective E.labIdx ?_ fun i => ?_
  · intro i x hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      rfl
    · simp at hx
  · refine nodup_fst_ite fun _ => ?_
    rw [map_fst_measProg]
    exact nodup_map_toList fun a b h => by simpa [lR] using h

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The labels of the program are distinct.** -/
theorem nodup_prog : (E.prog.map Prod.fst).Nodup := by
  have hR : ((E.roundsUpTo T).map Prod.fst).Nodup := by
    refine nodup_fst_flatMap List.nodup_range _ (key := id) Function.injective_id E.labRound
      (fun t x hx => ?_) fun t => ?_
    · split_ifs at hx with h
      · exact (mem_roundProg hx).1
      · simp at hx
    · split_ifs with h
      · exact E.nodup_roundProg _
      · simp
  have hRp : ∀ x ∈ E.roundsUpTo T, E.labPart x.1 = 1 := by
    intro x hx
    obtain ⟨t, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx with h
    · exact (mem_roundProg hx).2
    · simp at hx
  refine nodup_fst_append (nodup_fst_append E.nodup_initSeg hR (fun l => E.labPart l = 0)
    ?_ ?_) E.nodup_finalSeg (fun l => E.labPart l ≤ 1) ?_ ?_
  · intro x hx
    obtain ⟨iq, -, hq⟩ := fst_mem_of_mem_map hx
    rw [hq]
    rfl
  · intro x hx
    rw [hRp x hx]
    omega
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨iq, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      simp [labPart, l0]
    · rw [hRp x hx]
  · intro x hx
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    split_ifs at hx
    · obtain ⟨q, -, hq⟩ := fst_mem_of_mem_map hx
      rw [hq]
      simp [labPart, lR]
    · simp at hx

/-! #### Preparation before use -/

omit [DecidableEq CX] [DecidableEq CZ] in
/-- Once the data qubits are prepared, every `CNOT` and measurement of a round acts on prepared
qubits (the ancillas being prepared in their slot). -/
theorem prepFirst_roundProg {S : Set (Qubit B T Q CX CZ)} (hS : ∀ iq, Sum.inl iq ∈ S)
    (t : Fin T) : PrepFirst S (E.roundProg t) := by
  have hI : ∀ i J, PrepFirst S (E.idleStep t i J) := fun i J => by
    unfold idleStep
    split_ifs
    · exact prepFirst_waitProg _ _ _ _
    · trivial
  unfold roundProg
  refine prepFirst_append' (prepFirst_append' (prepFirst_append' (prepFirst_append'
    (prepFirst_append' ?_ ?_) ?_) ?_) ?_) ?_
  · exact prepFirst_append' (PrepFirst.flatMap fun i _ => prepFirst_ite fun _ =>
      prepFirst_waitProg _ _ _ _) (PrepFirst.flatMap fun i _ => prepFirst_ite fun _ =>
      prepFirst_measProg _ _ fun q _ => hS _)
  · exact PrepFirst.flatMap fun c _ => prepFirst_ite fun _ =>
      prepFirst_append' (prepFirst_encProg _ _ _ _ _) (prepFirst_waitProg _ _ _ _)
  · exact PrepFirst.flatMap fun k _ => prepFirst_ite fun _ =>
      prepFirst_cnotProg _ _ _ _ fun q _ => ⟨hS _, hS _⟩
  · refine PrepFirst.flatMap fun k _ => PrepFirst.flatMap fun e _ => ?_
    split_ifs
    · exact prepFirst_cnotProg _ _ _ _ fun q _ => ⟨hS _, hS _⟩
    · trivial
  · exact PrepFirst.flatMap fun i _ => prepFirst_ite fun _ => prepFirst_waitProg _ _ _ _
  · exact PrepFirst.flatMap fun i _ => prepFirst_ite fun _ => prepFirst_append'
      (prepFirst_append' (PrepFirst.flatMap fun J _ => hI i J)
        (prepFirst_slotProg_of_evenOrder E.evenOrder fun q => hS _))
      (PrepFirst.flatMap fun J _ => hI i _)

omit [DecidableEq CX] [DecidableEq CZ] in
/-- **The program prepares every qubit before a `CNOT` or a measurement acts on it.** -/
theorem prepFirst_prog : PrepFirst (∅ : Set (Qubit B T Q CX CZ)) E.prog := by
  have hP : ∀ iq, (Sum.inl iq : Qubit B T Q CX CZ) ∈ prepSet E.initSeg := fun iq =>
    mem_prepped_prepProg _ _ (mem_toList.2 (mem_univ iq))
  refine PrepFirst.append (PrepFirst.append (prepFirst_prepProg _ _ _ _) ?_) ?_
  · refine PrepFirst.flatMap fun t _ => ?_
    split_ifs
    · exact E.prepFirst_roundProg (fun iq => Or.inr (hP iq)) _
    · trivial
  · refine PrepFirst.flatMap fun i _ => prepFirst_ite fun _ =>
      prepFirst_measProg _ _ fun q _ => Or.inr ?_
    obtain ⟨l, hl⟩ := hP (i, q)
    exact ⟨l, List.mem_append_left _ hl⟩

end Spec

/-! ### The circuit -/

theorem prepFirst_pmap {R L : Type} {p : L → Prop} {S : Set R} (l : List (L × Op R))
    (H : ∀ y ∈ l, p y.1) (hl : PrepFirst S l) :
    PrepFirst S (l.pmap (fun y (h : p y.1) => ((⟨y.1, h⟩ : Subtype p), y.2)) H) := by
  induction l generalizing S with
  | nil => trivial
  | cons y l ih =>
    obtain ⟨lb, op⟩ := y
    rw [List.pmap_cons]
    cases op with
    | prep q => exact ih _ hl
    | cnot a b h => exact ⟨hl.1, hl.2.1, ih _ hl.2.2⟩
    | meas q => exact ⟨hl.1, ih _ hl.2⟩
    | wait q => exact ih _ hl

namespace Spec

variable {B T Nt Ni : ℕ} {Q CX CZ : Type} [Fintype Q] [DecidableEq Q] [Fintype CX]
  [DecidableEq CX] [Fintype CZ] [DecidableEq CZ] (E : Spec B T Nt Ni Q CX CZ)

/-- **The labels of the circuit**: the labels occurring in the program. -/
noncomputable def labs : Finset E.Lab :=
  (E.prog.map Prod.fst).toFinset

theorem mem_labs {y : E.Lab × Op (Qubit B T Q CX CZ)} (hy : y ∈ E.prog) : y.1 ∈ E.labs :=
  List.mem_toFinset.2 (List.mem_map_of_mem hy)

/-- The program on the labels of the circuit. -/
noncomputable def circProg : List (E.labs × Op (Qubit B T Q CX CZ)) :=
  E.prog.pmap (fun y (h : y.1 ∈ E.labs) => ((⟨y.1, h⟩ : E.labs), y.2)) fun _ => E.mem_labs

/-- **The physical circuit of the run `E`** (Gottesman `arXiv:1310.2984v3`, Sections 5–7), with
the classical read-out `rdo` of the record on all labels (the cells of labels that are not in the
program read `false`): the CSS circuit (`CSSTower.Circuit`) on the data qubits and ancillas, with
the program `Spec.prog` and the bases `Spec.basis`. -/
noncomputable def circ {Out : Type} (rdo : (E.Lab → Bool) → Out) : CSSTower.Circuit Out where
  Q := Qubit B T Q CX CZ
  L := E.labs
  prog := E.circProg
  nodup := by
    refine List.Nodup.of_map Subtype.val ?_
    rw [List.map_map]
    convert E.nodup_prog using 1
    simp [circProg, List.map_pmap]
  complete l := by
    obtain ⟨y, hy, hyl⟩ := List.mem_map.mp (List.mem_toFinset.mp l.property)
    refine List.mem_map.mpr ⟨(l, y.2), List.mem_pmap.mpr ⟨y, hy, ?_⟩, rfl⟩
    congr 1
    exact Subtype.ext hyl
  basis l := E.basis l.val
  readout r := rdo (CSSLine.ext r)

variable {Out : Type} (rdo : (E.Lab → Bool) → Out)

/-- **The frame of the physical circuit**: the record is the ideal record plus the record of the
faults alone. -/
theorem record_circ_add (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool) :
    (E.circ rdo).record F ω = (E.circ rdo).record 0 ω + (E.circ rdo).record F 0 :=
  (E.circ rdo).record_add F ω

/-- **The X picture of the circuit is the run of the program on all labels**, with the faults
and the tape extended by `0` to the labels outside the program. -/
theorem relS_xRun_circ (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool) :
    CSSLine.RelS ((E.circ rdo).xRun F ω)
      (run E.basis E.prog (CSSLine.ext fun l => (F l).1) (CSSLine.ext ω) 0) := by
  have h := CSSLine.relS_run_pmap (fun l : E.labs => E.basis l.val) (fun l => (F l).1) ω E.prog
    (fun _ => E.mem_labs) (s := 0) (s₀ := 0) ⟨rfl, fun _ => rfl⟩
  have e : run (CSSLine.ext fun l : E.labs => E.basis l.val) E.prog
      (CSSLine.ext fun l => (F l).1) (CSSLine.ext ω) 0 =
      run E.basis E.prog (CSSLine.ext fun l => (F l).1) (CSSLine.ext ω) 0 :=
    run_congr (fun x hx => ⟨by simp [CSSLine.ext, E.mem_labs hx], rfl, rfl⟩) 0
  rw [e] at h
  exact h

/-- **The Z picture of the circuit is the run of the program on all labels**, with the opposite
bases. -/
theorem relS_zRun_circ (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool) :
    CSSLine.RelS ((E.circ rdo).zRun F ω)
      (run (fun l => !E.basis l) E.prog (CSSLine.ext fun l => (F l).2) (CSSLine.ext ω) 0) := by
  have h := CSSLine.relS_run_pmap (fun l : E.labs => !E.basis l.val) (fun l => (F l).2) ω E.prog
    (fun _ => E.mem_labs) (s := 0) (s₀ := 0) ⟨rfl, fun _ => rfl⟩
  have e : run (CSSLine.ext fun l : E.labs => !E.basis l.val) E.prog
      (CSSLine.ext fun l => (F l).2) (CSSLine.ext ω) 0 =
      run (fun l => !E.basis l) E.prog (CSSLine.ext fun l => (F l).2) (CSSLine.ext ω) 0 :=
    run_congr (fun x hx => ⟨by simp [CSSLine.ext, E.mem_labs hx], rfl, rfl⟩) 0
  rw [e] at h
  exact h

theorem xRun_circ_r (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool)
    (l : (E.circ rdo).L) : ((E.circ rdo).xRun F ω).r l =
      (run E.basis E.prog (CSSLine.ext fun l => (F l).1) (CSSLine.ext ω) 0).r l.val :=
  (E.relS_xRun_circ rdo F ω).2 l

theorem zRun_circ_r (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool)
    (l : (E.circ rdo).L) : ((E.circ rdo).zRun F ω).r l =
      (run (fun l => !E.basis l) E.prog (CSSLine.ext fun l => (F l).2) (CSSLine.ext ω) 0).r
        l.val :=
  (E.relS_zRun_circ rdo F ω).2 l

/-- **The record of the circuit read on all labels**: the `X` measurements from the Z picture
and the `Z` measurements from the X picture of the program on all labels. -/
theorem record_circ (F : (E.circ rdo).L → Fault) (ω : (E.circ rdo).L → Bool)
    (l : (E.circ rdo).L) : (E.circ rdo).record F ω l =
      if E.basis l.val then
        (run (fun l => !E.basis l) E.prog (CSSLine.ext fun l => (F l).2) (CSSLine.ext ω) 0).r l.val
      else (run E.basis E.prog (CSSLine.ext fun l => (F l).1) (CSSLine.ext ω) 0).r l.val := by
  unfold Circuit.record
  rw [E.xRun_circ_r, E.zRun_circ_r]
  rfl

end Spec

end SingleShotBlocks.Phys
