/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Schedule.LateEntry

/-!
# The parallel schedule of a circuit with feed-forward

Every location of a circuit is performed as early as its qubits and the classical controller
allow: one step after the last of the locations it has to wait for, namely the earlier locations
on a common qubit and the measurements that its gate is chosen from. The number of steps is the
depth of the circuit. This is a schedule (`LateMagic.FeedForwardSchedule`) in which locations on
different qubits are performed in parallel, and the earliest one (`LateMagic.depthTime_le`).

## Main definitions

* `LateMagic.Before`: the location `y` has to be performed before the location `s`.
* `LateMagic.depthTime`, `LateMagic.depthSched`: the parallel schedule.
* `LateMagic.wordDepthSched`: the parallel schedule of the consumer of a Clifford + `T` word.
-/

open Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam DistillTower CDist MagicRealize

section Depth

variable {Out : Type} (A : FCircuit Out)

/-- The position of a location in the program of a circuit. -/
def pos (l : A.C.L) : ℕ := (A.C.prog.map Prod.fst).idxOf l

/-- A location of smaller rank is listed earlier. -/
theorem pos_lt_of_rk_lt {j l : A.C.L} (h : A.rk j < A.rk l) : pos A j < pos A l := by
  have hs : (A.C.prog.map Prod.fst).Pairwise fun a b => A.rk a ≤ A.rk b :=
    List.pairwise_map.mpr A.causal.sorted
  have hj := List.idxOf_lt_length_of_mem (A.C.complete j)
  have hl := List.idxOf_lt_length_of_mem (A.C.complete l)
  unfold pos
  rcases lt_trichotomy ((A.C.prog.map Prod.fst).idxOf j) ((A.C.prog.map Prod.fst).idxOf l) with
    h' | h' | h'
  · exact h'
  · rw [List.idxOf_inj (A.C.complete j)] at h'
    subst h'
    exact absurd h (lt_irrefl _)
  · have := List.pairwise_iff_getElem.mp hs _ _ hl hj h'
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    omega

/-- The positions of the locations increase along the program. -/
theorem pairwise_pos : A.C.prog.Pairwise fun x y => pos A x.1 < pos A y.1 := by
  have h : (A.C.prog.map Prod.fst).Pairwise fun a b => pos A a < pos A b :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      unfold pos
      rw [A.C.nodup.idxOf_getElem, A.C.nodup.idxOf_getElem]
      exact hij
  rwa [List.pairwise_map] at h

variable (dep : A.C.L → Finset A.C.L)

/-- **The location `y` has to be performed before the location `s`**: it is earlier in the program
and has a common qubit with `s`, or the gate at `s` is chosen from its outcome (`y ∈ dep s`). -/
def Before (y s : A.C.L) : Prop :=
  pos A y < pos A s ∧ (¬ Disjoint (opSupp (opOf A.C y)) (opSupp (opOf A.C s)) ∨ y ∈ dep s)

open scoped Classical in
/-- **The earliest time step of a location**: one step after the last location that has to be
performed before it, and `0` if there is none. -/
noncomputable def depthTime (s : A.C.L) : ℕ :=
  (univ.filter fun y => Before A dep y s).attach.sup fun y => depthTime y.val + 1
termination_by pos A s
decreasing_by exact (mem_filter.mp y.property).2.1

variable {A dep}

/-- A location is performed after those that have to be performed before it. -/
theorem depthTime_lt {y s : A.C.L} (h : Before A dep y s) :
    depthTime A dep y < depthTime A dep s := by
  classical
  conv_rhs => rw [depthTime]
  exact Nat.lt_of_succ_le (le_sup (f := fun y : {y // y ∈ univ.filter fun y => Before A dep y s} =>
    depthTime A dep y.val + 1) (mem_attach _ ⟨y, mem_filter.mpr ⟨mem_univ y, h⟩⟩))

/-- In a schedule, an earlier location of the program on a common qubit is at an earlier step. -/
theorem FeedForwardSchedule.lt_of_pos_lt (S : FeedForwardSchedule A) {y s : A.C.L}
    (h : pos A y < pos A s)
    (hd : ¬ Disjoint (opSupp (opOf A.C y)) (opSupp (opOf A.C s))) : S.t y < S.t s := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (A.C.complete y)
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp (A.C.complete s)
  rw [opOf_eq' A.C hx, opOf_eq' A.C hx'] at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx'
  rcases lt_trichotomy i j with hij | hij | hij
  · exact List.pairwise_iff_getElem.mp S.sched i j hi hj hij hd
  · subst hij
    exact absurd h (lt_irrefl _)
  · exact absurd h (List.pairwise_iff_getElem.mp (pairwise_pos A) j i hj hi hij).le.not_gt

/-- **The parallel schedule is the earliest one**: no location is earlier in a schedule in which
every location follows the measurements that its gate is chosen from. -/
theorem depthTime_le (S : FeedForwardSchedule A) (h : ∀ s, ∀ j ∈ dep s, S.t j < S.t s) (s : A.C.L) :
    depthTime A dep s ≤ S.t s := by
  classical
  induction hm : pos A s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    subst hm
    rw [depthTime]
    refine Finset.sup_le fun y _ => ?_
    have hy := (mem_filter.mp y.property).2
    exact Nat.succ_le_of_lt ((ih _ hy.1 y.val rfl).trans_lt
      (hy.2.elim (S.lt_of_pos_lt hy.1) (h s y.val)))

/-- **The parallel schedule of a circuit with feed-forward**, from the outcomes `dep s` that the
gate at the location `s` is chosen from: every location as early as its qubits and the controller
allow. -/
noncomputable def depthSched (dep : A.C.L → Finset A.C.L) (hrk : ∀ s, ∀ j ∈ dep s, A.rk j < A.rk s)
    (hdep : ∀ κ κ' s, (∀ j ∈ dep s, κ j = κ' j) → A.had κ s = A.had κ' s ∧ A.ph κ s = A.ph κ' s) :
    FeedForwardSchedule A where
  t := depthTime A dep
  sched := (List.pairwise_iff_forall_sublist.mpr fun {x y} hxy hd => by
    have hx := hxy.subset (List.mem_cons_self ..)
    have hy := hxy.subset (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine depthTime_lt ⟨List.pairwise_iff_forall_sublist.mp (pairwise_pos A) hxy, Or.inl ?_⟩
    rwa [opOf_eq' A.C hx, opOf_eq' A.C hy])
  flags κ κ' s h := hdep κ κ' s fun j hj =>
    h j (depthTime_lt ⟨pos_lt_of_rk_lt A (hrk s j hj), Or.inr hj⟩)

end Depth

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The outcome that a gate of the consumer of a word is chosen from: the correction at the end of
the gadget of the gate `i` is chosen from the measurement of its ancilla. -/
def wordDep : (ccirc g).C.L → Finset (ccirc g).C.L :=
  Sum.elim (fun _ : TIdx g => ∅) (Sum.elim (fun _ : ι ⊕ CIdx g => ∅)
    (Sum.elim (fun x : Fin k × Fin 3 => if x.2 = 2 then
      {(Sum.inr (Sum.inr (Sum.inl (x.1, 1))) :
        TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)))} else ∅) fun _ : ι => ∅))

/-- **The parallel schedule of the consumer of a Clifford + `T` word**: gates on different qubits
are performed at the same time, and a gate waits only for the gates on its qubits and for the
measurement of its own ancilla. -/
noncomputable def wordDepthSched : FeedForwardSchedule (ccirc g) :=
  depthSched (wordDep g)
    (by
      rintro (r | p | ⟨i, jj⟩ | q) j hj
      · exact absurd hj (notMem_empty _)
      · exact absurd hj (notMem_empty _)
      · change j ∈ (if jj = 2 then _ else _) at hj
        split_ifs at hj with h
        · subst h
          rw [mem_singleton.mp hj]
          change rkL (ι := ι) (Sum.inl (i, 1)) + 1 + 1 < rkL (ι := ι) (Sum.inl (i, 2)) + 1 + 1
          simp [rkL]
        · exact absurd hj (notMem_empty _)
      · exact absurd hj (notMem_empty _))
    (by
      rintro κ κ' (r | p | ⟨i, jj⟩ | q) h
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · refine ⟨rfl, ?_⟩
        change (jj == 2 && (g i).ff (κ (.inr (.inr (.inl (i, 1)))))) =
          (jj == 2 && (g i).ff (κ' (.inr (.inr (.inl (i, 1))))))
        rcases eq_or_ne jj 2 with rfl | hj
        · rw [h (.inr (.inr (.inl (i, 1)))) (by
            exact mem_singleton_self _)]
        · rw [beq_false_of_ne hj, Bool.false_and, Bool.false_and]
      · exact ⟨rfl, rfl⟩)

/-- **The parallel schedule of a word is the earliest**: no location is earlier in any schedule of
the consumer in which every correction follows the measurement of its ancilla. -/
theorem wordDepthSched_le (S : FeedForwardSchedule (ccirc g))
    (h : ∀ i : Fin k, S.t (.inr (.inr (.inl (i, 1)))) < S.t (.inr (.inr (.inl (i, 2)))))
    (s : (ccirc g).C.L) : (wordDepthSched g).t s ≤ S.t s := by
  refine depthTime_le (A := ccirc g) (dep := wordDep g) S ?_ s
  rintro (r | p | ⟨i, jj⟩ | q) j hj
  · exact absurd hj (notMem_empty _)
  · exact absurd hj (notMem_empty _)
  · change j ∈ (if jj = 2 then _ else _) at hj
    split_ifs at hj with h'
    · subst h'
      rw [mem_singleton.mp hj]
      exact h i
    · exact absurd hj (notMem_empty _)
  · exact absurd hj (notMem_empty _)

end Word

end LateMagic
