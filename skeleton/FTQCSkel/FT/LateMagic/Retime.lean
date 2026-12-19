/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.UnivTower
import FTQCLean.FT.Tower.CoherentInputGram

/-!
# Circuits with feed-forward listed along a schedule

A circuit with feed-forward (`MTower.FCircuit`) lists its locations in a program order and ranks
its decisions by `rk`. To let a magic state enter when it is needed, the same locations are
listed along a schedule `t` (Gottesman, Definition 10.1: a circuit is a set of locations with
time steps; Theorem 15.5, p. 309): two locations on a common qubit keep their order, and the
flags of a location depend on the record of strictly earlier steps only.

* `LateMagic.resort`: a Clifford circuit with its program sorted by the time steps (stably).
* `LateMagic.Sched`: a schedule of a circuit with feed-forward.
* `LateMagic.retime`: the circuit with feed-forward listed along a schedule, ranked by it. Its
  qubits, locations, flags and readout are those of the circuit.
* `LateMagic.krausOf_resort`, `LateMagic.qrecord_resort`: no branch operator and no record
  changes; hence `LateMagic.adaptLaw_retime`.
-/

open Matrix Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam QIn

variable {Out : Type}

/-- The program sorted by the time steps, locations of one step in the order of the program. -/
def sortT {L Q : Type} (t : L → ℕ) (P : List (L × Op Q)) : List (L × Op Q) :=
  P.mergeSort fun x y => decide (t x.1 ≤ t y.1)

theorem sortT_perm {L Q : Type} (t : L → ℕ) (P : List (L × Op Q)) : (sortT t P).Perm P :=
  List.mergeSort_perm _ _

theorem sorted_sortT {L Q : Type} (t : L → ℕ) (P : List (L × Op Q)) :
    (sortT t P).Pairwise fun x y => t x.1 ≤ t y.1 := by
  have h := List.pairwise_mergeSort (le := fun x y : L × Op Q => decide (t x.1 ≤ t y.1))
    (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (fun a b => by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _) P
  exact h.imp fun h => by simpa using h

/-- **A Clifford circuit with its program sorted by the time steps.** -/
abbrev resort (C : STower.Circuit Out) (t : C.L → ℕ) : STower.Circuit Out :=
  { C with
    prog := sortT t C.prog
    nodup := ((sortT_perm t C.prog).map Prod.fst).nodup_iff.mpr C.nodup
    complete := fun l => ((sortT_perm t C.prog).map Prod.fst).mem_iff.mpr (C.complete l) }

-- SKEL unit=g15.lm_retime size=M route=pairs on a common qubit: stable sort keeps their order
/-- **The sorted program is scheduled**: two of its locations on a common qubit are at
different steps, in the order of the sorted program. -/
theorem isSched_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) : IsSched (sortT t P) t := by
  sorry

-- SKEL unit=g15.lm_retime size=L route=swap adjacent disjoint locations (as recDistI_wfill)
/-- **Sorting a scheduled program changes no branch operator.** -/
theorem krausOf_resort (C : STower.Circuit Out) (t : C.L → ℕ) (h : IsSched C.prog t)
    (F : C.L → Fault) (m : C.L → Bool) :
    (resort C t).krausOf F m = C.krausOf F m := by
  sorry

-- SKEL unit=g15.lm_retime size=S route=qrec at a label reads its own location only
/-- **Sorting a program changes no record.** -/
theorem qrecord_resort (C : STower.Circuit Out) (t : C.L → ℕ) (F : C.L → Fault)
    (m : C.L → Bool) : (resort C t).qrecord F m = C.qrecord F m := by
  sorry

/-- **Sorting a scheduled program changes no Born probability of a record.** -/
theorem recDistI_resort (C : STower.Circuit Out) (t : C.L → ℕ) (h : IsSched C.prog t)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI (resort C t) ρ F r = recDistI C ρ F r := by
  unfold recDistI
  refine sum_congr rfl fun m _ => ?_
  rw [qrecord_resort, krausOf_resort C t h]

/-- **Sorting a scheduled program changes no ideal Gram matrix of a record.** -/
theorem gE_resort (C : STower.Circuit Out) (t : C.L → ℕ) (h : IsSched C.prog t)
    (r : C.L → Bool) : gE (resort C t) r = gE C r := by
  unfold gE
  refine sum_congr rfl fun m _ => ?_
  rw [qrecord_resort, krausOf_resort C t h]

-- SKEL unit=g15.lm_retime size=M route=PrepFirstH as a property of pairs on a common qubit
/-- **Sorting a scheduled program keeps "prepared first".** -/
theorem prepFirstH_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) (had : L → Bool) (S : Set Q) (hP : PrepFirstH had S P) :
    PrepFirstH had S (sortT t P) := by
  sorry

-- SKEL unit=g15.lm_retime size=M route=a location on q before s in sortT precedes it in P
/-- **Sorting a scheduled program keeps the first location on a qubit.** -/
theorem firstOn_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) (hn : (P.map Prod.fst).Nodup) {q : Q} {s : L} (hf : FirstOn q s P) :
    FirstOn q s (sortT t P) := by
  sorry

/-- **A schedule of a circuit with feed-forward**: a time step for every location; two
locations on a common qubit are at different steps, in the order of the program; the flags of a
location depend on the record of the strictly earlier steps only. -/
structure Sched (A : FCircuit Out) where
  /-- The time step of every location. -/
  t : A.C.L → ℕ
  sched : IsSched A.C.prog t
  flags : ∀ κ κ' s, (∀ j, t j < t s → κ j = κ' j) →
    A.had κ s = A.had κ' s ∧ A.ph κ s = A.ph κ' s

/-- **The circuit with feed-forward listed along a schedule**: the same qubits, locations,
flags and readout; the program sorted by the time steps, which are the ranks. -/
abbrev retime (A : FCircuit Out) (T : Sched A) : FCircuit Out where
  C := resort A.C T.t
  had := A.had
  ph := A.ph
  rk := T.t
  causal :=
    { sorted := sorted_sortT T.t A.C.prog
      flags := T.flags }

theorem isSched_retime (A : FCircuit Out) (T : Sched A) :
    IsSched (retime A T).C.prog (retime A T).rk :=
  isSched_sortT T.sched

/-- **Listing a circuit with feed-forward along a schedule changes no ideal outcome
distribution.** -/
theorem adaptLaw_retime [DecidableEq Out] (A : FCircuit Out) (T : Sched A)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    (retime A T).adaptLaw ρ = A.adaptLaw ρ := by
  funext x
  unfold FCircuit.adaptLaw
  refine sum_congr rfl fun r _ => ?_
  congr 1
  exact recDistI_resort (reflag A.C (A.had r) (A.ph r) A.C.readout) T.t T.sched ρ 0 r

end LateMagic
