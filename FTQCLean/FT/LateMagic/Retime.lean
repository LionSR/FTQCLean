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

/-- Sorting a program with a first entry `x` inserts `x` after entries of strictly earlier
steps only, the other entries being sorted as without `x`. -/
theorem sortT_cons {L Q : Type} (t : L → ℕ) (x : L × Op Q) (P : List (L × Op Q)) :
    ∃ A B, sortT t (x :: P) = A ++ x :: B ∧ sortT t P = A ++ B ∧ ∀ y ∈ A, t y.1 < t x.1 := by
  obtain ⟨A, B, h1, h2, h3⟩ :=
    List.mergeSort_cons (le := fun x y : L × Op Q => decide (t x.1 ≤ t y.1))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hab.trans hbc)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total _ _) x P
  exact ⟨A, B, h1, h2, fun y hy => by simpa using h3 y hy⟩

/-- **A Clifford circuit with its program sorted by the time steps.** -/
abbrev resort (C : STower.Circuit Out) (t : C.L → ℕ) : STower.Circuit Out :=
  { C with
    prog := sortT t C.prog
    nodup := ((sortT_perm t C.prog).map Prod.fst).nodup_iff.mpr C.nodup
    complete := fun l => ((sortT_perm t C.prog).map Prod.fst).mem_iff.mpr (C.complete l) }

/-- **The sorted program is scheduled**: two of its locations on a common qubit are at
different steps, in the order of the sorted program. -/
theorem isSched_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) : IsSched (sortT t P) t := by
  have h1 : (sortT t P).Pairwise
      fun x y => ¬ Disjoint (opSupp x.2) (opSupp y.2) → t x.1 ≠ t y.1 :=
    ((sortT_perm t P).pairwise_iff fun hxy hd => (hxy fun h => hd h.symm).symm).mpr
      (h.imp fun hxy hd => (hxy hd).ne)
  exact (h1.and (sorted_sortT t P)).imp fun hxy hd => lt_of_le_of_ne hxy.2 (hxy.1 hd)

/-- **Sorting a scheduled program does not change the Kraus operators of its branches.** -/
theorem skprod_sortT {L Q : Type} [Fintype Q] [DecidableEq Q] (β had ph dg : L → Bool)
    (F : L → Fault) (t : L → ℕ) : ∀ {P : List (L × Op Q)}, IsSched P t → ∀ m : L → Bool,
      skprod β had ph dg F (sortT t P) m = skprod β had ph dg F P m
  | [], _, _ => by simp [sortT]
  | x :: P, hτ, m => by
    rw [IsSched, List.pairwise_cons] at hτ
    obtain ⟨A, B, h1, h2, hA⟩ := sortT_cons t x P
    have ih := skprod_sortT β had ph dg F t hτ.2 m
    rw [h1, skprod_move]
    · rw [h2] at ih
      simp only [skprod_eq_prod] at ih ⊢
      simp only [List.map_cons, List.reverse_cons, List.prod_append, ih]
    · intro y hy
      by_contra hd
      have := hτ.1 y ((sortT_perm t P).subset (h2 ▸ List.mem_append_left B hy)) hd
      have := hA y hy
      omega

/-- **Sorting a scheduled program changes no branch operator.** -/
theorem krausOf_resort (C : STower.Circuit Out) (t : C.L → ℕ) (h : IsSched C.prog t)
    (F : C.L → Fault) (m : C.L → Bool) :
    (resort C t).krausOf F m = C.krausOf F m :=
  skprod_sortT C.basis C.had C.ph C.dg F t h m

/-- **Sorting a program changes no record.** -/
theorem qrecord_resort (C : STower.Circuit Out) (t : C.L → ℕ) (F : C.L → Fault)
    (m : C.L → Bool) : (resort C t).qrecord F m = C.qrecord F m :=
  qrec_perm C.basis F (sortT_perm t C.prog) (resort C t).nodup m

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

/-- **Sorting a scheduled program keeps "prepared first".** -/
theorem prepFirstH_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) (had : L → Bool) (S : Set Q) (hP : PrepFirstH had S P) :
    PrepFirstH had S (sortT t P) := by
  rw [prepFirstH_iff] at hP ⊢
  intro A' x B' hx q hq
  obtain ⟨A, B, rfl⟩ := List.append_of_mem
    ((sortT_perm t P).subset (hx ▸ List.mem_append_right A' List.mem_cons_self))
  rcases hP A x B rfl q hq with hS | ⟨z, hz, hzq⟩
  · exact Or.inl hS
  · refine Or.inr ⟨z, ?_, hzq⟩
    have hzx : t z.1 < t x.1 := (List.pairwise_append.mp h).2.2 z hz x List.mem_cons_self
      (Finset.not_disjoint_iff.mpr ⟨q, by simp [hzq, opSupp], mem_opSupp_of_needs hq⟩)
    have hzS : z ∈ A' ++ x :: B' :=
      hx ▸ (sortT_perm t _).symm.subset (List.mem_append_left _ hz)
    have hs := sorted_sortT t (A ++ x :: B)
    rw [hx, List.pairwise_append, List.pairwise_cons] at hs
    rcases List.mem_append.mp hzS with h' | h'
    · exact h'
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact absurd hzx (lt_irrefl _)
      · exact absurd (hs.2.1.1 z h') (not_le.mpr hzx)

/-- **Sorting a scheduled program keeps the first location on a qubit.** -/
theorem firstOn_sortT {L Q : Type} [DecidableEq Q] {t : L → ℕ} {P : List (L × Op Q)}
    (h : IsSched P t) (hn : (P.map Prod.fst).Nodup) {q : Q} {s : L} (hf : FirstOn q s P) :
    FirstOn q s (sortT t P) := by
  obtain ⟨P1, P2, rfl, h1⟩ := hf
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ((sortT_perm t _).symm.subset
    (List.mem_append_right P1 (List.mem_cons_self (a := (s, .wait q)))))
  refine ⟨A, B, hAB, fun x hx hq => ?_⟩
  have hn' := ((sortT_perm t _).map Prod.fst).nodup_iff.mpr hn
  have hs := sorted_sortT t (P1 ++ (s, .wait q) :: P2)
  rw [hAB] at hn' hs
  rw [List.map_append, List.nodup_append] at hn'
  have hxs : t x.1 ≤ t s := (List.pairwise_append.mp hs).2.2 x hx _ List.mem_cons_self
  have hxS : x ∈ sortT t (P1 ++ (s, .wait q) :: P2) := by
    rw [hAB]
    exact List.mem_append_left _ hx
  rcases List.mem_append.mp ((sortT_perm t _).subset hxS) with h' | h'
  · exact h1 x h' hq
  · rcases List.mem_cons.mp h' with rfl | h'
    · exact hn'.2.2 _ (List.mem_map_of_mem hx) _ List.mem_cons_self rfl
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp h).2.1).1 x h'
        (Finset.not_disjoint_iff.mpr ⟨q, by simp [opSupp], (mem_opSupp_iff_mem_supp _ _).mpr hq⟩)
      exact absurd hxs (not_le.mpr this)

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
