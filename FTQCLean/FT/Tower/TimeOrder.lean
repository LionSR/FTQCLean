/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CausalFaults
import FTQCLean.FT.Tower.DistillCircuit
import FTQCLean.FT.Tower.IdleSchedule
import FTQCLean.FT.Tower.QubitBathOps

/-!
# Circuits in the order of time

The program of a circuit is a list, and locations that act at the same time stand one after another
in it. A location can also stand before one that acts earlier on other qubits. So the order of the
list is not the order in which the outcomes are known. Here the program is sorted by the time steps
of a schedule. This changes no Kraus operator, because locations with a common qubit are already
in the order of time.

## Main statements

* `MTower.skprod_byTime`: sorting by time does not change the Kraus operators.
* `MTower.sum_timed_recDistI`: the Born rule is normalized if the gates and the faults at a location
  depend on the outcomes of earlier time steps.
-/

open Matrix Finset
open scoped ComplexOrder

namespace MTower

open CSSTower HTower STower ATower DistillCircuit QCoh

section Order

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- **The Kraus operator of a location acts only on its qubits**, also with a fault. -/
theorem isLocalMat_skraus_fault (β h p d : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    IsLocalMat (opSupp op) (skraus β h p d op f m) := by
  rw [skraus_eq_pmat_mul]
  refine (isLocalMat_pmat (mem_supF.2 fun q hq => ?_) (mem_supF.2 fun q hq => ?_)).mul
    (isLocalMat_skraus β h p d op m)
  · cases op <;> simp_all [opSupp, faultX]
  · cases op <;> simp_all [opSupp, faultZ]

/-- **In the order of time on every qubit**: a location stands before a later one, or they have no
common qubit. -/
def TimeSorted (τ : L → ℕ) (P : List (L × Op Q)) : Prop :=
  P.Pairwise fun x y => τ x.1 ≤ τ y.1 ∨ Disjoint (opSupp x.2) (opSupp y.2)

/-- The program in the order of time. -/
def byTime (τ : L → ℕ) (P : List (L × Op Q)) : List (L × Op Q) :=
  P.insertionSort fun x y => τ x.1 ≤ τ y.1

variable (β had ph dg : L → Bool) (F : L → Fault)

theorem skprod_orderedInsert (τ : L → ℕ) (m : L → Bool) (x : L × Op Q) :
    ∀ P : List (L × Op Q), (∀ y ∈ P, τ x.1 ≤ τ y.1 ∨ Disjoint (opSupp x.2) (opSupp y.2)) →
      skprod β had ph dg F (P.orderedInsert (fun x y => τ x.1 ≤ τ y.1) x) m =
        skprod β had ph dg F (x :: P) m
  | [], _ => rfl
  | y :: P, h => by
    by_cases hxy : τ x.1 ≤ τ y.1
    · rw [List.orderedInsert_cons_of_le (fun x y : L × Op Q => τ x.1 ≤ τ y.1) _ hxy]
    · have h1 := (h y List.mem_cons_self).resolve_left hxy
      rw [List.orderedInsert_of_not_le (fun x y : L × Op Q => τ x.1 ≤ τ y.1) _ hxy, skprod_cons,
        skprod_orderedInsert τ m x P fun z hz => h z (List.mem_cons_of_mem _ hz), skprod_cons,
        skprod_cons, skprod_cons, Matrix.mul_assoc, Matrix.mul_assoc]
      exact congrArg (_ * ·) ((isLocalMat_skraus_fault _ _ _ _ _ _ _).commute
        (isLocalMat_skraus_fault _ _ _ _ _ _ _) h1)

/-- **Sorting by time does not change the Kraus operators.** -/
theorem skprod_byTime {τ : L → ℕ} (m : L → Bool) :
    ∀ {P : List (L × Op Q)}, TimeSorted τ P →
      skprod β had ph dg F (byTime τ P) m = skprod β had ph dg F P m
  | [], _ => rfl
  | x :: P, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    refine (skprod_orderedInsert β had ph dg F τ m x _ fun y hy =>
      h1 y ((List.perm_insertionSort _ P).mem_iff.1 hy)).trans ?_
    rw [skprod_cons, skprod_cons]
    exact congrArg (· * _) (skprod_byTime m h2)

omit [Fintype Q] [DecidableEq Q] in
/-- The record does not depend on the order of the locations. -/
theorem qrec_perm [DecidableEq L] {P P' : List (L × Op Q)} (h : P.Perm P')
    (hP : (P.map Prod.fst).Nodup) (m : L → Bool) : qrec β F P m = qrec β F P' m := by
  refine h.foldl_eq' (fun x hx y hy z => ?_) _
  by_cases hxy : x.1 = y.1
  · rw [List.inj_on_of_nodup_map hP hx hy hxy]
  · obtain ⟨l, op⟩ := x
    obtain ⟨l', op'⟩ := y
    cases op <;> cases op' <;> simp only [qupd]
    exact Function.update_comm hxy _ _ _

omit [Fintype Q] in
/-- A program whose gaps are bounded is in the order of time on every qubit. -/
theorem _root_.STower.Gaps.timeSorted {w : ℕ} {τ : L → ℕ} {P : List (L × Op Q)}
    (h : Gaps w τ P) : TimeSorted τ P := by
  have h1 : ∀ z, P.Pairwise fun x y => z ∈ x.2.supp → z ∈ y.2.supp → τ x.1 < τ y.1 := fun z => by
    have h2 := ((h z).imp (S := (· < ·)) fun _ _ h => h.1).pairwise
    rw [times, List.pairwise_map, List.pairwise_filter] at h2
    exact h2.imp fun h hx hy => h (by simpa using hx) (by simpa using hy)
  refine (List.pairwise_iff_forall_sublist.2 fun {x y} hxy => ?_)
  by_cases hd : Disjoint (opSupp x.2) (opSupp y.2)
  · exact Or.inr hd
  · obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 hd
    have hs : ∀ op : Op Q, z ∈ opSupp op → z ∈ op.supp := fun op => by
      cases op <;> simp [opSupp, Op.supp]
    exact Or.inl (List.pairwise_iff_forall_sublist.1 (h1 z) hxy (hs _ hz) (hs _ hz')).le

end Order

section Born

variable {Out : Type} (C : STower.Circuit Out)

/-- The circuit with its program in the order of time. -/
def timeOrder (τ : C.L → ℕ) : STower.Circuit Out :=
  { C with
    prog := byTime τ C.prog
    nodup := ((List.perm_insertionSort _ C.prog).map _).nodup_iff.2 C.nodup
    complete := fun l => ((List.perm_insertionSort _ C.prog).map _).mem_iff.2 (C.complete l) }

theorem recDistI_timeOrder {τ : C.L → ℕ} (hP : TimeSorted τ C.prog)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (F : C.L → Fault) (r : C.L → Bool) :
    recDistI (timeOrder C τ) ρ F r = recDistI C ρ F r := by
  refine sum_congr rfl fun m _ => ?_
  have h1 : (timeOrder C τ).qrecord F m = C.qrecord F m :=
    (qrec_perm C.basis F (List.perm_insertionSort _ C.prog).symm C.nodup m).symm
  have h2 : (timeOrder C τ).krausOf F m = C.krausOf F m :=
    skprod_byTime C.basis C.had C.ph C.dg F m hP
  exact congrArg₂ (fun (a : C.L → Bool) (K : Matrix (C.Q → F2) (C.Q → F2) ℂ) =>
    if a = r then (trace (K * ρ * Kᴴ)).re else 0) h1 h2

/-- **The Born rule with gates and faults that depend on earlier time steps**: the gate and the
fault at a location are functions of the outcomes of the locations with a smaller time step. Then
the Born probabilities of the records, each computed with the gates and the faults chosen on that
record, sum to the trace of the input. -/
theorem sum_timed_recDistI {Out' : Type} {τ : C.L → ℕ} (hP : TimeSorted τ C.prog)
    {had ph : (C.L → Bool) → C.L → Bool} {E : (C.L → Bool) → C.L → Fault}
    (hf : ∀ r r' s, (∀ j, τ j < τ s → r j = r' j) → had r s = had r' s ∧ ph r s = ph r' s)
    (hE : CausalE τ E) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) (ro : (C.L → Bool) → Out') :
    ∑ r, recDistI (reflag C (had r) (ph r) ro) ρ (E r) r = (trace ρ).re := by
  refine Eq.trans ?_ (sum_causal_recDistI (timeOrder C τ) had ph (rk := τ) ⟨?_, hf⟩ hE ρ ro)
  · exact sum_congr rfl fun r _ =>
      (recDistI_timeOrder (reflag C (had r) (ph r) ro) (τ := τ) hP ρ (E r) r).symm
  · exact List.pairwise_insertionSort (fun x y : C.L × Op C.Q => τ x.1 ≤ τ y.1) C.prog

end Born

end MTower
