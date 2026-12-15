/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSUnfold
import FTQCLean.FT.Tower.SchedOrder

/-!
# Reordering a CSS program

A CSS program (`CSSTower.run`) is read sequentially, one location after the other. Gottesman
(`arXiv:1310.2984v3`, l.95) lets a circuit proceed in time steps, the locations of one time step
acting in parallel. This file shows that reading the locations of a program in another order,
such as the order of their time steps, does not change the run, as long as only locations on
disjoint qubits change their relative order.

## Main statements

* `CSSTower.step_comm_of_disjoint`: two locations with distinct labels on disjoint qubits
  commute, measurements included.
* `CSSTower.run_eq_of_perm`: a permutation of a program with distinct labels has the same run when
  every pair of locations it lists in the opposite order is on disjoint qubits.
* `CSSTower.run_insertionSort_eq`: sorting a program by a time function that does not decrease
  along the program on locations sharing a qubit does not change the run.
-/

open CSSLine

open scoped List

namespace List

/-- In a list without duplicates, no pair of entries occurs as a sublist in both orders. -/
theorem Nodup.not_pair_sublist_swap {α : Type*} {l : List α} (hl : l.Nodup) {x y : α}
    (hxy : [x, y] <+ l) : ¬ [y, x] <+ l := by
  induction l with
  | nil => exact fun h => by simpa using h.length_le
  | cons a t ih =>
    have hat : a ∉ t := (nodup_cons.1 hl).1
    intro hyx
    cases hxy with
    | cons _ hxy =>
      cases hyx with
      | cons _ hyx => exact ih (nodup_cons.1 hl).2 hxy hyx
      | cons_cons _ hyx => exact hat (singleton_sublist.1 (((sublist_cons_self _ _).trans hxy)))
    | cons_cons _ hxy =>
      cases hyx with
      | cons _ hyx => exact hat (singleton_sublist.1 ((sublist_cons_self _ _).trans hyx))
      | cons_cons _ hyx => exact hat (singleton_sublist.1 hxy)

end List

namespace CSSTower

variable {R L : Type} [DecidableEq R] [DecidableEq L]

/-- The record of one label after a location depends only on the bits of the qubits of the
location and on the previous record of that label. -/
theorem step_r_apply_local (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) {s t : PSt R L}
    (hv : ∀ q ∈ op.supp, s.v q = t.v q) (hr : s.r l = t.r l) :
    (step b l op f w s).r l = (step b l op f w t).r l := by
  cases op <;> cases b <;> simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hv <;> simp [step, hv, hr]

/-- **Two locations with distinct labels on disjoint qubits commute**, measurements included:
each one reads and writes only the bits of its own qubits and the record of its own label. -/
theorem step_comm_of_disjoint (b b' : Bool) {l l' : L} (hl : l ≠ l') {op op' : Op R}
    (hd : op.supp.Disjoint op'.supp) (f f' : PF) (w w' : Bool) (s : PSt R L) :
    step b l op f w (step b' l' op' f' w' s) = step b' l' op' f' w' (step b l op f w s) := by
  have hA : ∀ q ∈ op.supp, (step b' l' op' f' w' s).v q = s.v q := fun q hq =>
    step_v_of_notMem _ _ _ _ _ _ (List.disjoint_left.1 hd hq)
  have hA' : ∀ q ∈ op'.supp, (step b l op f w s).v q = s.v q := fun q hq =>
    step_v_of_notMem _ _ _ _ _ _ (List.disjoint_right.1 hd hq)
  ext z
  · by_cases hz : z ∈ op.supp
    · rw [step_v_local b l op f w hA z hz,
        step_v_of_notMem _ _ _ _ _ _ (List.disjoint_left.1 hd hz)]
    · rw [step_v_of_notMem _ _ _ _ _ _ hz]
      by_cases hz' : z ∈ op'.supp
      · rw [step_v_local b' l' op' f' w' hA' z hz']
      · rw [step_v_of_notMem _ _ _ _ _ _ hz', step_v_of_notMem _ _ _ _ _ _ hz',
          step_v_of_notMem _ _ _ _ _ _ hz]
  · by_cases hzl : z = l
    · subst hzl
      rw [step_r_apply_local b z op f w hA (step_r_of_ne _ _ _ _ _ _ hl),
        step_r_of_ne _ _ _ _ _ _ hl]
    · by_cases hzl' : z = l'
      · subst hzl'
        rw [step_r_of_ne _ _ _ _ _ _ hzl, step_r_apply_local b' z op' f' w' hA'
          (step_r_of_ne _ _ _ _ _ _ hzl)]
      · rw [step_r_of_ne _ _ _ _ _ _ hzl, step_r_of_ne _ _ _ _ _ _ hzl',
          step_r_of_ne _ _ _ _ _ _ hzl', step_r_of_ne _ _ _ _ _ _ hzl]

/-- **A reordered program has the same run**: if `P'` is a permutation of the program `P`, whose
labels are distinct, and every pair of locations that `P'` lists in the opposite order of `P` is
on disjoint qubits, then `P` and `P'` have the same run, for all bases, faults, tapes and initial
states. -/
theorem run_eq_of_perm (β : L → Bool) (F : L → PF) (ω : L → Bool) {P P' : List (L × Op R)}
    (hp : P.Perm P') (hnd : (P.map Prod.fst).Nodup)
    (h : ∀ x y, [x, y] <+ P → [y, x] <+ P' → x.2.supp.Disjoint y.2.supp) (s : PSt R L) :
    run β P F ω s = run β P' F ω s := by
  refine List.Perm.foldl_eq_of_inversions hp (fun x y hxy hyx z => ?_) s
  have hne : x.1 ≠ y.1 := by
    simpa using hnd.sublist (hxy.map Prod.fst)
  exact (step_comm_of_disjoint _ _ hne.symm (h x y hxy hyx).symm _ _ _ _ z)

/-- **Sorting a program by time does not change its run**: if the time `τ` of the labels does
not decrease along the program `P`, whose labels are distinct, on every pair of locations
sharing a qubit, then the program sorted by time (ties in the order of `P`) has the same run as
`P`, for all bases, faults, tapes and initial states. -/
theorem run_insertionSort_eq (β : L → Bool) (F : L → PF) (ω : L → Bool) (τ : L → ℕ)
    {P : List (L × Op R)} (hnd : (P.map Prod.fst).Nodup)
    (hτ : P.Pairwise fun x y => ¬ x.2.supp.Disjoint y.2.supp → τ x.1 ≤ τ y.1) (s : PSt R L) :
    run β (P.insertionSort fun x y => τ x.1 ≤ τ y.1) F ω s = run β P F ω s := by
  have hS := List.perm_insertionSort (fun x y : L × Op R => τ x.1 ≤ τ y.1) P
  have hSnd := hS.nodup_iff.2 hnd.of_map
  refine (run_eq_of_perm β F ω hS.symm hnd (fun x y hxy hyx => ?_) s).symm
  by_contra hd
  exact hSnd.not_pair_sublist_swap
    (List.pair_sublist_insertionSort (List.pairwise_iff_forall_sublist.1 hτ hxy hd) hxy) hyx

end CSSTower
