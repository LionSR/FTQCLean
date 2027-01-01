/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Forward

/-!
# Path costs and attainment

This is a witness construction for the proof. The transition uses
only the relative scores. The witnessing path can differ from the
actual sequence of committed increments.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}

abbrev Trace (P : Type) (T : ℕ) := Fin (T + 1) → Word P

def jump (known : Bool) (u : Trace P T) (i : Fin (T + 1)) : Word P :=
  Fin.cases (motive := fun _ => Word P) (if known then u 0 else 0)
    (fun t => u t.succ + u t.castSucc) i

variable (A : Checks P Q) (known : Bool) (r : Trace Q T)

def discrepancy (u : Trace P T) (i : Fin (T + 1)) :=
  raw known r i + A.H *ᵥ u i

def bill (u : Trace P T) (i : Fin (T + 1)) :=
  hammingNorm (jump known u i) + hammingNorm (discrepancy A known r u i)

def prefixCost (u : Trace P T) (i : Fin (T + 1)) :=
  ∑ j ∈ univ.filter (· ≤ i), bill A known r u j

theorem cost_zero (u : Trace P T) :
    prefixCost A known r u 0 = openCost A.H known (r 0) (u 0) := by
  cases known <;> simp [prefixCost, Finset.filter_eq', bill, jump, discrepancy,
    openCost, start, raw]

theorem cost_succ (u : Trace P T) (i : Fin T) :
    prefixCost A known r u i.succ =
      prefixCost A known r u i.castSucc + hammingNorm (u i.succ + u i.castSucc) +
        hammingNorm (discrepancy A known r u i.succ) := by
  have e : univ.filter (· ≤ i.succ) = insert i.succ (univ.filter (· ≤ i.castSucc)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff,
      Fin.val_succ, Fin.val_castSucc]
    omega
  rw [prefixCost, e, sum_insert (by simp), add_comm, prefixCost, bill, ← add_assoc]
  simp only [jump, Fin.cases_succ]

theorem cost_last (u : Trace P T) :
    prefixCost A known r u (Fin.last T) = ∑ i, bill A known r u i := by
  simp [prefixCost, Fin.le_last]

theorem cost_agree {u v : Trace P T} (i : Fin (T + 1))
    (h : ∀ j ≤ i, u j = v j) :
    prefixCost A known r u i = prefixCost A known r v i := by
  refine sum_congr rfl ?_
  intro j hj
  have le := (mem_filter.mp hj).2
  have e : jump known u j = jump known v j := by
    cases j using Fin.cases with
    | zero => simp [jump, h 0 le]
    | succ j =>
      simp only [jump, Fin.cases_succ, h _ le, h j.castSucc (Fin.castSucc_lt_succ.le.trans le)]
  rw [bill, bill, e, discrepancy, discrepancy, h j le]

theorem lower (u : Trace P T) (i : Fin (T + 1)) :
    reference A known r i (u i) ≤ prefixCost A known r u i := by
  induction i using Fin.induction with
  | zero => simp only [cost_zero, reference, Fin.induction_zero, le_refl]
  | succ i ih =>
    rw [cost_succ, reference, Fin.induction_succ]
    exact (extend_le _ _ _ _ (u i.castSucc)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right ih _) _)

theorem attained (i : Fin (T + 1)) (x : Word P) :
    ∃ u : Trace P T, u i = x ∧ prefixCost A known r u i = reference A known r i x := by
  induction i using Fin.induction generalizing x with
  | zero =>
    refine ⟨fun _ => x, rfl, ?_⟩
    simp only [cost_zero, reference, Fin.induction_zero]
  | succ i ih =>
    obtain ⟨z, hz⟩ := extend_eq A.H (reference A known r i.castSucc) (raw known r i.succ) x
    obtain ⟨u, hu, eq⟩ := ih z
    let v := Function.update u i.succ x
    have h : ∀ j ≤ i.castSucc, v j = u j := fun j hj =>
      Function.update_of_ne (ne_of_lt (hj.trans_lt Fin.castSucc_lt_succ)) x u
    have vx : v i.succ = x := Function.update_self _ _ _
    refine ⟨v, vx, ?_⟩
    rw [cost_succ, cost_agree A known r _ h, eq, discrepancy, vx, h _ le_rfl, hu]
    simp only [reference, Fin.induction_succ] at hz ⊢
    exact hz.symm

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
