/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Optimal

/-!
# Eliminating the unknown first outcome

A fixed physical draw need not determine the first reported word.
Adding an admissible constant to all reports preserves every
relative score and every outgoing endpoint. The final frame
transforms by the required gauge on the relevant observables.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

variable {P Q : Type} [Fintype P] [Fintype Q] {T : ℕ}
    (A : Checks P Q) (known : Bool) (r q : Trace Q T)

theorem invariant {v : Word Q} (k : known = true → v = 0) (h : ∀ i, r i = q i + v)
    (i : Fin (T + 1)) :
    let s := run A known r i
    let t := run A known q i
    s.carry = t.carry ∧ s.scores = t.scores := by
  induction i using Fin.induction with
  | zero =>
    have e : r 0 + offset known (r 0) = q 0 + offset known (q 0) := by
      cases known with
      | true => simp [h, k rfl]
      | false => simp [offset, F2.vec_add_self]
    simp only [run_zero, boot, openCost, e, and_self]
  | succ i ih =>
    have e : corrected (run A known r i.castSucc) (r i.succ) =
        corrected (run A known q i.castSucc) (q i.succ) := by
      rw [corrected, corrected, (fits A known r i.castSucc).1, (fits A known q i.castSucc).1,
        ih.1, h, h, add_add_add_comm (q i.succ), F2.vec_add_self, add_zero]
    simp only [run_succ, step, emit, localCost, e, ih.2, and_self]

theorem gauge_shift {v : Word Q} (k : known = true → v = 0) (h : ∀ i, r i = q i + v) :
    A.state known (output A known r + A.gauge known v) = A.state known (output A known q) := by
  cases known with
  | true =>
    have eq : r = q := funext fun i => by rw [h, k rfl, add_zero]
    simp [eq, Checks.gauge]
  | false =>
    let i := Fin.last T
    have e := (invariant A false r q k h i).1
    have a := (fits A false r i).2.trans (fits A false r i).1
    have b := (fits A false q i).2.trans (fits A false q i).1
    rw [h, e] at a
    simp only [Checks.state, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Checks.lineAt, output,
      Checks.gauge, Bool.false_eq_true, ↓reduceIte, Matrix.mulVec_add, A.onto,
      Prod.mk.injEq, and_true]
    change A.H *ᵥ (run A false r i).frame + v = A.H *ᵥ (run A false q i).frame
    apply add_right_cancel (b := (run A false q i).carry)
    rw [add_right_comm, a, b, add_assoc, F2.vec_add_self, add_zero]

theorem causal (i : Fin (T + 1)) (h : ∀ j ≤ i, r j = q j) :
    run A known r i = run A known q i := by
  induction i using Fin.induction with
  | zero => rw [run_zero, run_zero, h 0 le_rfl]
  | succ i ih =>
    rw [run_succ, run_succ, h _ le_rfl,
      ih (fun j hj => h j (hj.trans Fin.castSucc_lt_succ.le))]

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
