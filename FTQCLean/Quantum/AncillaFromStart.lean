/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Ancillas that are there from the start

A computation gets a new ancilla in the state `φ t` just before its step `t`. The same computation
can have all ancillas from the start, as one product state. The steps are linear maps, one for each
step, so for measurements the statement is about one record of outcomes.

This is general quantum information and can move to QICLean later.

## Main statements

* `AncillaFromStart.runAll_eq`: the two computations have the same state of the main register after
  every number of steps.
-/

open Finset

namespace AncillaFromStart

variable {M : Type*} {n : ℕ} {A : Fin n → Type*} [∀ t, DecidableEq (A t)]

/-- The step `K` on the main register and the ancilla register `t`, in a computation that has all
ancillas from the start. It leaves the register `t` in the basis state `o t`. -/
def onAncilla (o : ∀ t, A t) (t : Fin n) (K : ((M × A t) → ℂ) →ₗ[ℂ] (M → ℂ))
    (Ψ : M × (∀ t, A t) → ℂ) : M × (∀ t, A t) → ℂ :=
  fun x => if x.2 t = o t then K (fun y => Ψ (y.1, Function.update x.2 t y.2)) x.1 else 0

/-- The computation that gets the ancilla `φ t` just before its step `K t`. -/
def runInsert (K : ∀ t, ((M × A t) → ℂ) →ₗ[ℂ] (M → ℂ)) (φ : ∀ t, A t → ℂ) (ψ : M → ℂ) :
    ℕ → M → ℂ
  | 0 => ψ
  | m + 1 => if h : m < n then K ⟨m, h⟩ fun y => runInsert K φ ψ m y.1 * φ ⟨m, h⟩ y.2
      else runInsert K φ ψ m

/-- The computation that has all ancillas from the start. -/
def runAll (o : ∀ t, A t) (K : ∀ t, ((M × A t) → ℂ) →ₗ[ℂ] (M → ℂ)) (Ψ : M × (∀ t, A t) → ℂ) :
    ℕ → M × (∀ t, A t) → ℂ
  | 0 => Ψ
  | m + 1 => if h : m < n then onAncilla o ⟨m, h⟩ (K ⟨m, h⟩) (runAll o K Ψ m) else runAll o K Ψ m

/-- **Ancillas can be there from the start.** After `m` steps the main register is in the same state
as if every ancilla came just before its step, the used ancillas are in the states `o t`, and the
others are unchanged. -/
theorem runAll_eq (o : ∀ t, A t) (K : ∀ t, ((M × A t) → ℂ) →ₗ[ℂ] (M → ℂ)) (φ : ∀ t, A t → ℂ)
    (ψ : M → ℂ) (m : ℕ) :
    runAll o K (fun x => ψ x.1 * ∏ t, φ t (x.2 t)) m =
      fun x => runInsert K φ ψ m x.1 *
        ∏ t, if t.val < m then (if x.2 t = o t then 1 else 0) else φ t (x.2 t) := by
  induction m with
  | zero => simp [runAll, runInsert]
  | succ m ih =>
    rw [runAll, runInsert]
    split_ifs with h
    · rw [ih]
      funext x
      set t : Fin n := ⟨m, h⟩
      set c : ℂ := ∏ s ∈ univ.erase t,
        if s.val < m then (if x.2 s = o s then 1 else 0) else φ s (x.2 s) with hc
      have h1 : ∀ y : M × A t, (runInsert K φ ψ m y.1 * ∏ s, if s.val < m then
          (if Function.update x.2 t y.2 s = o s then (1 : ℂ) else 0)
            else φ s (Function.update x.2 t y.2 s)) =
          c * (runInsert K φ ψ m y.1 * φ t y.2) := fun y => by
        rw [← mul_prod_erase univ _ (mem_univ t), ite_eq_right (lt_irrefl m), Function.update_self]
        have h2 : ∏ s ∈ univ.erase t, (if s.val < m then
            (if Function.update x.2 t y.2 s = o s then (1 : ℂ) else 0)
              else φ s (Function.update x.2 t y.2 s)) = c :=
          prod_congr rfl fun s hs => by rw [Function.update_of_ne (ne_of_mem_erase hs)]
        rw [h2]
        ring
      have h3 : ∏ s, (if s.val < m + 1 then (if x.2 s = o s then (1 : ℂ) else 0)
          else φ s (x.2 s)) = (if x.2 t = o t then 1 else 0) * c := by
        rw [← mul_prod_erase univ _ (mem_univ t), ite_eq_left (Nat.lt_succ_self m)]
        refine congrArg _ (prod_congr rfl fun s hs => ?_)
        have h4 : s.val ≠ m := fun h => ne_of_mem_erase hs (Fin.ext h)
        exact if_congr (by omega) rfl rfl
      simp only [onAncilla, h1, h3]
      have h5 := congrFun (K t |>.map_smul c fun y => runInsert K φ ψ m y.1 * φ t y.2) x.1
      split_ifs
      · refine h5.trans ?_
        simp [mul_comm]
      · simp
    · rw [ih]
      funext x
      refine congrArg _ (prod_congr rfl fun s _ => ?_)
      exact if_congr (by omega) rfl rfl

end AncillaFromStart
