/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Register

/-!
# Reservation-local report controller

At an elementary clock tick only the bits arriving at that tick
are supplied to a transition. The two calls per round use offsets
10 and 20 of a 21-layer extraction cycle. Reading the final state
requires neither a flush nor a second pass.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

structure Reader (P E : Type) [Fintype P] where
  State : Type
  finite : Fintype State
  start : State
  early : Fin (Fintype.card P + 1) → Word E → State → State
  late : Fin (Fintype.card P + 1) → Word E → State → State
  value : State → Word P × Word P

attribute [instance] Reader.finite

namespace Reader

variable {P E : Type} [Fintype P] (C : Reader P E) (t : E → ℕ)

def current (v : Word E) (j : ℕ) : Word E := fun a => if t a = j then v a else 0

theorem current_eq {u v : Word E} {j : ℕ} (h : ∀ a, t a = j → u a = v a) :
    current t u j = current t v j := by
  funext a
  unfold current
  split
  · exact h _ ‹_›
  rfl

def tick (v : Word E) (i : Fin (Fintype.card P + 1)) (s : C.State) :=
  C.late i (current t v (i.val * 21 + 20)) (C.early i (current t v (i.val * 21 + 10)) s)

def run (v : Word E) (i : Fin (Fintype.card P + 1)) : C.State :=
  Fin.induction (motive := fun _ => C.State) (C.tick t v 0 C.start)
    (fun j s => C.tick t v j.succ s) i

def output (v : Word E) := C.value (C.run t v (Fin.last _))

theorem causal (i : Fin (Fintype.card P + 1)) {u v : Word E}
    (h : ∀ a, t a ≤ i.val * 21 + 20 → u a = v a) :
    C.run t u i = C.run t v i := by
  have step (j : Fin (Fintype.card P + 1)) (hj : j ≤ i) (s : C.State) :
      C.tick t u j s = C.tick t v j s := by
    have le : j.val ≤ i.val := hj
    have e (n : ℕ) (hn : n ≤ 20) :
        current t u (j.val * 21 + n) = current t v (j.val * 21 + n) :=
      current_eq _ fun a ha => h a (by omega)
    rw [tick, tick, e 10 (by decide), e 20 le_rfl]
  suffices ∀ j ≤ i, C.run t u j = C.run t v j from this i le_rfl
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hj
    simp only [run, Fin.induction_zero, step _ hj]
  | succ j ih =>
    intro hj
    have old := ih (Fin.castSucc_lt_succ.le.trans hj)
    simp only [run, Fin.induction_succ] at old ⊢
    rw [old, step _ hj]

theorem before {u v : Word E}
    (h : ∀ a, t a < (Fintype.card P + 1) * 21 → u a = v a) :
    C.output t u = C.output t v := by
  apply congrArg C.value
  apply C.causal
  intro a ha
  simp only [Fin.val_last] at ha
  exact h a (by omega)

end Reader

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
