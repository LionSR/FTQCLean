/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Terminal

/-!
# A single register with two input strobes

One noisy round presents Z and X readouts in that order.
Each phase can read only its current spatial word, the static
index and the previous state. The register is initialized anew
for a new recovery block. There is no stored list of reports.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

structure Cycle (Z X S : Type) where
  start : S
  early : ℕ → S → Word Z → S
  late : ℕ → S → Word X → S

namespace Cycle

variable {Z X S : Type} {N : ℕ} (C : Cycle Z X S)

def step (i : ℕ) (s : S) (w : Word Z × Word X) := C.late i (C.early i s w.1) w.2

def run (o : Fin N → Word Z × Word X) : ℕ → S
  | 0 => C.start
  | i + 1 => if h : i < N then C.step i (run o i) (o ⟨i, h⟩) else run o i

def finish (o : Fin N → Word Z × Word X) := C.run o N

theorem before {o v : Fin N → Word Z × Word X} {i : ℕ}
    (h : ∀ j : Fin N, j.val < i → o j = v j) : C.run o i = C.run v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, run, ih (fun j hj => h j (by omega))]
    split
    · rw [h _ (by simp)]
    rfl

theorem between {o v : Fin N → Word Z × Word X} (i : Fin N)
    (h : ∀ j : Fin N, j.val < i.val → o j = v j) (z : (o i).1 = (v i).1) :
    C.early i.val (C.run o i.val) (o i).1 = C.early i.val (C.run v i.val) (v i).1 := by
  rw [C.before h, z]

variable {L M O R V W : Type} [Fintype X] [Fintype Z] [Fintype O] [Fintype R]
    [Fintype V] [Fintype W] {T : ℕ}
    {D : DistProblem (Fin (T + 2) × Z) O V} {E : DistProblem (Fin (T + 2) × X) R W}
    (A : Port D L) (B : Port E M) (a : Word Z → Word Z) (b : Word X → Word X)

noncomputable def two : Cycle Z X (State A × State B) where
  start := ((0, emptyBook _ _ _), (0, emptyBook _ _ _))
  early i s z := (A.push a i s.1 z, s.2)
  late i s x := (s.1, B.push b i s.2 x)

theorem outputs (o : Fin (T + 1) → Word Z × Word X) :
    (two A B a b).finish o =
      (A.ready a (fun i => (o i).1), B.ready b (fun i => (o i).2)) := by
  unfold finish Port.ready
  suffices h : ∀ i ≤ T + 1, (two A B a b).run o i =
      (A.prefixState a (fun j => (o j).1) i, B.prefixState b (fun j => (o j).2) i) from
    h _ le_rfl
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    change i < T + 1 at hi
    rw [run, dite_eq_left hi, ih (by omega), Port.prefixState, Port.prefixState]
    simp only [sample, hi, ↓reduceDIte]
    rfl

end Cycle

end SurfaceComputation.Frontier
