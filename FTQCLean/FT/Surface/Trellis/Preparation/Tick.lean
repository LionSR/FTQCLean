/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Dual

/-!
# Single-layer execution of a preparation reader

The only state transition in a layer sees that layer's
readout mask. This refinement of the paired scan makes it
possible to multiplex jobs on the elementary calendar.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

namespace Trellis

namespace Reader

variable {P E : Type} [Fintype P] (C : Reader P E) (t : E → ℕ) (v : Word E)

def react (j : ℕ) (s : C.State) :=
  let y := current t v j
  if h : j / 21 < Fintype.card P + 1 then
    let i : Fin (Fintype.card P + 1) := ⟨j / 21, h⟩
    if j % 21 = 10 then C.early i y s
    else if j % 21 = 20 then C.late i y s
    else s
  else s

def elapsed : ℕ → C.State
  | 0 => C.start
  | j + 1 => C.react t v j (elapsed j)

theorem present {u z : Word E} {j : ℕ} (h : ∀ a, t a = j → u a = z a) :
    C.react t u j = C.react t z j := by
  funext s
  simp only [react, current_eq t h]

theorem wait_eq {i a b : ℕ} (hab : a ≤ b) (h : b ≤ 21)
    (silent : ∀ j, a ≤ j → j < b → j ≠ 10 ∧ j ≠ 20) :
    C.elapsed t v (i * 21 + b) = C.elapsed t v (i * 21 + a) := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases e : a = b + 1
    · rw [e]
    have q := silent b (by omega) (by omega)
    have r : (i * 21 + b) % 21 = b := by omega
    rw [← Nat.add_assoc, elapsed, ih (by omega) (by omega)
      (fun j l r => silent j l (by omega))]
    simp [react, r, q.1, q.2]

theorem round (i : Fin (Fintype.card P + 1)) :
    C.elapsed t v ((i.val + 1) * 21) = C.tick t v i (C.elapsed t v (i.val * 21)) := by
  have a := C.wait_eq t v (i := i.val) (show 0 ≤ 10 by decide) (by decide)
    (fun _ _ _ => by omega)
  have b := C.wait_eq t v (i := i.val) (show 11 ≤ 20 by decide) (by decide)
    (fun _ _ _ => by omega)
  have e (n : ℕ) (hn : n < 21) : (i.val * 21 + n) / 21 = i.val := by omega
  have r (n : ℕ) (hn : n < 21) : (i.val * 21 + n) % 21 = n := by omega
  rw [Nat.succ_mul, show i.val * 21 + 21 = (i.val * 21 + 20) + 1 by omega, elapsed, b,
    show i.val * 21 + 11 = (i.val * 21 + 10) + 1 by omega, elapsed, a]
  simp [react, tick, i.is_le, e 10 (by decide), e 20 (by decide),
    r 10 (by decide), r 20 (by decide)]

theorem row (i : Fin (Fintype.card P + 1)) :
    C.elapsed t v ((i.val + 1) * 21) = C.run t v i := by
  induction i using Fin.induction with
  | zero =>
    rw [round]
    rfl
  | succ i ih =>
    rw [round]
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ, ih]
    simp only [run, Fin.induction_succ]

theorem done :
    C.value (C.elapsed t v ((Fintype.card P + 1) * 21)) = C.output t v :=
  congrArg C.value (C.row t v (Fin.last _))

end Reader

end Trellis

end LatticeSurgery.Seam.Parallel.Initialization
