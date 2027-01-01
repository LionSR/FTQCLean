/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Transcript

/-!
# Nonanticipation of the adaptive register

The next action is fixed by earlier visible controller bits.
This comparison allows two arbitrary implementations, so none
of the private fault draws or Kraus histories need agree.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

namespace Transcript

variable {m : ℕ} {Y : Type}

noncomputable def responses :
    {k : ℕ} → (P : Controller n 1 Y k) → (D : Implementation n m k 1) →
      (record P D).Tape → List F2
  | _, .output _, _, _ => []
  | _, .step c a next, D, v =>
    (D 0 c a).bit v.1 :: responses (next ((D 0 c a).bit v.1)) (fun i => D i.succ) v.2

def Same (j : ℕ) (s t : Log n k Y) :=
  (∀ i : Fin k, i.val ≤ j → s.1 i = t.1 i) ∧ (k ≤ j → s.2 = t.2)

theorem first (s t : Log n k Y) (a : Act n) : Same 0 (prepend a s) (prepend a t) := by
  refine ⟨?_, fun e => by omega⟩
  intro i h
  obtain rfl : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
  rfl

theorem later {s t : Log n k Y} {j : ℕ} (a : Act n) (h : Same j s t) :
    Same (j + 1) (prepend a s) (prepend a t) := by
  refine ⟨?_, fun e => h.2 (Nat.le_of_succ_le_succ e)⟩
  intro i hi
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [prepend, Fin.cons_succ]
    exact h.1 i (Nat.le_of_succ_le_succ hi)

def Online (m : ℕ) (P : Controller n 1 Y k) :=
  ∀ (D E : Implementation n m k 1) (v : (record P D).Tape) (w : (record P E).Tape)
    (j : ℕ), (responses P D v).take j = (responses P E w).take j →
      Same j ((record P D).value v) ((record P E).value w)

theorem same_child (next : F2 → Controller n 1 Y k) (ih : ∀ b, Online m (next b))
    {b d : F2} (D E : Implementation n m k 1)
    (v : (record (next b) D).Tape) (w : (record (next d) E).Tape) (j : ℕ)
    (e : b = d) (p : (responses (next b) D v).take j = (responses (next d) E w).take j) :
    Same j ((record (next b) D).value v) ((record (next d) E).value w) := by
  subst d
  exact ih b D E v w j p

theorem online (m : ℕ) (P : Controller n 1 Y k) : Online m P := by
  induction P with
  | output z =>
    intro D E v w j _
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | step c a next ih =>
    intro D E v w j h
    cases j with
    | zero => exact first _ _ a
    | succ j =>
      simp only [responses, List.take_succ_cons, List.cons.injEq] at h
      exact later a (same_child next ih (fun i => D i.succ) (fun i => E i.succ)
        v.2 w.2 j h.1 h.2)

end Transcript

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
