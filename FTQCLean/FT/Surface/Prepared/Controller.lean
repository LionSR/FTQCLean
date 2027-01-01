/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Work
import FTQCLean.FT.Surface.Prepared.Operation

/-!
# Adaptive agreement with prepared resets and a prepared work patch

A nonempty register uses the separate zero supply of the first
register port. The factory's companion supplies have different
addresses. With no instruction the controller has already stopped,
so it uses only the input norm and no work state is consumed.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Initialization (Square)
open Relay (Packet)
open Bell (EndDraw Live Frame)

variable {m n k s : ℕ} {R Y : Type} [DecidableEq Y] {D : R → EndDraw m} {a : Frame n m}


theorem controller (P : Controller n s Y k) (u : Fin k → Fin s → Line m)
    (v : Fin k → Fin s → Relay.Row m)
    (p : Fin k → Fin s → Packet m)
    (safe : ∀ i j, Valid D (u i j) (v i j)) (ok : ∀ i j, Packet.Good D (p i j))
    (ha : Live D a) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (y : Y) :
    P.eval (fun i j => actual (u i j) (p i j)) (a.op *ᵥ ψ) y = P.ideal ψ y := by
  induction P generalizing ψ a with
  | output z => simp [Controller.eval, Controller.ideal, Frame.mass_op]
  | step c act next ih =>
    rw [Controller.ideal, Controller.eval, Controller.eval]
    refine agrees (safe 0 c) (ok 0 c) act ha ?_ ?_ ?_ enc
    · exact fun b e φ => (next b).eval_smul _ e φ y
    · exact fun b e φ => (next b).ideal_smul e φ y
    · intro b hb z φ hφ
      exact ih z (fun i => u i.succ) (fun i => v i.succ) (fun i => p i.succ)
        (fun i => safe i.succ) (fun i => ok i.succ) hb hφ

noncomputable def work (u : Fin k → Line m) : Square m :=
  if h : 0 < k then (u ⟨0, h⟩).extra (.inr (.inr false))
  else ⟨Initialization.Patch.product false _, Initialization.Patch.start false _⟩

theorem with_work (P : Controller (n + 1) 1 Y k) (u : Fin k → Line m)
    (v : Fin k → Relay.Row m) (p : Fin k → Packet m)
    (safe : ∀ i, Valid D (u i) (v i)) (ok : ∀ i, Packet.Good D (p i))
    (ψ : Logical.State n) (y : Y) :
    P.eval (fun i _ => actual (u i) (p i)) (Setup.startWith (work u) ψ) y =
      P.ideal (encode m ψ) y := by
  cases k with
  | zero =>
    cases P with
    | output z =>
      simp only [Controller.eval, Controller.ideal, Setup.mass_startWith, encode_mass]
  | succ k =>
    have h : Supplied D (work u) .zero := (safe 0).extra (.inr (.inr false))
    obtain ⟨a, ha, c, hc, e⟩ := Setup.work h ψ
    rw [e, Controller.eval_smul, hc, one_mul]
    exact controller P (fun i _ => u i) (fun i _ => v i) (fun i _ => p i)
      (fun i _ => safe i) (fun i _ => ok i) ha (encode_mem m ψ) y

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
