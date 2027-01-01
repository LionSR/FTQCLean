/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Consumer
import FTQCLean.FT.Surface.Timed.Pairs.Triple
import FTQCLean.FT.Surface.Timed.Factory.Play

/-!
# Online control with simultaneous physical pairs

Each branch requests exactly the next packet distribution and
executes a single simultaneous matching. Output branches discard
unused resources. Private factory tapes do not control the data
computation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet)
open Bell (MemTape RegOp)

namespace Clock

variable {n w m k K r : ℕ} {Y : Type} [DecidableEq Y]
    (size : n = (w + 1) * 2)

noncomputable def online :
    {k : ℕ} → Controller n 1 Y k → (Fin k → Bank m w) → (Fin k → Draw (Packet m)) →
      (SurfReg n m → ℂ) → Y → ℝ
  | _, .output z, _, _, ψ, y => if y = z then mass ψ else 0
  | _, .step _ a next, D, F, ψ, y =>
    (F 0).expect fun p => evalParallel size (D 0) p a
      (fun b φ => online (next b) (fun i => D i.succ) (fun i => F i.succ) φ y) ψ

theorem online_eq (P : Controller n 1 Y k) (D : Fin k → Bank m w)
    (F : Fin k → Draw (Packet m)) (h : ∀ j, (D j 0).mask = 0) :
    play size P D F = online size P D F := by
  induction P with
  | output => rfl
  | step _ a next ih =>
    funext ψ y
    rw [play, online]
    refine congrArg (F 0).expect ?_
    funext p
    rw [execute_parallel _ _ _ (h 0)]
    simp only [ih _ _ _ (fun i => h i.succ)]

theorem simultaneous_eq (P : Controller n 1 Y k) (D : Fin k → Bank m w)
    (F : Fin k → Draw (Packet m)) (h : ∀ j, (D j 0).mask = 0)
    (ψ : SurfReg n m → ℂ) (y : Y) :
    (Draw.all F).expect (fun R =>
      P.eval (fun i _ a => instrument (layer size (D i) (R i) a)) ψ y) =
      online size P D F ψ y := by
  rw [play_eq, online_eq _ _ _ _ h]

end Clock

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
