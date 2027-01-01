/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Transcript

/-!
# Forgetting the instruction record

The sum uses the unnormalized terminal vector of each tape. A
continuation receives the actual instrument bit, including on
faulty branches. Marginalizing gives exactly controller evaluation.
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

variable [DecidableEq Y]

noncomputable def probability (R : Run n m (Log n k Y)) (ψ : SurfReg n m → ℂ) (y : Y) :=
  ∑ v, if y = (R.value v).2 then mass (R.run ψ v) else 0

theorem label_prob (R : Run n m (Log n k Y)) (a : Act n) (ψ : SurfReg n m → ℂ) (y : Y) :
    probability (label a R) ψ y = probability R ψ y := rfl

theorem split (I : Instrument n m) (N : F2 → Run n m (Log n k Y))
    (ψ : SurfReg n m → ℂ) (y : Y) :
    probability ((liftInstrument I).bind N) ψ y =
      I.eval (fun b φ => probability (N b) φ y) ψ := by
  unfold probability Instrument.eval
  change (∑ v : Σ t : I.Record, (N (I.bit t)).Tape,
    if y = ((N (I.bit v.1)).value v.2).2 then
      mass (((N (I.bit v.1)).op v.2 * I.op v.1) *ᵥ ψ) else 0) = _
  rw [Fintype.sum_sigma]
  simp only [Process.run, Matrix.mulVec_mulVec]

theorem marginal (P : Controller n 1 Y k) (D : Implementation n m k 1)
    (ψ : SurfReg n m → ℂ) (y : Y) :
    probability (record P D) ψ y = P.eval D ψ y := by
  induction P generalizing ψ with
  | output z =>
    change (∑ _ : Unit, if y = z then mass ((1 : Matrix _ _ ℂ) *ᵥ ψ) else 0) =
      if y = z then mass ψ else 0
    simp
  | step c a next ih =>
    rw [record, split, Controller.eval]
    simp only [label_prob, ih]

theorem law (P : Controller n 1 Y k) (D : Implementation n m k 1)
    (ψ : SurfReg n m → ℂ) (unit : mass ψ = 1) (y : Y) :
    let R := record P D
    ((R.draw ψ unit R.value).expect fun x => if y = x.2 then 1 else 0) = P.eval D ψ y := by
  intro R
  rw [← marginal]
  change (∑ v, mass (R.run ψ v) * if y = (R.value v).2 then 1 else 0) = probability R ψ y
  simp [probability, mul_ite]

end Transcript

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
