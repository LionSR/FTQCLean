/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Resources.Marginal

/-!
# One joint private history of initialization, factories and data

The tape carries the stock draw, all root tapes, and the measured
register branch. Its ordinary output marginal agrees with the
online controller, even when a component of the draw is faulty.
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

namespace RunLog

open Sweep.Latency (selectSite)
open Transcript (Log)

theorem chain {A B : Type} (F : Draw A) (G : A → Draw B) (g : B → ℝ) :
    (F.bind G).expect g = F.expect fun x => (G x).expect g := by
  unfold Draw.expect
  change (∑ r : Σ i : F.Tape, (G (F.value i)).Tape,
    (F.weight r.1 * (G (F.value r.1)).weight r.2) * g ((G (F.value r.1)).value r.2)) = _
  rw [Fintype.sum_sigma]
  simp only [Finset.mul_sum, mul_assoc]

/-- The layout proof consumes the actual stock draw, including its
private tape. A different source can choose other classical feedback
without changing register, factory or wire routing. -/
class Supply (A : ℕ → Type) where
  draw : ∀ {Ω : Type} {K r n k : ℕ}, (Ω → Finset (Location K r n k)) →
    FaultLabels Ω K r n k → A n → Ω → Draw (Stock K r n k)
  pad : ∀ {n}, A n → A (Pad.width n)

noncomputable instance : Supply Logical.Bits where
  draw path L x := Basis.sample path L x
  pad {n} := (Pad.choose n).bits

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : A n) (fit : Fits n) (hk : 0 < k) (P : Logical.Circuit n Y k) (ω : Ω)

noncomputable def data (v : Stock K r n k) (R : Relay.Roots K k) : Draw (Log (n + 1) (8 * k) Y) :=
  let T := Transcript.record (P.compile selectSite) (program path (fuse L) fit ω v R)
  T.draw (Basis.input hk v) (Basis.input_mass hk v) T.value

noncomputable def sample : Draw (Log (n + 1) (8 * k) Y) :=
  (Supply.draw path (fuse L) x ω).bind fun v =>
    (roots path (fuse L) ω v).bind (data path L fit hk P ω v)

variable [DecidableEq Y]

theorem average (v : Stock K r n k) (y : Y) :
    ((roots path (fuse L) ω v).bind (data path L fit hk P ω v)).expect
      (fun a => if y = a.2 then 1 else 0) =
      Clock.controllerRun path L fit P ω v (Basis.input hk v) y := by
  rw [chain, ← Clock.all_steps]
  refine congrArg (roots path (fuse L) ω v).expect ?_
  funext R
  exact Transcript.law (P.compile selectSite) (program path (fuse L) fit ω v R)
    (Basis.input hk v) (Basis.input_mass hk v) y

noncomputable def observe (y : Y) :=
  (Supply.draw path (fuse L) x ω).expect fun v =>
    Clock.controllerRun path L fit P ω v (Basis.input hk v) y

theorem marginal (y : Y) :
    (sample path L x fit hk P ω).expect (fun a => if y = a.2 then 1 else 0) =
      observe path L x fit hk P ω y := by
  rw [sample, chain, observe]
  exact congrArg (Supply.draw path (fuse L) x ω).expect (funext fun v => average _ _ _ _ _ _ v y)

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
