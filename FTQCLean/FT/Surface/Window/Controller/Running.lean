/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Trials
import FTQCLean.FT.Surface.Window.Controller.Causality
import FTQCLean.FT.Surface.Window.Controller.Model

/-!
# Producing the measured stock with one bank

All jobs use the same in-place sequence of updates. Reading each
block at its correction layer recovers the stock and the product
of its private weights. The adaptive controller consumes precisely
these packets. No restriction is placed on its later decisions.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.Calendar (Wired supply signal)
open Initialization.Patch (Slots Controller)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (C : Network path L x) (ω : Ω)
    (u : (sample path (Timed.fuse L) x ω).Tape)

noncomputable def stock : Stock K r n k := fun j => (deliver path L x C ω u j).2

noncomputable def weight := ∏ j, (deliver path L x C ω u j).1

noncomputable def run (fit : Timed.Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y]
    (P : Logical.Circuit n Y k) (y : Y) :=
  ∑ w : (sample path (Timed.fuse L) x ω).Tape,
    let v := stock path L x C ω w
    weight path L x C ω w * Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v) y

structure Running : Prop where
  fixed : ∀ j, Linked (K + 2) (fun a => (Timed.Calendar.jobTime j a).val)
      (fun ψ => supply path L ψ j)
    (fun ψ => source path (Timed.fuse L) x ψ j) (C j)
  live : ∀ j : Basis.Slot K r n k, active j (Epoch.cut j)
  online : ∀ α β a b t, Past path L x C α β a b t →
    bank (controls path L x C α a) t = bank (controls path L x C β b) t
  work : ∃ c ≤ Fintype.card (Location K r n k) * allowance (K + 2),
    ∀ ψ w, trials path L x C ψ w = c
  packets : ∀ ψ w, stock path L x C ψ w = (sample path (Timed.fuse L) x ψ).value w
  weights : ∀ ψ w, weight path L x C ψ w = (sample path (Timed.fuse L) x ψ).weight w
  output : ∀ (fit : Timed.Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y]
    (P : Logical.Circuit n Y k) ψ, run path L x C ψ fit hk P = physical path L x fit hk P ψ

theorem running : ∃ C, Running path L x C := by
  choose D h using at_slot path L x
  have v (ψ w) : stock path L x D ψ w = (sample path (Timed.fuse L) x ψ).value w := by
    funext j
    exact congrArg Prod.snd (delivered path L x D ψ w j (h j))
  have p (ψ w) : weight path L x D ψ w = (sample path (Timed.fuse L) x ψ).weight w :=
    prod_congr rfl fun j _ => congrArg Prod.fst (delivered path L x D ψ w j (h j))
  refine ⟨D, h, on_time, causal path L x D, measured path L x D h, v, p, ?_⟩
  intro fit hk Y _ P ψ
  funext y
  unfold run physical Draw.expect
  simp only [p, v]

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
