/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Prepare

/-!
# Using the original preparation interface with a new feedback law

Only the proof places a comparison fault on an otherwise clean
pulse. Unlike the truncated fit, this construction needs no extra
bad event. Charge the comparison residual to the original
locations once, with the same physical rate.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open Bell (pa Mask)
open Memory.Extraction (Stamp)

namespace Trellis

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The comparison data is used solely to prove the last two fields.
The implementing draw has no access to it. -/
structure Supply {C : Recipe P} (D : C.Model) where
  run : {Ω : Type} → (Ω → Finset C.Event) → (Ω → C.Event → Stamp) → Ω → Draw (Block P)
  comparison : {Ω : Type} → (Ω → Finset C.Event) → (Ω → C.Event → Stamp) → Buffer.Test Ω C.Event
  sound : ∀ {Ω : Type} path M (ω : Ω),
    let a := comparison path M
    (run path M ω).Ensures (fun u => Scanned.Phase u.ket (pa (D.error a.path a.mark ω) *ᵥ D.goal))
  paid : ∀ {Ω : Type} (path : Ω → Finset C.Event) M {ρ : C.Event → ℝ} {r : ℝ},
    (∀ i, 0 ≤ ρ i) → (∀ i, ρ i ≤ physical r) → 0 ≤ r → r ≤ 1 →
      let a := comparison path M
      Charges path ρ univ (fun ω => support (D.error a.path a.mark ω)) r

noncomputable def Supply.restate {C : Recipe P} {D : C.Model} (S : Supply D)
    {v : (P → F2) → ℂ} (h : Scanned.Phase D.goal v) : Supply (D.restate h) where
  run := S.run
  comparison := S.comparison
  sound path M ω := (S.sound path M ω).mono (fun _ q => chain q (displace _ h))
  paid := S.paid

end Trellis

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)
    {Ω : Type} (path : Ω → Finset B.Location) (M : Ω → B.Location → Stamp)

noncomputable def standIn : Buffer.Test Ω B.Location :=
  let x := B.onlineError plus ∘ B.draw path M
  ⟨B.comparison ∘ x, B.label ∘ x, fun _ => False⟩

theorem standIn_charge {ρ : B.Location → ℝ} {r : ℝ}
    (pos : ∀ e, 0 ≤ ρ e) (bound : ∀ e, ρ e ≤ rate r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := B.standIn plus path M
    Charges path ρ univ (fun ω => support (B.residual plus (B.draw a.path a.mark ω))) r :=
  (B.onlineCharge plus path M pos bound hr hu).mono Subset.rfl
    (B.comparison_support plus (B.onlineError plus ∘ B.draw path M)) hr le_rfl

theorem standIn_sound (ω : Ω) :
    let a := B.standIn plus path M
    (B.onlineDraw plus (B.draw path M ω)).Ensures
      (fun u => Scanned.Phase u.ket (B.displaced plus (B.draw a.path a.mark ω))) :=
  (B.onlineDelivered plus (B.draw path M ω)).mono fun _ h =>
    chain h (B.comparison_phase plus (B.onlineError plus ∘ B.draw path M) ω)

noncomputable def onlineSupply : Trellis.Supply (B.model plus) where
  run f l ω := B.onlineDraw plus (B.draw f l ω)
  comparison := B.standIn plus
  sound := B.standIn_sound plus
  paid := by
    intro Ω f l ρ r pos bound hr hu
    exact (B.standIn_charge plus f l pos bound (by positivity)
      ((fraction hr hu).trans hu)).mono Subset.rfl (fun _ => Subset.rfl)
        (by positivity) (fraction hr hu)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
