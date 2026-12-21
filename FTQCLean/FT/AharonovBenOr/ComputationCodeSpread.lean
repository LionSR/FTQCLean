/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.JointReplayLedger
import FTQCLean.FT.AharonovBenOr.ReductionTagging
import FTQCLean.FT.AharonovBenOr.ReductionPatches

/-!
# Block deviations and single added faults in Definitions 15–17

The unchanged marginal includes an untouched reference register.
The comparison uses an occupied path on the actual timed procedure.
For the quantified adversarial reading, the channel choices may
depend on the entire path on each side of the comparison.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X Y Z : Ports}

open scoped ComplexOrder

namespace ComputationCode

variable {R : Ports}

/-- Marginal on the complement of s, retaining the reference. -/
def outside (s : Finset A) (ρ : Act Q (side A R) (side A R))
    (x y : GoodPart Q s × Wire R Q) : ℂ :=
  ∑ d : BadPart Q s,
    ρ ((split A R Q).symm ((apart Q s).symm (d, x.1), x.2))
      ((split A R Q).symm ((apart Q s).symm (d, y.1), y.2))

def Deviation (part : A → J) (n : J → ℕ)
    (ρ σ : Act Q (side A R) (side A R)) : Prop := by
  classical
  exact ∃ s : Finset A, (∀ j, (s.filter (fun a => part a = j)).card ≤ n j) ∧
    outside s ρ = outside s σ

def schedule (u : Script G A B) (ht : u.Timed) :
    Rows G (Fin u.events.length) A B :=
  (Script.place u le_rfl).timeline ((Script.place_timed u le_rfl).mpr ht)

theorem schedule_once (u : Script G A B) (ht : u.Timed) :
    (schedule u ht).net.events.Nodup :=
  (Net.timeline_spec _ _).events.nodup_iff.mp (Script.place_once _ _)

def withReference (D : Device Q A B) (ρ : Act Q (side A R) (side A R)) :
    Act Q (side B R) (side B R) :=
  (tensorDevice D (KrausFamily.single (1 : Act Q R R))).map ρ

def Spread (q ℓ : ℕ) (p : A → J) (s : B → O)
    (E : Act Q A X) (u : Script G A B) :=
  ∃ ht : u.Timed,
    let z := schedule u ht
    ∀ (R : Ports) (ρ : Act Q (side X R) (side X R)), ρ.PosSemidef → ρ.trace = 1 →
    ∀ (σ : Act Q (side A R) (side A R)), σ.PosSemidef → σ.trace = 1 →
    let base := withReference (KrausFamily.single E) ρ
    ∀ f : ℕ, Deviation p (fun _ => f) σ base →
    ∀ (F : Finset z.net.Live) (j : z.net.Live), j ∉ F → (f + F.card) * ℓ ≤ q - ℓ →
    ∀ (d : z.Fault F) (e : z.Fault (insert j F)) (bounds : O → ℕ),
    let goal := withReference u.ideal base
    Deviation s bounds (withReference (z.operate (z.flags F) d) σ) goal →
      Deviation s (fun b => bounds b + ℓ)
        (withReference (z.operate (z.flags (insert j F)) e) σ) goal

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
