/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ReplayLedger
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging
import FTQCLean.FT.AharonovBenOr.Network.Induction.Patches

/-!
# Block deviations and single added faults in Definitions 15–17

The unchanged marginal includes an untouched reference register.
The comparison uses an occupied path on the actual timed procedure.
Bounds on the old path are uniform over its channel choices.
The new path may choose arbitrary noise, including a joint channel
across the struck outputs of its augmented row.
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

/-- Growth of a uniform bound for a path of occupied locations.
A fresh fault may change the joint channel on the entire affected row. -/
def Grows {I L : Type*} (s : B → O) (ℓ : ℕ) (goal : Act Q (side B R) (side B R))
    (before : I → Act Q (side B R) (side B R))
    (after : L → Act Q (side B R) (side B R)) :=
  ∀ bounds : O → ℕ, (∀ i, Deviation s bounds (before i) goal) →
    ∀ l, Deviation s (fun b => bounds b + ℓ) (after l) goal

/-- It also suffices to retain a suitable old channel for each extension. -/
theorem Grows.of_coupling {I L : Type*} {ℓ : ℕ} {s : B → O}
    {goal : Act Q (side B R) (side B R)}
    {before : I → Act Q (side B R) (side B R)}
    {after : L → Act Q (side B R) (side B R)}
    (h : ∀ l, ∃ i, ∀ bounds, Deviation s bounds (before i) goal →
      Deviation s (fun b => bounds b + ℓ) (after l) goal) :
    Grows s ℓ goal before after := by
  intro bounds hb l
  obtain ⟨i, hi⟩ := h l
  exact hi bounds (hb i)

def Spread (q ℓ : ℕ) (p : A → J) (s : B → O)
    (E : Act Q A X) (u : Script G A B) :=
  ∃ ht : u.Timed,
    let z := schedule u ht
    ∀ (R : Ports) (ρ : Act Q (side X R) (side X R)), ρ.PosSemidef → ρ.trace = 1 →
    ∀ (σ : Act Q (side A R) (side A R)), σ.PosSemidef → σ.trace = 1 →
    let base := withReference (KrausFamily.single E) ρ
    ∀ f : ℕ, Deviation p (fun _ => f) σ base →
    ∀ (F : Finset z.net.Live) (j : z.net.Live), j ∉ F → (f + F.card) * ℓ ≤ q - ℓ →
    Grows s ℓ (withReference u.ideal base)
      (fun d : z.Fault F => withReference (z.operate (z.flags F) d) σ)
      (fun e : z.Fault (insert j F) =>
        withReference (z.operate (z.flags (insert j F)) e) σ)

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
