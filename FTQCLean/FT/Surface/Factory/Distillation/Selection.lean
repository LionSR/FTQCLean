/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.RoundLaw

/-!
# Selecting the same output in both factory interfaces

The abstract round interface returns a zero vector if all attempts
reject. The physical register still needs a unit input. We compare
the rejection labels before filling the empty slot, and then prove
that the specified encoded-zero replacement gives exactly the state
delivered by the physical circuit.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

open SurfaceDelivery Distillation

namespace Plant

variable {Ω Loc : Type} {path : Ω → Finset Loc} {K r m : ℕ} {N₀ : ℝ}

theorem magic_iff (q : Patch m) : IsMagic m q.ket ↔ q.Perfect := by
  obtain ⟨a, ha⟩ := delivered_ketT m
  have h : a ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at ha
    exact Expansion.magic_ne m ha
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c * a, by rw [hc, ha, mul_smul]; rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨c / a, by rw [hc, ha, smul_smul, div_mul_cancel₀ _ h]; rfl⟩

private noncomputable def payload (s : Option (Patch m)) := (s.map Patch.ket).getD 0

private theorem selector (s : Retry → Option (Patch m)) :
    selOut (List.ofFn fun c => ((s c).isSome, ((s c).getD (resetZero m)).ket)) =
      payload (selected s) := by
  classical
  have hal : (∀ c, s c = none) ↔ s 0 = none ∧ s 1 = none ∧ s 2 = none :=
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨a, b, d⟩ c => by fin_cases c <;> assumption⟩
  simp only [selected, hal]
  change selOut [((s 0).isSome, ((s 0).getD (resetZero m)).ket),
    ((s 1).isSome, ((s 1).getD (resetZero m)).ket),
    ((s 2).isSome, ((s 2).getD (resetZero m)).ket)] = _
  cases h₀ : s 0 <;> cases h₁ : s 1 <;> cases h₂ : s 2 <;>
    simp [payload, selOut, first, h₀, h₁, h₂]

variable (D : Retry → Node path (K + 1)) (C : Retry → QRM15Point → Plant path N₀ K r)

noncomputable def selection (t : Observation D C) :=
  selected (Draw.observed (records D C) t)

theorem step_state (t : Observation D C) :
    stepState (rounds D C) t = ((selection D C t).map Patch.ket).getD 0 := by
  rw [stepState, ite_eq_right (no_zero_branch D C t)]
  exact selector (Draw.observed (records D C) t)

theorem any_iff (t : Observation D C) :
    AnyAcc (rounds D C) t ↔ selection D C t ≠ none := by
  rw [AnyAcc, selection, Ne, selected_eq_none]
  push Not
  refine exists_congr fun c => ?_
  rw [flags_eq]
  cases Draw.observed (records D C) t c <;> simp

theorem step_label (t : Observation D C) :
    stepLabel (rounds D C) t = classify (selection D C t) := by
  classical
  rw [stepLabel, ite_eq_right (no_zero_branch D C t), step_state, any_iff]
  cases selection D C t with
  | none => simp [classify]
  | some q => simp [classify, magic_iff]

theorem replacement (t : Observation D C) :
    (if stepLabel (rounds D C) t = .reject then (resetZero (K + 1)).ket
      else stepState (rounds D C) t) =
        (first (Draw.observed (records D C) t)).ket := by
  rw [step_label, step_state, ← selected_getD, ← selection]
  cases selection D C t <;> simp [classify_reject]

theorem selection_eq (t : Observation D C) :
    selection D C t = ((step D C).report (Draw.seed (records D C) t)).value t.val.snd := rfl

theorem delivered_eq (t : Observation D C) :
    ((selection D C t).getD (resetZero (K + 1))) =
      ((step D C).sample (Draw.seed (records D C) t)).value t.val.snd :=
  selected_getD (Draw.observed (records D C) t)

end Plant

end LatticeSurgery.Seam.Parallel.Register.Factory
