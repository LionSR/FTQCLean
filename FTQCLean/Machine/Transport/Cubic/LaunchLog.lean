/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.WirePrice

/-!
# A spatial log for predictable charges

Record the sites of the paired atoms at each interaction. This list
is for the proof only. The price of a wire must be fixed once the pulse
launching it has been chosen. Idle atoms do not contribute.
-/

open Finset

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {o : Op A} {σ : List (Op A)} {tr : Trace (Machine params A)}

/-- Paired sites, in any fixed order. -/
noncomputable def launchSites (c : Conf A) (o : Op A) : List Point :=
  (coupled o).toList.map c.pos

theorem mem_launchSites {i : A} (hi : i ∈ coupled o) : c.pos i ∈ launchSites c o :=
  List.mem_map.mpr ⟨i, mem_toList.mpr hi, rfl⟩

theorem contact_launch (hv : (Machine params A).valid c o = true)
    {e : Link} (he : e ∈ contacts c.pos o) : e.1 ∈ launchSites c o := by
  cases o with
  | rydberg ps =>
    simp only [Machine, validRydbergB, Bool.and_eq_true] at hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    apply mem_launchSites
    rw [coupled, interactions_rydberg (nodupB_sound hv.1.1)]
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)
  | _ => simp [contacts] at he

/-- Locations used to specify an adaptive spatial profile. -/
noncomputable def launchLog (params : Params) (c : Conf A) : List (Op A) → List Point
  | [] => []
  | o :: σ => launchSites c o ++ launchLog params ((Machine params A).next c o) σ

theorem length_launchLog (hr : Schedule.run (Machine params A) c σ = some tr) :
    (launchLog params c σ).length = 2 * (σ.map czCount).sum := by
  induction σ generalizing c tr with
  | nil => simp [launchLog]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    rw [launchLog, List.length_append, ih hr', launchSites, List.length_map,
      length_toList, card_coupled hv, List.map_cons, List.sum_cons, mul_add]

/-- Zero-length links can also appear at sites where no interaction
occurs. Every other link starts at a recorded position. -/
theorem source_mem_launchLog (hr : Schedule.run (Machine params A) c σ = some tr)
    {R : List (MaskedLayer A)} {e : Link} (he : e ∈ wireNetwork params c σ R)
    (hne : e.1 ≠ e.2) : e.1 ∈ launchLog params c σ := by
  induction σ generalizing c tr R with
  | nil => simp [wireNetwork] at he
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    cases R with
    | nil => simp [wireNetwork] at he
    | cons B R =>
      rw [launchLog]
      simp only [wireNetwork, List.mem_append] at he
      rcases he with (he | he) | he
      · exact List.mem_append_left _ (contact_launch hv he)
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        by_cases hi : i ∈ coupled o
        · simp only [nextContact, hi, ↓reduceIte]
          exact List.mem_append_left _ (mem_launchSites hi)
        exact False.elim (hne (by simp [intactEnd, nextContact, hi]))
      exact List.mem_append_right _ (ih hr' he)

/-- The charges at each visited point are fixed by the time of
the visit. A link's destination is allowed to depend on the future. -/
structure PredictablePrice (params : Params) (u : ℕ) (H : ℕ → ℕ) (T₂ : ℝ) where
  α : List Point → Point → ℝ
  β : List Point → Point → ℝ
  g : List Point → Link → ℝ
  price (X : List Point) : SitePrice params u H T₂ (α X) (β X) (g X)
  stable (X Y : List Point) (p : Point) (hp : p ∈ X) :
    α (X ++ Y) p = α X p ∧ β (X ++ Y) p = β X p ∧ ∀ z, g (X ++ Y) (p, z) = g X (p, z)

end AtomArray.Transport.PhaseNoise.Feedback
