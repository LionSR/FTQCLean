/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.LinearSite
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput

/-!
# Only the occupied locations enter the inclusive expansion

Fix an actual and an ideal hardware assignment. The sum over all
paths containing a set of sites evaluates exactly to the circuit
with a difference at these sites and the other assignments unchanged.
If a site was never occupied its inclusive contribution vanishes.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock SupportedChannel Function

variable [DecidableEq J] [DecidableEq O]

def enabled (x : J → Mode) (j : J) : Bool :=
  decide (x j ≠ Mode.ideal)

def changes (d : Hardware G J) (x : J → Mode) (F : Finset J) : Patch G J :=
  fun j g => if j ∈ F then (d.replace j g).map - (G.gate g).map
    else Net.switches (enabled x) d j g

namespace Net

variable (u : Net G J A B) (d : Hardware G J)
    (M : Act Q A A) (f : Wire B Q → O)

def reports (x : J → Mode) : O → ℝ := born f ((u.run (enabled x) d).map M)

theorem changes_insert (hu : u.events.Nodup)
    (x : J → Mode) (i : J) (F : Finset J) (hi : i ∈ u.events) (hf : i ∉ F)
    (hx : x i = .actual) :
    u.evaluate (changes d x (insert i F)) =
      u.evaluate (changes d x F) - u.evaluate (changes d (update x i .ideal) F) := by
  refine evaluate_sub hu hi ?_ ?_ ?_
  · funext g
    simp [changes, switches, enabled, hx, hf]
  · intro j hj
    funext g
    simp [changes, switches, enabled, hj]
  · intro j hj
    funext g
    simp [changes, hj]

variable [Fintype J]

theorem reports_insert (i : J) (x : J → Mode) (F : Finset J) :
    inclusive (paths (u.reports d M f) x) (insert i F) =
      inclusive (paths (u.reports d M f) x) F -
      inclusive (paths (u.reports d M f) (update x i .ideal)) F := by
  unfold inclusive
  rw [← sum_sub_distrib, sum_filter, sum_filter]
  exact sum_congr rfl fun _ _ => path_insert _ _ _ _ _

theorem reports_vacant (x : J → Mode) (F : Finset J) {i : J} (hi : i ∈ F)
    (hv : i ∉ u.events) : inclusive (paths (u.reports d M f) x) F = 0 := by
  have he : paths (u.reports d M f) (update x i .ideal) = paths (u.reports d M f) x := by
    funext S
    refine coefficients_congr fun T _ => ?_
    simp only [reports, ← evaluate_run]
    have hh : u.evaluate (switches (enabled (mask (update x i .ideal) T)) d) =
        u.evaluate (switches (enabled (mask x T)) d) := by
      apply evaluate_eq
      intro j hj
      have hji : j ≠ i := fun h => hv (h ▸ hj)
      funext g
      simp [switches, enabled, mask, hji]
    rw [hh]
  rw [← insert_eq_of_mem hi, reports_insert, he, sub_self]

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
