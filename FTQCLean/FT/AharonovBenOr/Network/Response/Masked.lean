/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointLaw
import FTQCLean.FT.AharonovBenOr.Network.Response.Changes

/-!
# Sparse masks for ordinary local post-gate channels

Turn on the physical noise at an arbitrary subset of gates. The
output action is in the joint response space for exactly those
marks. The other gates can include non-isometric components.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock

def Hardware.via {I : Type} (d : Hardware G I) (e : J → I) : Hardware G J where
  replace j := d.replace (e j)
  complete j := d.complete (e j)

namespace Net

theorem run_index {X : Type} (u : Net G J A B) (e : J → X) (a : X → Bool) (b : J → Bool)
    (d : Hardware G X) (he : ∀ j ∈ u.events, a (e j) = b j) :
    (u.index e).run a d = u.run b (d.via e) := by
  induction u with
  | gate j g => rw [index, run, run, he j (by simp [events])]; rfl
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, run, run, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, run, run, ih he]

theorem after_response (u : Net G J A B) (a : J → Bool) (d : PostGate G J) :
    (u.run a d.after).adjoint.map ∈ u.response a := by
  induction u with
  | gate j g =>
    rw [run]
    split
    · rename_i hj
      have he : (d.after.replace j g).adjoint.map =
          (G.gate g).adjoint.map.comp (d.noise j g).adjoint.map :=
        LinearMap.ext (pull_comp _ _)
      rw [he]
      change cascade (G.gate g).adjoint.map (d.noise j g).adjoint.map ∈ _
      rw [pull_sum (d.noise j g), map_sum]
      exact Submodule.sum_mem _ fun _ _ => response_hit hj g _ _
    exact response_ideal a (.gate j g)
  | thenDo u v hu hv =>
    rw [run]
    have he : ((v.run a d.after).comp (u.run a d.after)).adjoint.map =
        (u.run a d.after).adjoint.map.comp (v.run a d.after).adjoint.map :=
      LinearMap.ext (pull_comp _ _)
    rw [he]
    exact response_seq hu hv
  | both u v hu hv =>
    rw [run, ← pullPair_pull]
    exact response_both hu hv
  | wires u i o hu =>
    rw [run, ← realign_pull]
    exact response_wires i o hu

theorem response_index {X : Type} (u : Net G J A B) (e : J → X) (a : X → Bool) (b : J → Bool)
    (he : ∀ j ∈ u.events, a (e j) = b j) : (u.index e).response a = u.response b := by
  induction u with
  | gate j g => rw [index, response, response, he j (by simp [events])]
  | thenDo u v ih jh | both u v ih jh =>
    rw [index, response, response, ih (fun j hj => he j (by simp [events, hj])),
      jh (fun j hj => he j (by simp [events, hj]))]
  | wires u i o ih => rw [index, response, response, ih he]

theorem has_event (u : Net G J A B) : ∃ j, j ∈ u.events := by
  induction u with
  | gate j g => exact ⟨j, by simp [events]⟩
  | thenDo u v ih _ | both u v ih _ =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j, by simp [events, hj]⟩
  | wires _ _ _ ih => exact ih

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
