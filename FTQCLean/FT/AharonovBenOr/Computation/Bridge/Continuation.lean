/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bridge.Trial

/-!
# Retaining an observable through arbitrary marked preparation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Transit

open Selector PhysicalClock SupportedChannel

open Seam SignedClock

variable {c : Code Q S} {v : Script H S S} {P : Book G S m} {R : Reader G S m}
    {E : Ports}

variable {h : J → Bool} {U V : O → Act Q B B} {u : Net G J A B}

def Agrees (u : Net G J A B) (h : J → Bool) (U V : O → Act Q B B) :=
  ∀ L ∈ u.full (G.intact J) h, ∀ z, L (U z) = L (V z)

theorem Agrees.prefixed (hu : Agrees u h U V) (b : Net G J C A) :
    Agrees (b.thenDo u) h U V := by
  intro L hl z
  refine Submodule.span_induction (p := fun (M : Pull Q C B) _ => M (U z) = M (V z))
    ?_ ?_ ?_ ?_ hl
  · rintro _ ⟨M, _, N, hn, rfl⟩
    exact congrArg M (hu _ hn z)
  · rfl
  · intro M N _ _ hm hn
    rw [LinearMap.add_apply, LinearMap.add_apply, hm, hn]
  · intro c M _ hm
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hm]

theorem Agrees.rewired (hu : Agrees u h U V) (i : C ≃ A) :
    Agrees (u.wires i (Equiv.refl _)) h U V := by
  rintro _ ⟨M, hm, rfl⟩ z
  change rename i i (M (U z)) = rename i i (M (V z))
  rw [hu _ hm z]

theorem guarded_menu (a : Adapter Q T) (x : Q) (u : Net G J A B) (h : J → Bool) :
    ((Selector.embed x u).guard a).full (((menu G x).guard a).intact J) h =
      (u.guard a).full ((G.guard a).intact J) h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv =>
    rw [Selector.embed, Net.guard, Net.guard, Net.full, Net.full, hu, hv]
  | wires _ _ _ hu => rw [Selector.embed, Net.guard, Net.guard, Net.full, Net.full, hu]

variable {x : Q} (z : Stored.Relay x t) [DecidableEq J] [Fintype J]
    (b : Net G J C (grid Q S)) (hg : G.Bounded k) (hb : b.events.Nodup)
    (F : Finset (Names z S J))

theorem guarded_follow (a : Adapter Q T) (p : Net G J A B) :
    ((continueOn z S p).guard a).full (((menu G x).guard a).intact _)
      (fun j => decide (j ∈ F)) ≤
      (p.guard a).full ((G.guard a).intact J)
        (fun j => decide (j ∈ Selector.project z b hg hb F)) := by
  rw [continueOn, Net.guard_index, Net.full_index _ (left z S J) _
    ((fun j => decide (j ∈ F)) ∘ left z S J) (fun _ _ => rfl), guarded_menu]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj =>
    of_decide_eq_false hi (project_self z b hg hb F i (of_decide_eq_true hj)))
    (fun _ _ _ => rfl) _

end Transit

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
