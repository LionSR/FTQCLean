/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.Clock
import FTQCLean.FT.AharonovBenOr.Network.Induction.Script

/-!
# Recovering the actual marked locations of a structural branch
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem join_marks (u : Net G J A B) (v : Net G J C D)
    (hn : (u.events ++ v.events).Nodup) (a b : J → Bool) :
    ∃ h : J → Bool, u.path h = u.path a ∧ v.path h = v.path b ∧
      ((u.events ++ v.events).filter h).length = u.fired a + v.fired b := by
  classical
  let h := fun j => if j ∈ u.events then a j else b j
  have hl : ∀ j ∈ u.events, h j = a j := fun _ he => ite_eq_left he
  have hr : ∀ j ∈ v.events, h j = b j := fun j hj =>
    ite_eq_right (fun he => (List.nodup_append.mp hn).2.2 j he j hj rfl)
  refine ⟨h, path_agrees u hl, path_agrees v hr, ?_⟩
  rw [List.filter_append, List.length_append, ← fired_agrees u hl, ← fired_agrees v hr]
  rfl

theorem branch_marks (u : Net G J A B) (hn : u.events.Nodup)
    {M : Act Q B A} (h : Branch u.forget n M) :
    ∃ a : J → Bool, u.fired a = n ∧ M ∈ u.path a := by
  induction u generalizing n with
  | gate j g =>
    rcases h with ⟨rfl, i, rfl⟩ | rfl
    · exact ⟨fun _ => false, rfl, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨fun _ => true, rfl, Submodule.mem_top⟩
  | thenDo u v hu hv =>
    obtain ⟨s, t, L, R, rfl, hL, hR, rfl⟩ := h
    obtain ⟨a, ha, hl⟩ := hu (List.nodup_append.mp hn).1 hL
    obtain ⟨b, hb, hr⟩ := hv (List.nodup_append.mp hn).2.1 hR
    obtain ⟨k, e, d, he⟩ := join_marks u v hn a b
    refine ⟨k, he.trans (congrArg₂ Nat.add ha hb), ?_⟩
    rw [Net.path, e, d]
    exact serial_mem hr hl
  | both u v hu hv =>
    obtain ⟨s, t, L, R, rfl, hL, hR, rfl⟩ := h
    obtain ⟨a, ha, hl⟩ := hu (List.nodup_append.mp hn).1 hL
    obtain ⟨b, hb, hr⟩ := hv (List.nodup_append.mp hn).2.1 hR
    obtain ⟨k, e, d, he⟩ := join_marks u v hn a b
    refine ⟨k, he.trans (congrArg₂ Nat.add ha hb), ?_⟩
    rw [Net.path, e, d]
    exact parallel_mem hl hr
  | wires u i o hu =>
    obtain ⟨N, hN, rfl⟩ := h
    obtain ⟨a, ha, hm⟩ := hu hn hN
    exact ⟨a, ha, route_mem o i hm⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
