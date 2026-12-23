/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Post.History
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.ClockCoherence
import FTQCLean.FT.AharonovBenOr.Network.Induction.Gram
import FTQCLean.FT.AharonovBenOr.Network.Induction.Realization

/-!
# Retiming preserves the replacement span on the same event ledger
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def switch (h : J → Bool) (d : Hardware G J) : Hardware G J where
  replace j g := if h j then d.replace j g else G.gate g
  complete j g := by
    split
    · exact d.complete j g
    exact G.complete g

theorem switch_run (u : Net G J A B) (h : J → Bool) (d : Hardware G J) :
    u.run (fun _ => true) (switch h d) = u.run h d := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv => rw [Net.run, Net.run, hu, hv]
  | wires u i o hu => rw [Net.run, Net.run, hu]

theorem clock_path {u v : Net G J A B} (h : J → Bool)
    (he : Reorders u v) (hn : u.events.Nodup) : u.path h ≤ v.path h := by
  rw [Net.path_eq_span_histories _ _ hn]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d, i, rfl⟩
  have hk := he.run (switch h d)
  rw [switch_run, switch_run] at hk
  exact channel_span hk.symm (v.run_mem h d) i

theorem path_agrees (u : Net G J A B) {h k : J → Bool}
    (he : ∀ j ∈ u.events, h j = k j) : u.path h = u.path k := by
  induction u with
  | gate j _ => rw [Net.path, Net.path, he j List.mem_cons_self]
  | thenDo u v hu hv | both u v hu hv =>
    rw [Net.path, Net.path, hu (fun j hj => he j (List.mem_append_left _ hj)),
      hv (fun j hj => he j (List.mem_append_right _ hj))]
  | wires u i o hu => rw [Net.path, Net.path, hu he]

theorem fired_agrees (u : Net G J A B) {h k : J → Bool}
    (he : ∀ j ∈ u.events, h j = k j) : u.fired h = u.fired k := by
  unfold Net.fired
  exact congrArg List.length (List.filter_congr he)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
