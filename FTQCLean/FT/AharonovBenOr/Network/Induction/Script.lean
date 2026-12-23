/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Schedule
import FTQCLean.FT.AharonovBenOr.Foundation.Certificates

/-!
# Counting faults in an individual circuit operator

A script has no location names until it is placed. A branch records
one operator per vertex and the number of replacements, counted
before taking any spans. Each installed history induces a branch.
Only a marked vertex admits a free operator, on its own ports.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

variable {G : Alphabet Q} {J K : Type}

abbrev Script (G : Alphabet Q) (A B : Ports) := Net G Unit A B

def Branch : {A B : Ports} → Script G A B → ℕ → Act Q B A → Prop
  | _, _, .gate _ g, k, M => (k = 0 ∧ ∃ i, M = (G.gate g).op i) ∨ k = 1
  | _, _, .thenDo u v, k, M => ∃ a b L R,
    a + b = k ∧ Branch u a L ∧ Branch v b R ∧ M = R * L
  | _, _, .both u v, k, M => ∃ a b L R,
    a + b = k ∧ Branch u a L ∧ Branch v b R ∧ M = beside L R
  | _, _, .wires u d e, k, M => ∃ N, Branch u k N ∧ M = rename e d N

namespace Net

def forget (u : Net G J A B) : Script G A B := u.index fun _ => ()

def fired (h : J → Bool) (u : Net G J A B) := (u.events.filter h).length

theorem run_branch (h : J → Bool) (d : Hardware G J) (u : Net G J A B) :
    ∀ i, Branch u.forget (u.fired h) ((u.run h d).op i) := by
  induction u with
  | gate j g =>
    rw [run, fired, events, forget, index, List.filter_cons]
    cases h j
    · exact fun i => Or.inl ⟨rfl, i, rfl⟩
    exact fun _ => Or.inr rfl
  | thenDo u v hu hv =>
    rw [fired, events, List.filter_append, List.length_append]
    exact fun i => ⟨_, _, _, _, rfl, hu i.2, hv i.1, rfl⟩
  | both u v hu hv =>
    rw [fired, events, List.filter_append, List.length_append]
    exact fun i => ⟨_, _, _, _, rfl, hu i.1, hv i.2, rfl⟩
  | wires u i o ih => exact fun j => ⟨_, ih j, rfl⟩

theorem fired_false (u : Net G J A B) : u.fired (fun _ => false) = 0 := by
  simp [fired]

theorem fired_le {m : ℕ} (u : Net G (Fin m) A B) (h : Fin m → Bool)
    (hd : u.events.Nodup) : u.fired h ≤ tally h := by
  rw [fired, ← List.toFinset_card_of_nodup (hd.filter h), tally_eq_filter_card]
  refine card_le_card fun i hi => ?_
  exact mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩

theorem forget_index (f : J → K) (u : Net G J A B) : (u.index f).forget = u.forget := by
  induction u <;> simp_all only [forget, index]

theorem forget_ticks (u : Net G J A B) : u.forget.ticks = u.ticks := ticks_index _ _

theorem forget_space (u : Net G J A B) : u.forget.space = u.space := space_index _ _

theorem forget_timed (u : Net G J A B) : u.forget.Timed ↔ u.Timed := timed_index _ _

end Net

end

end FTQCLean.AharonovBenOr.LevelReduction
