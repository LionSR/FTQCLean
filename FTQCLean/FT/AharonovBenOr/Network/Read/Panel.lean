/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Contraction
import FTQCLean.FT.AharonovBenOr.Network.Induction.Realization
import FTQCLean.FT.AharonovBenOr.Network.Induction.Stripe

/-!
# A physical panel of readers

One copy of the finite decoder is placed per output. The panel
retains every occurrence name and its full runtime. The factor
statement is first proved on product histories, then extended to
the path space used for joint faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SupportedChannel

variable {α : A → Bool} {β : B → Bool} {δ : C → Bool}
    {U : Space Q B A} {V : Space (words S Q) B A}

variable {R : Net G (Fin m) S S} {tag : B → Fin m → J}

structure Panel (R : Net G (Fin m) S S) (tag : B → Fin m → J) where
  net : Net G J (grid B S) (grid B S)
  time : net.ticks = R.ticks
  space : net.space = Fintype.card B * R.space
  timed : R.Timed → net.Timed
  loc : ∀ j ∈ net.events, ∃ i, ∃ a ∈ R.events, tag i a = j
  once : R.events.Nodup →
    (∀ i a j b, tag i a = tag j b → i = j ∧ a = b) → net.events.Nodup
  factors : ∀ (h : J → Bool) (d : Hardware G J) (l : (net.run h d).Index),
    ∃ H : B → Mat (words S Q) (words S Q),
      (∀ i, H i ∈ R.path (h ∘ tag i)) ∧ blocks ((net.run h d).op l) = bank H

namespace Panel

theorem span (u : Panel R tag) (h : J → Bool) (hn : u.net.events.Nodup) :
    grouping (u.net.path h) ≤ bankSpan (fun i => R.path (h ∘ tag i)) := by
  rintro _ ⟨M, hm, rfl⟩
  rw [Net.path_eq_span_histories _ _ hn] at hm
  let T := bankSpan (fun i => R.path (h ∘ tag i))
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ T) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨d, i, rfl⟩
    exact Submodule.subset_span (u.factors h d i)
  · exact T.zero_mem
  · intro a b _ _ ha hb
    exact T.add_mem ha hb
  · intro c a _ ha
    exact T.smul_mem c ha

def oneRow (S : Ports) : grid one S ≃ S :=
  ⟨Prod.snd, Prod.mk (), fun _ => rfl, fun _ => rfl⟩

def single (R : Net G (Fin m) S S) (tag : one → Fin m → J) : Panel R tag where
  net := (R.index (tag ())).wires (oneRow S) (oneRow S)
  time := Net.ticks_index _ _
  space := by
    rw [Net.space, Net.space_index, show Fintype.card one = 1 from Fintype.card_unit, one_mul]
  timed := (Net.timed_index _ _).mpr
  loc := by
    intro j hj
    rw [Net.events, Net.events_index] at hj
    exact ⟨(), List.mem_map.mp hj⟩
  once hn ht := by
    rw [Net.events, Net.events_index]
    exact hn.map (fun a b h => (ht () a () b h).2)
  factors h d := by
    rw [Net.run]
    intro l
    let H := ((R.index (tag ())).run h d).op l
    have hh : H ∈ R.path (h ∘ tag ()) := by
      rw [← Net.path_index]
      exact Net.run_mem h d (R.index (tag ())) l
    refine ⟨fun _ => H, fun _ => hh, ?_⟩
    exact (one_bank (Q := words S Q) (X := words S Q) H).symm

end Panel

end

end FTQCLean.AharonovBenOr.LevelReduction
