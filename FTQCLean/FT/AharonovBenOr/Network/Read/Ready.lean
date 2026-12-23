/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Read.Projection

/-!
# Selecting the first healthy interface

The input to the induction can be completely unencoded. A clean
parent path then gives a clean cut before we have the stronger
stability invariant for higher levels.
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

namespace Book.LocalRule

variable (l : P.LocalRule c.cut k) (h : J × Fin m → Bool)

include l in
theorem clean_output (ha : ∀ j, promote k h j = false) (u : Net G J A B) :
    ∃ e : Fits c.cut (u.path (promote k h)) (grouping ((P.grow u).path h)),
      ∀ i, e.output i = false := by
  induction u with
  | gate j g =>
    rw [grow, Net.path_index, Net.path, ha j, ite_eq_right (by decide)]
    have hh : tally (h ∘ Prod.mk j) ≤ k := by
      simpa only [promote, decide_eq_false_iff_not, not_lt] using ha j
    exact ⟨Fits.good (l g _ hh), fun _ => rfl⟩
  | thenDo u v hu hv =>
    obtain ⟨a, _⟩ := hu
    obtain ⟨b, hb⟩ := hv
    rw [grow, Net.path, Net.path]
    exact ⟨(b.compose a).restrict (grouping_serial _), hb⟩
  | both u v hu hv =>
    obtain ⟨a, ha'⟩ := hu
    obtain ⟨b, hb⟩ := hv
    rw [grow, Net.path, Net.path, Net.path]
    refine ⟨(a.tensor b).restrict (grouping_parallel _), ?_⟩
    intro i
    cases i with
    | inl i => exact ha' i
    | inr i => exact hb i
  | wires u i o hu =>
    obtain ⟨a, ha'⟩ := hu
    rw [grow, Net.path, Net.path]
    exact ⟨(a.reroute o i).restrict (grouping_route o i), fun j => ha' (o j)⟩

include l in
theorem prepared (u : Net G J A B) (f : Wire B Q → O)
    (hf : Stable (u.path (promote k h)) f ∨ ∀ j, promote k h j = false) :
    ∃ e : Fits c.cut (u.path (promote k h)) (grouping ((P.grow u).path h)),
      Insensitive (u.path (promote k h)) e.output f := by
  rcases hf with hf | hf
  · let e := l.fit c.letter h u
    exact ⟨e, hf _ e.after⟩
  obtain ⟨e, he⟩ := clean_output l h hf u
  refine ⟨e, ?_⟩
  rw [show e.output = Clean B from funext he]
  exact insensitive_clean _ _

end Book.LocalRule

end

end FTQCLean.AharonovBenOr.LevelReduction
