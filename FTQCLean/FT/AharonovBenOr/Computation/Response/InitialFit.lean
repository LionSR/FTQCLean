/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumSelection

/-!
# The first quantum test need only be stable on a clean mask
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {α : A → Bool} {β : B → Bool} {U : Space Q B A}
    {V : Space (words S Q) B A} {c : Code Q S}
    {W : Space Q (grid B S) (grid A S)}
    {P : Book G S m} {R : Reader G S m}

open Book

variable (l : P.LocalRule (cut c ρ) k) (h : J × Fin m → Bool)

include l in
theorem clean_fit (ha : ∀ j, promote k h j = false) (u : Net G J A B) :
    ∃ e : Fits (cut c ρ) (u.path (promote k h)) (grouping ((P.grow u).path h)),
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
theorem ready_fit [Nonempty Q] (u : Net G J A B) (D : O → Act Q B B)
    (hd : (∀ z, StableTest (u.path (promote k h)) (D z)) ∨ ∀ j, promote k h j = false) :
    ∃ e : Fits (cut c ρ) (u.path (promote k h)) (grouping ((P.grow u).path h)),
      ∀ z, CommutesOn (u.path (promote k h)) e.output (D z) := by
  rcases hd with hd | hd
  · let e := l.fit (Classical.arbitrary Q) h u
    exact ⟨e, fun z => hd z _ e.after⟩
  obtain ⟨e, he⟩ := clean_fit l h hd u
  refine ⟨e, ?_⟩
  rw [show e.output = Clean B from funext he]
  exact fun _ => commutes_clean _ _

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
