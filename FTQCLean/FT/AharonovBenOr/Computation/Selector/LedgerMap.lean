/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Rate
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Schedule

/-!
# Transporting inclusive estimates through packing and selection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open PhysicalClock SignedClock RecordChronology

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : Finset I → Finset J} {δ η μ : ℝ}

/-- The transformation applies to group-valued weights and, separately,
to the marginal of a classical fault law. It does not stipulate success
of any gate or any logical chain. -/
def Converts (φ : Finset I → Finset J) (δ η : ℝ) :=
  ∀ (Z : Type) [AddCommGroup Z] (g : Gauge Z) (W : Finset I → Z) {b : ℝ},
    0 ≤ b → Bounded g W b δ → Bounded g (push φ W) b η

theorem Converts.thenMap [Fintype L] [DecidableEq L] {ψ : Finset J → Finset L}
    (h : Converts φ δ η) (k : Converts ψ η μ) :
    Converts (fun F => ψ (φ F)) δ μ := by
  intro Z _ g W b hb hw
  rw [← push_comp]
  exact k Z g _ hb (h Z g _ hb hw)

theorem Converts.lift (wire : J → Option I) (hw : ReuseLE wire 1)
    (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : Converts (pull wire) δ δ := by
  intro Z _ g W b hb hp
  exact Bounded.pull wire hw hb hδ h1 (by rwa [pow_one])

def live (u : Net G J A B) (j : J) : Option u.Live :=
  if h : j ∈ u.events.toFinset then some ⟨j, h⟩ else none

omit [Fintype J] in
theorem live_iff (u : Net G J A B) (j : J) (i : u.Live) :
    live u j = some i ↔ j = i.val := by
  constructor
  · unfold live
    split
    · exact fun he => congrArg Subtype.val (Option.some.inj he)
    simp
  rintro rfl
  simp [live, i.property]

theorem packed_cut (u : Net G J A B) (F : Finset u.Live) (i : J)
    (hi : i ∈ u.events) : u.enumerate i ∈ F ↔ i ∈ pull (live u) F := by
  rw [mem_pull]
  refine ⟨fun h => ⟨_, h, (live_iff _ _ _).mpr (Net.enumerate_val hi).symm⟩, ?_⟩
  rintro ⟨j, hj, he⟩
  have hh : u.enumerate i = j := Subtype.ext
    ((Net.enumerate_val hi).trans ((live_iff _ _ _).mp he))
  rwa [hh]

theorem packed_bound (u : Net G J A B) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Converts (pull (live u)) δ δ :=
  Converts.lift _ (reuseLE_one _ fun i j a hi hj =>
    ((live_iff u i a).mp hi).trans ((live_iff u j a).mp hj).symm) hδ h1

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
