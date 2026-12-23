/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.AllErased
import FTQCLean.FT.AharonovBenOr.Computation.Code.Accumulation
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# Two output sites separate path bounds from arbitrary pairs of branches
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace BasisCase

/-- If the first marked site can be reset, a uniform old bound costs at
least one. An arbitrary joint output of trace one is then admissible. -/
theorem joint_growth {I L : Type*} {a b : Q} (hab : a ≠ b)
    {before : I → Act Q (side two start) (side two start)}
    (h : ∃ i, before i = state (doublet b a))
    (after : L → Act Q (side two start) (side two start))
    (ht : ∀ l, (after l).trace = 1) :
    Grows (oneBlock two) 1 (state (doublet a a)) before after := by
  intro n hn l
  obtain ⟨i, hi⟩ := h
  have hb := hn i
  rw [hi, deviates_iff] at hb
  obtain ⟨s, hs, he⟩ := hb
  have h0 : 0 < s.card := card_pos.mpr
    ⟨none, by by_contra hu; exact hab (he none hu).symm⟩
  apply full_damage _ _ ((ht l).trans (Entrance.density_trace _).symm)
  have h2 : Fintype.card two = 2 := by decide
  rw [h2]
  omega

/-- Quantifying the old bound for one arbitrary old channel at a time
would already fail for two independent final resets on basis states. -/
theorem pairwise_false {a b : Q} (hab : a ≠ b) :
    ¬∀ (d : Q) (e : Q × Q) (n : Unit → ℕ),
      Deviation (oneBlock two) n (state (doublet d a)) (state (doublet a a)) →
      Deviation (oneBlock two) (fun i => n i + 1) (state (doublet e.1 e.2))
        (state (doublet a a)) := by
  intro h
  have h' := h a (b, b) (fun _ => 0) (Deviation.refl _ _ _)
  obtain ⟨s, hs, he⟩ := (deviates_iff _ _ _).mp h'
  have h₀ : (none : two) ∈ s := by by_contra hu; exact hab (he none hu).symm
  have h₁ : (some () : two) ∈ s := by by_contra hu; exact hab (he (some ()) hu).symm
  have ht := Finset.card_le_card (show ({none, some ()} : Finset two) ⊆ s from
    insert_subset h₀ (singleton_subset_iff.mpr h₁))
  have h2 : ({none, some ()} : Finset two).card = 2 := by decide
  omega

end BasisCase

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
