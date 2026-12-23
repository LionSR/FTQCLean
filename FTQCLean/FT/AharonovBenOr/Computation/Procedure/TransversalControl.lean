/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ControlRow

/-!
# Charges for incoming wrong copies and fresh control faults
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} {c : Code Q S}

namespace Control

variable {D : Control G} {a o : Q}

theorem Acts.steered [Nonempty S] (hd : D.Acts c o)
    {Y : Act Q (side S S) (side S S)} (hy : Branch (D.row S) n Y)
    {x : Wire S Q} {s : Finset S} (hx : ∀ i ∉ s, x i = a)
    {P : Act Q S start} (hp : P ∈ blanks c o t)
    (hk : s.card + n + t ≤ k) (z : Wire S Q) :
    part Y z x * P ∈ blanks c a k := by
  obtain ⟨b, K, hb, hc, he⟩ := row_part hy z x
  rw [he]
  refine hd.shift_blank (s := s ∪ b) ?_ hp ?_
  · intro i hi
    have h := hc i (fun h => hi (mem_union_right _ h))
    rw [hx i (fun h => hi (mem_union_left _ h))] at h
    exact h
  have := card_union_le s b
  omega

theorem Acts.transferred [Nonempty S] (hd : D.Acts c o)
    {P : Act Q S start} (hp : P ∈ blanks c o t)
    {B : Act Q S S} (hb : LimitedSites B d) {x : Wire S Q} {s : Finset S}
    (hx : ∀ i ∉ s, x i = a)
    {Y : Act Q (side S S) (side S S)} (hy : Branch (D.row S) n Y)
    (hk : s.card + d + t + n ≤ k) (z : Wire S Q) :
    (∑ y : Wire S Q, B y x • (part Y z y * P)) ∈ blanks c a k := by
  obtain ⟨b, hc, h⟩ := hb
  refine Submodule.sum_mem _ (fun y _ => ?_)
  by_cases hu : B y x = 0
  · rw [hu, zero_smul]
    exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ (hd.steered hy (s := s ∪ b) ?_ hp ?_ z)
  · intro i hi
    have hs : i ∉ s := fun hg => hi (mem_union_left _ hg)
    have hb' : i ∉ b := fun hg => hi (mem_union_right _ hg)
    rw [← hx i hs]
    by_contra hn
    exact hu (h.apply_eq_zero hb' hn)
  have := card_union_le s b
  omega

end Control

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
