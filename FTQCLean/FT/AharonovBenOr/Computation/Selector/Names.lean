/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Recode

/-!
# One occurrence type for the supplied net and all physical controls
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

variable (z : Relay x t) (S : Ports) (J : Type)

abbrev Names := J ⊕ (S × (z.names ⊕ Unit))

def left : J ↪ Names z S J := ⟨Sum.inl, Sum.inl_injective⟩

def row (i : S) : (z.names ⊕ Unit) ↪ Names z S J :=
  ⟨fun j => Sum.inr (i, j), fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2⟩

def cell : S × z.names ↪ Names z S J :=
  ⟨fun i => Sum.inr (i.1, Sum.inl i.2), by
    rintro ⟨s, j⟩ ⟨t, k⟩ h
    obtain ⟨hs, hj⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext hs (Sum.inl.inj hj)⟩

def tip : S × Unit ↪ Names z S J :=
  ⟨fun i => Sum.inr (i.1, Sum.inr i.2), by
    rintro ⟨s, j⟩ ⟨t, k⟩ h
    exact Prod.ext (Prod.mk.inj (Sum.inr.inj h)).1 rfl⟩

theorem row_left (F : Finset (Names z S J)) (i : S) [DecidableEq J] :
    (Stored.cut (row z S J i) F).toLeft =
      Stored.cut (label S z.names i) (Stored.cut (cell z S J) F) := by
  ext
  simp only [Stored.cut, mem_toLeft, mem_filter, mem_univ, true_and]
  rfl

theorem row_right (F : Finset (Names z S J)) (i : S) [DecidableEq J] :
    Sum.inr () ∈ Stored.cut (row z S J i) F ↔ tip z S J (i, ()) ∈ F := by
  simp only [Stored.cut, mem_filter, mem_univ, true_and]
  rfl

variable [Nonempty S]

def wireIn (G : Alphabet Q) :=
  (storeOn G (z.net S)).index (cell z S J)

def wireOut (G : Alphabet Q) :=
  (spread (picker G x) S).net.index (tip z S J)

def board (u : Net G J C (grid Q S)) :=
  junction (wireIn z S J G) ((embed x u).index (left z S J)) (wireOut z S J G)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
