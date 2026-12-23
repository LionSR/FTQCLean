/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Conditional

/-!
# Localizing a controlled permutation under an arbitrary marked column set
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

variable {u : Net G J C (grid Q S)} {d' : Hardware G J} {h : J → Bool}
    {p : S → Bool} {b : Wire S Q} {y : Wire A Q}
    {U : Space Q S A} {V : Space Q (grid Q S) (grid (side one Q) S)}

def Agrees (p : S → Bool) (b c : Wire S Q) := ∀ i, p i = false → c i = b i

def Signal (y : Wire A Q) (b : Wire S Q) (p : S → Bool) (U : Space Q S A) :=
  ∀ M ∈ U, ∀ c, M c y ≠ 0 → Agrees p b c

def Acts (x : Q) (b : Wire S Q) (p : S → Bool)
    (V : Space Q (grid Q S) (grid (side one Q) S)) :=
  ∀ c, Agrees p b c → V ≤ (onMask (affected Q p) Q).comap (isolate x b c)

theorem acts_of_bunch {D : S → Space Q Q (side one Q)}
    (hd : ∀ i, p i = false → D i ≤ Submodule.span ℂ (Set.range (router x).op))
    (hv : V ≤ bunch D) : Acts x b p V := by
  intro c hc
  refine hv.trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨L, hl, rfl⟩
  exact isolate_mask x b c p hc L (fun i hi => hd i hi (hl i))

def selected (x : Q) (b : Wire S Q) (u : Net G J C (grid Q S)) :=
  u.wires (.refl _) (choice x b)

theorem transfer {L : Pull Q C (grid Q S)} (hl : L ∈ u.full d' h)
    (hp : ∀ i, u.struck h i = false → p i.2 = false)
    (hv : Acts x b p V)
    {M N : Act Q (grid Q S) (grid (side one Q) S)} (hm : M ∈ V) (hn : N ∈ V)
    {c d : Wire S Q} (hc : Agrees p b c) (hd : Agrees p b d) :
    (L.comp (atWords (grid Q S) c d)).comp (realign (connect Q S) (.refl _) (sandwich M N)) ∈
      (selected x b u).full d' h := by
  rw [LinearMap.comp_assoc, atWords_router, through_order L (choice x b)]
  exact absorb (selected x b u) (s := affected Q p)
    (Net.full_wires (.refl _) (choice x b) hl) (fun i hi => hp (choice x b i) hi)
    (hv _ hc hm) (hv _ hd hn)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
