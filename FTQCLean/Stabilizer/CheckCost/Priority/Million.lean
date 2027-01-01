/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.FreePairs

/-!
# Priority protection on a million-site block

The site set is arbitrary subject to its given cardinality.
The comparison is with the cost of two independent stabilizers,
one at distance five inside the region and the other at distance
three outside. Both converse bounds include degenerate codes.
-/

open Finset

namespace StabCode.MillionPriority

variable {a b lo hi split m u v : ℕ}

/-- Certified lower and upper bounds for a prescribed region,
and a lower bound for splitting the two regions into blocks. -/
def Profile (a b lo hi split : ℕ) : Prop :=
  a.choose 2 = b ∧
  (∀ X : Finset (Fin 1000000), #X = a →
    ∃ S : StabCode (Fin 1000000), S.rank ≤ hi ∧ S.Prioritizes X 2) ∧
  (∀ (S : StabCode (Fin 1000000)) (X : Finset (Fin 1000000)),
    #X = a → S.Prioritizes X 2 → lo ≤ S.rank) ∧
  layerRank 1000000 1 b ≤ hi ∧
  (∀ (S : StabCode (Fin a)) (T : StabCode (Fin (1000000 - a))),
    S.DistGE 5 → T.DistGE 3 → split ≤ S.rank + T.rank)

private theorem price {x r w : ℕ} (hp : 0 < w) (hh : 2 ^ (w - 1) < x) (hx : x ≤ 2 ^ r) :
    w ≤ r := by
  by_contra h
  exact hh.not_ge (hx.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem certify (hm : Odd m) (hl : 9 ≤ m) (hr : (2 ^ m + 1) / 3 + 6 ≤ 1000000)
    (ha : 56 ≤ a) (hn : a + 9 ≤ 1000000) (hf : a ≤ circleFill m) (hb : a * (a - 1) / 2 = b)
    (hl₀ : 0 < lo) (h₁ : 2 ^ (lo - 1) < 3000001 + 9 * b)
    (hh : 2 + max (2 * m) 20 ≤ hi) (hu : 0 < u) (h₂ : 2 ^ (u - 1) < 1 + 3 * a + 9 * b)
    (hv : 0 < v) (h₃ : 2 ^ (v - 1) < 1 + 3 * (1000000 - a)) (hs : u + v = split) :
    Profile a b lo hi split := by
  rw [← Nat.choose_two_right] at hb
  refine ⟨hb, ?_, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨S, hw, ht⟩ := priority_fill hm hl (s := 20) (by decide) (by decide) (by decide)
      hr X (hx.trans_le hf)
    exact ⟨S, hw.trans hh, ht⟩
  · intro S X hx hp
    have hw := hp.packing (by omega)
    rw [Fintype.card_fin, hx, hb] at hw
    exact price hl₀ h₁ hw
  · exact (layerRank_fill hm hl (s := 20) (by decide) (by decide) (by decide)
      hr (hb.symm.trans_le (Nat.choose_le_choose 2 hf))).trans hh
  intro S T hS hT
  have hx := (hS.prioritizes (by decide : 0 < 2) univ).packing (by simpa)
  rw [card_univ, Fintype.card_fin, hb] at hx
  have hy : 1 + 3 * (1000000 - a) ≤ 2 ^ T.rank := by
    have hp := layerRank_single_price (by omega : 9 ≤ 1000000 - a)
      (Nat.zero_le ((1000000 - a).choose 2))
    rw [layerRank_zero] at hp
    exact hp.trans (Nat.pow_le_pow_right (by decide) (leastRank_le hT))
  exact hs.symm.trans_le (Nat.add_le_add (price hu h₂ hx) (price hv h₃ hy))

/-- Ninety specified sites receive double protection at the
minimum single-error cost. -/
theorem ninety : Profile 90 4005 22 22 38 := by
  apply certify (m := 9) (u := 16) (v := 22) <;> decide +kernel

theorem small : Profile 562 157641 23 24 43 := by
  apply certify (m := 11) (u := 21) (v := 22) <;> decide +kernel

theorem medium : Profile 2562 3280641 25 28 47 := by
  apply certify (m := 13) (u := 25) (v := 22) <;> decide +kernel

theorem large : Profile 10698 57218253 29 32 51 := by
  apply certify (m := 15) (u := 29) (v := 22) <;> decide +kernel

theorem larger : Profile 43402 941845101 33 36 55 := by
  apply certify (m := 17) (u := 33) (v := 22) <;> decide +kernel

theorem largest : Profile 174402 15207941601 37 40 59 := by
  apply certify (m := 19) (u := 37) (v := 22) <;> decide +kernel

/-- Any budget up to 4005 protected pairs has the same optimum
as no pair requirement. -/
theorem free (hb : b ≤ 4005) : layerRank 1000000 1 b = 22 :=
  layerRank_free_circle (m := 9) (s := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (hb.trans (by rw [Nat.choose_two_right]; decide))

/-- A converse even for an arbitrary graph of protected pairs. -/
theorem need_more (hb : b ≤ (1000000).choose 2) (h : layerRank 1000000 1 b ≤ 22) :
    b ≤ 132700 := by
  have := layerRank_needed (by decide) hb (by decide) h
  omega

end StabCode.MillionPriority
