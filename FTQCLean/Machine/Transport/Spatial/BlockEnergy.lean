/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.CutSlack
import FTQCLean.Stabilizer.CheckCost.Incidence.BlockPrice

/-!
# Counting check costs across a spatial partition

Coarsen until the number of blocks is small and then pay only for
the checks that meet each block. In addition to a uniform charge per
block, this allows a separate charge per violated check, capped by
the smaller of its weight and the number of regions.
-/

open Finset StabCode

namespace AtomArray.Transport

variable {δ J : Type} [Fintype δ] [DecidableEq δ] [Fintype J]
  {pos : δ → Point} {F : Finset (Finset Point)} {d : ℕ}
  {C : StabCode δ} {G : J → Pauli δ} {a b η q : ℝ} {w : J → ℝ}

/-- A uniform allowance `b` and check-dependent allowances `w` may
be used together. The cut estimate only needs independent subfamilies. -/
theorem Light.block_price (hf : Light pos d F univ) (E : List Link)
    (hd : C.DistGE d) (hd' : 0 < d) (hq : C.BlockBound q) (hG : C.IsGeneratedBy G)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 ≤ η) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ (U : Finset Point) (L : Finset J) (T : StabCode δ),
      T.IsBasis (fun j : ↥L => G j) →
      T.cutEbits (sites pos U) * η ≤ b + a * crossings E U + ∑ j : ↥L, w j) :
    let m := max 1 (2 * Fintype.card δ / d)
    q * η ≤ m * b + a * (∑ U ∈ F, crossings E U : ℕ) +
      ∑ j, (min (G j).support.card m : ℕ) * w j := by
  intro m
  obtain ⟨R, hr, hn, he⟩ := hf.coarsen hd' E
  rw [card_univ] at hn
  obtain ⟨f, hF⟩ := hr.label
  have hc (i : ↥R) : C.IsCorrectable (Fintype.fiber f i : Set δ) := by
    rw [hF]
    exact isCorrectable_of_card_lt hd _ (hr.small _ i.property)
  refine (mul_le_mul_of_nonneg_right (hq f hc) hη).trans ?_
  have ht := hG.sum_block_price f η (fun i => b + a * crossings E i.val) w hw
    (fun i L T hT => by rw [hF]; exact h i.val L T hT)
  refine ht.trans (add_le_add ?_ (sum_le_sum fun j _ => ?_))
  · rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe,
      ← Finset.mul_sum, ← Nat.cast_sum]
    rw [← sum_attach R] at he
    exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hb)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) ha)
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_min card_image_le ?_)) (hw j)
  exact (card_le_univ _).trans ((Fintype.card_coe R).trans_le hn)

end AtomArray.Transport
