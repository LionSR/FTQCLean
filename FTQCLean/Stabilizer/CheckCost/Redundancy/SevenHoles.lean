/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.OneHole
import FTQCLean.Stabilizer.CheckCost.Incidence.ShortSpan
import FTQCLean.Stabilizer.CheckCost.Incidence.BallIncidence
import FTQCLean.Stabilizer.CheckCost.Priority.JointSupports

/-!
# A pair trade with seven spare addresses

At block lengths `n ≥ 40` with `3n+8` addresses, the decoder can
gain at most one pair for each pair of sacrificed singletons. This
extends the perfect-code trade to a setting where the radius-one
ball does not fill the space. No assumption on the distance of
the code is needed.
-/

open Finset Symp QCode Module

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {A : Finset (Finset ι)}

/-- When there are too few syndromes for even one short stabilizer,
all labels in the correctable family have to be distinct. -/
theorem CorrectsFamily.distinct_pairs (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hx : 14 ≤ #X)
    (hw : 2 ^ S.rank < 2 * (1 + 3 * (#X - 4))) :
    SeparatesLabels S.hat (X.supportBall 1 ∪ A) := by
  have ht (U) (hu : U ∈ X.supportBall 1 ∪ A) : #U ≤ 2 := by
    rcases mem_union.mp hu with hb | hb
    · exact (mem_supportBall.mp hb).2.trans (by decide)
    exact (mem_powersetCard.mp (ha hb)).2.le
  have hh : S.CorrectsFamily (X.supportBall 1) :=
    fun U hu V hv => h U (mem_union_left _ hu) V (mem_union_left _ hv)
  have hd : IncidenceLE (X.supportBall 1) 3 := by simpa [volume] using incidence_ball X 0
  intro v hv w hw' he
  by_contra hne
  have hz : v - w ∈ shortSpan S.hat 4 := by
    apply mem_shortSpan (h.separates _ hv _ hw' he)
    have hi := weight_add_le v (-w)
    rw [← sub_eq_add_neg, weight_neg] at hi
    have h₁ : weight v ≤ 2 := ht _ hv
    have h₂ : weight w ≤ 2 := ht _ hw'
    omega
  have hk : 1 ≤ finrank F2 (shortSpan S.hat 4) := by
    refine Submodule.one_le_finrank_iff.mpr fun hb => ?_
    rw [hb, Submodule.mem_bot] at hz
    exact hne (sub_eq_zero.mp hz)
  apply hw.not_ge
  apply hh.separates.short_price (fun _ hu => (mem_supportBall.mp hu).2) hd hk (L := 3)
  · rw [labelCount_ball]
    simp [volume, sum_range_succ]
    omega
  norm_num
  omega

private theorem crowded {n a b W : ℕ} (hn : 40 ≤ n) (hw : W ≤ 3 * n + 8)
    (ha : a ≤ n) (hp : 1 + (n - a) + b ≤ W) (hd : n ≤ 2 * a + 10) :
    2 * b ≤ a * a - a := by
  have h : 15 ≤ a := by omega
  have := Nat.mul_le_mul_right a h
  omega

private theorem sparse {n a b W : ℕ} (hw : W ≤ 3 * n + 8)
    (hw' : W ≠ 3 * n + 7) (ha : a ≤ n) (hp : 1 + 3 * (n - a) + 9 * b ≤ W)
    (hc : 1 + 3 * (n - a) + 9 * b + 1 ≠ W) : 2 * b ≤ a * a - a := by
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | rfl | h
  · omega
  · omega
  · omega
  have := Nat.mul_le_mul_right a h
  omega

/-- At most `choose a 2` saved pairs on unsacrificed sites.
The delicate case is `a=1`. One good pair would use all but
one syndrome, contradicted by `no_one_hole`. -/
theorem CorrectsFamily.seven_trade (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hn : 40 ≤ Fintype.card ι)
    (hr : 2 ^ S.rank ≤ 3 * Fintype.card ι + 8)
    (he : 2 ^ S.rank ≠ 3 * Fintype.card ι + 7) :
    2 * #A ≤ (Fintype.card ι - #X) * (Fintype.card ι - #X) - (Fintype.card ι - #X) := by
  have hx := card_le_univ X
  have hX := Nat.sub_sub_self hx
  have hd : Disjoint (X.supportBall 1) A := by
    apply disjoint_left.mpr
    intro U hu hU
    have := (mem_supportBall.mp hu).2
    have := (mem_powersetCard.mp (ha hU)).2
    omega
  have hp := h.packing
  rw [card_union_of_disjoint hd, card_supportBall] at hp
  have hp' : 1 + #X + #A ≤ 2 ^ S.rank := by simpa [hammingBallCard, sum_range_succ] using hp
  by_cases hl : Fintype.card ι ≤ 2 * (Fintype.card ι - #X) + 10
  · exact crowded hn hr (by omega) (by omega) hl
  have hs := h.distinct_pairs ha (by omega) (by omega)
  have hv : labelCount (X.supportBall 1 ∪ A) = 1 + 3 * #X + 9 * #A := by
    rw [labelCount_add ha, labelCount_ball]
    simp [volume, sum_range_succ, mul_comm]
  have hw : labelCount (X.supportBall 1 ∪ A) ≤ 2 ^ S.rank := by
    simpa only [labelCount_eq, rank, F2, ZMod.card] using hs.packing
  apply sparse hr he (by omega) (by omega)
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have h₃ : 3 ≤ S.rank := by
    by_contra! hlow
    have : 2 ^ S.rank ≤ 4 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show S.rank ≤ 2 by omega)
    omega
  rw [hm.isGeneratedBy.hat_eq] at hs
  have hc := Checks.no_one_hole (by simpa)
    (mem_union_left _ (by simp : (∅ : Finset ι) ∈ X.supportBall 1)) hs
  rwa [hv, Fintype.card_fin, ← hX] at hc

end StabCode
