/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Redundancy.SingleExact
import FTQCLean.Stabilizer.CheckCost.Redundancy.HoleWeights

/-!
# Common row floor at perfect lengths and seven-hole lengths

The two largest distance-three lengths for even and odd redundancy
respectively have a useful rigidity. Every nontrivial stabilizer of
a code at maximum payload has weight at least `w`, and on the very
same code there is a basis of weight exactly `w` in every row.
-/

open Finset

namespace StabCode

/-- A perfect assignment or seven unused syndromes. The parameter
`w` is the common minimum check weight. -/
structure PackedWeight (n r w : ℕ) : Prop where
  length : 5 ≤ n
  size : 2 ^ r = 3 * n + 1 ∨ 2 ^ r = 3 * n + 8
  weight : w = (3 * n + 1) / 4

namespace PackedWeight

variable {n r w : ℕ} {S : StabCode (Fin n)} {κ : Type*} {M : κ → Pauli (Fin n)}

theorem rank (h : PackedWeight n r w) : leastRank n 3 = r := by
  refine le_antisymm ((leastRank_three_iff h.length).mpr (h.size.imp_right Or.inl)) ?_
  by_contra! hl
  have hb := (singleFits_of_leastRank h.length le_rfl).volume
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  rw [pow_succ] at this
  have := h.length
  have := h.size
  omega

theorem rank_le (h : PackedWeight n r w) : r ≤ n := by
  obtain ⟨S, hs, _⟩ := leastRank_attained n 3
  have := S.rank_add_numLogical
  rw [Fintype.card_fin, hs, h.rank] at this
  omega

theorem rank_ge (h : PackedWeight n r w) : 4 ≤ r :=
  SingleFits.necessary_rank h.length (h.size.imp_right Or.inl)

theorem rank_eq (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical) :
    S.rank = r := by
  have hl := leastRank_le hd
  rw [h.rank] at hl
  have := S.rank_add_numLogical
  rw [Fintype.card_fin] at this
  omega

theorem pure (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical) :
    ¬ S.IsDegenerateFor 1 := by
  intro he
  have hh := degenerate_single_margin (by simpa using h.length) hd he
  rw [Fintype.card_fin, h.rank_eq hd hk] at hh
  have := h.size
  omega

/-- The weight floor holds on the full stabilizer space. -/
theorem floor (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical)
    {v : Symp (Fin n) F2} (hv : v ∈ S.hat) (hv' : v ≠ 0) : w ≤ v.weight := by
  have hr := h.rank_eq hd hk
  have hw := h.weight
  rcases h.size with he | he
  · obtain ⟨N, hb⟩ := S.exists_isBasis
    rw [hb.isGeneratedBy.hat_eq] at hv
    have ht := (hb.isGeneratedBy.separate hd (h.pure hd hk)).perfect_weight
      (by rw [Fintype.card_fin, Fintype.card_fin, hr, he]) hv hv'
    rw [Fintype.card_fin] at ht
    omega
  have ht := seven_check_weight hd (by simpa using h.length)
    (by rw [Fintype.card_fin, hr, he]) hv hv'
  rw [Fintype.card_fin] at ht
  omega

theorem row (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical)
    (hm : S.IsBasis M) (j : κ) : w ≤ (M j).weight :=
  h.floor hd hk (toSymp_mem_hat (hm.isGeneratedBy.mem j))
    ((GenPauli.isIndependent_iff.mp hm.isIndependent).ne_zero j)

/-- **Simultaneous optimum on any maximum-payload code.** -/
theorem basis (h : PackedWeight n r w) (hd : S.DistGE 3) (hk : n - r ≤ S.numLogical) :
    ∃ N : Fin r → Pauli (Fin n), S.IsBasis N ∧ ∀ j, (N j).weight = w := by
  obtain ⟨N, hb, hw⟩ := exists_light_basis hd (h.pure hd hk)
  have hr := h.rank_eq hd hk
  subst r
  refine ⟨N, hb, fun j => (h.row hd hk hb j).antisymm' ?_⟩
  have ht := hw j
  rw [Fintype.card_fin] at ht
  have := h.weight
  omega

theorem exists_basis (h : PackedWeight n r w) :
    ∃ (T : StabCode (Fin n)) (N : Fin r → Pauli (Fin n)), T.IsBasis N ∧
      T.DistGE 3 ∧ n - r ≤ T.numLogical ∧ ∀ j, (N j).weight = w := by
  obtain ⟨S, hs, hd⟩ := leastRank_attained n 3
  have hh := S.rank_add_numLogical
  rw [Fintype.card_fin, hs, h.rank] at hh
  have hk : n - r ≤ S.numLogical := by omega
  obtain ⟨N, hm, hw⟩ := h.basis hd hk
  exact ⟨S, N, hm, hd, hk, hw⟩

/-- Exact total incidence floor, including dependent lists. -/
theorem work [Fintype κ] (h : PackedWeight n r w) (hd : S.DistGE 3)
    (hk : n - r ≤ S.numLogical) (hm : S.IsGeneratedBy M) : r * w ≤ ∑ j, (M j).weight := by
  obtain ⟨e, hb, hu⟩ := hm.exists_basis_embedding
  refine le_trans ?_ hu
  simpa only [Function.comp_apply, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, h.rank_eq hd hk]
    using sum_le_sum (s := univ) fun j _ => h.row hd hk hb j

end PackedWeight
end StabCode
