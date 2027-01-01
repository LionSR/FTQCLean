/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.IsolatedWork

/-!
# A square-root premium at every payload

For `n` physical and `k` logical qubits, total incidence work
is at least `n + 2k + e`, with `e(2e+1) ≥ 3k`. The linear term
charges every spectator site once. A near-optimal presentation
must touch many sites only once if the redundancy exceeds this
square-root scale.
-/

open Finset Module Symp Symp.Checks F2.WeightFloor

namespace StabCode

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
  {S : StabCode ι} {M : κ → Pauli ι}

/-- Apply the light-layer converse to a basis of the visible rows.
Their restrictions need not commute. -/
theorem IsGeneratedBy.visible_charge (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (f : α ↪ ι) (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0) (s : ℕ) :
    (3 * Fintype.card α + 1) * s ≤
      2 * ∑ j, weight (comap f (M j).toSymp) + saving (S.visibleRank f) s := by
  classical
  let g (j : κ) := comap f (M j).toSymp
  obtain ⟨τ, a, ha, he, hl⟩ := exists_linearIndependent' F2 g
  let := Fintype.ofInjective a ha
  have hr : Fintype.card τ = S.visibleRank f := by
    rw [← finrank_span_eq_card hl, he, visibleRank, LinearMap.range_domRestrict, hM.hat_eq,
      Submodule.map_span, ← Set.range_comp]
    rfl
  have hs : Separate (g ∘ a) := by
    rw [separate_iff, he]
    exact hM.free_restriction hd f hf
  have hh := hs.incidence_lower s
  rw [hr] at hh
  have hw := sum_le_univ_sum_of_nonneg (s := univ.image a) (fun j => Nat.zero_le (weight (g j)))
  rw [sum_image ha.injOn] at hw
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _)

private theorem save2 (q : ℕ) : saving q 2 = q + 2 := by
  simp [saving, sum_range_succ, add_comm]

private theorem save3 (q : ℕ) : saving q 3 = 2 * q + q.choose 2 + 3 := by
  simp [saving, sum_range_succ]
  ring

/-- The number of effective checks is bounded by twice the
premium, and the premium must pay for all weight-three syndromes
that cannot be placed at weight two. -/
theorem IsGeneratedBy.work_profile [DecidableEq ι] (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    let W := ∑ j, (M j).weight
    let n := Fintype.card ι
    let k := S.numLogical
    ∃ q, q ≤ S.rank ∧
      2 * (n + 2 * k) + q ≤ 2 * W ∧ 2 * (n + 2 * k) + S.rank ≤ 2 * W + #(singles M) ∧
      2 * (n + 2 * k) + 3 * k ≤ 2 * W + q.choose 2 := by
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  have h₂ := hM.visible_charge hd f hf 2
  have h₃ := hM.visible_charge hd f hf 3
  rw [Fintype.card_fin, save2] at h₂
  rw [Fintype.card_fin, save3] at h₃
  obtain ⟨hw, hw'⟩ := hM.visible_work hd f (Fintype.card_fin _)
  have hr : S.visibleRank f ≤ S.rank := by
    exact (Nat.le_add_right _ _).trans_eq
      (LinearMap.finrank_range_add_finrank_ker ((comap f).domRestrict S.hat))
  have := S.rank_add_numLogical
  refine ⟨S.visibleRank f, hr, ?_⟩
  omega

/-- **Universal square-root correction and structural stability.**
Any upper bound on work of the form `n + 2k + e` forces at least
`n - k - 2e` fixed sites in this very presentation. -/
theorem IsGeneratedBy.premium [DecidableEq ι] (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    {k e : ℕ} (hk : k ≤ S.numLogical)
    (hw : ∑ j, (M j).weight ≤ Fintype.card ι + 2 * k + e) :
    3 * k ≤ e * (2 * e + 1) ∧ Fintype.card ι ≤ k + 2 * e + #(singles M) := by
  obtain ⟨q, _, hq, hs, hl⟩ := hM.work_profile hd
  have hi : q ≤ 2 * e := by omega
  have hr := S.rank_add_numLogical
  have hj : (2 * e).choose 2 + 2 * e = e * (2 * e + 1) := by
    rw [Nat.choose_two_right, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rcases Nat.eq_zero_or_pos e with rfl | h
    · decide
    rw [mul_comm 2 e, ← Nat.mul_add]
    have he : e * 2 - 1 + 2 = e * 2 + 1 := by omega
    rw [he]
  have ht := Nat.choose_le_choose 2 hi
  omega

/-- A linear lower bound without the correction. -/
theorem IsGeneratedBy.linear_charge (hM : S.IsGeneratedBy M) (hd : S.DistGE 3) :
    Fintype.card ι + 2 * S.numLogical ≤ ∑ j, (M j).weight := by
  classical
  obtain ⟨_, _, h, _, _⟩ := hM.work_profile hd
  omega

end StabCode
