/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Corners.VisibleCorners
import FTQCLean.Stabilizer.ErrorStructure.Erasure.DoubleErasure

/-!
# A lower bound coupling the gate premium and the site peak

At small excess `e` above `n+2k`, at most `2e` independent rows
can remain after restriction to the logical register. The excess
above load three on the whole block has to fit alongside
that rank in `e`. The corner moment estimate then forces a peak
of order `k/e`. The statement is uniform in the physical length,
including fixed qubits, and allows redundant checks.
-/

open Finset Module Symp Symp.Checks Symp.Checks.Corners

namespace Symp.Checks

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [Fintype α] [DecidableEq α] {g : κ → Symp ι F2}

/-- Two touches at a separated site use two singleton labels. -/
theorem Separate.double_budget (h : Separate g) : 2 * #(light g 2) ≤ Fintype.card κ := by
  have hi (i : ι) : (if siteLoad g i ≤ 2 then 2 else 0) ≤
      ∑ t, (2 - hammingNorm (columns g (i, t))) := by
    have he := local_weight g i
    rw [Fin.sum_univ_three] at he ⊢
    split <;> omega
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm] at hh
  have ht := h.deficit 2
  rw [Fintype.sum_prod_type, show F2.WeightFloor.saving (Fintype.card κ) 2 =
    Fintype.card κ + 2 by simp [F2.WeightFloor.saving, sum_range_succ, add_comm]] at ht
  exact hh.trans (by omega)

/-- Counting by the complementary high-degree sites avoids
any size assumptions on the discarded set. -/
theorem light_comap (g : κ → Symp ι F2) (f : α ↪ ι) (d : ℕ) :
    #(light g d) + Fintype.card α ≤
      #(light (fun j => comap f (g j)) d) + Fintype.card ι := by
  classical
  have hh : #(light (fun j => comap f (g j)) d)ᶜ ≤ #(light g d)ᶜ := by
    apply card_le_card_of_injOn f _ f.injective.injOn
    intro i hi
    simpa only [mem_coe, mem_compl, light, mem_filter, mem_univ, true_and, siteLoad,
      mem_support, comap_apply_inl, comap_apply_inr] using hi
  rw [card_compl, card_compl] at hh
  have := card_le_univ (light g d)
  omega

end Symp.Checks

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {S : StabCode ι} {M : κ → Pauli ι} {D e k : ℕ}

/-- Charge all excess incidences and the entire rank left
after removing singly touched sites to the gate excess. -/
theorem IsGeneratedBy.excess_budget (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) :
    Fintype.card ι + 2 * k + (∑ i, excess (fun j => (M j).toSymp) i) + S.rank ≤
      (∑ j, (M j).weight) + #(singles M) := by
  let g (j : κ) := (M j).toSymp
  have hi := incidence_identity g (hm.touched hd)
  change 3 * Fintype.card ι + ∑ i, excess g i =
    (∑ j, (M j).weight) + #(singles M) + #(light g 2) at hi
  have hh : #(light g 2) ≤ S.rank := hm.double_count hd
  have := S.rank_add_numLogical
  change Fintype.card ι + 2 * k + (∑ i, excess g i) + S.rank ≤ _
  omega

/-- A joint certificate of work on active rows and work at
high-degree sites. It includes both contributions even if the
presentation has unused, repeated or dependent rows. -/
theorem IsGeneratedBy.peak_profile (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hD : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ D) :
    ∃ (q H R : ℕ) (b : Fin q ↪ κ), q ≤ R ∧ R ≤ S.rank ∧
      Fintype.card ι + 2 * k + H + R ≤ ∑ j, (M j).weight ∧
      3 * k ≤ (∑ j, (M (b j)).weight) + 3 * q ∧
      9 * k ≤ (D + 21) * H + 27 * R := by
  classical
  obtain ⟨q, b, U, hq, _, hu, hk'⟩ := hm.visible_corners hd (singles M) (Subset.refl _)
    (fun _ hi => (mem_filter.mp hi).2.trans (by decide : 1 ≤ 2)) (fun _ hi _ _ => hi)
  let g (j : κ) := (M j).toSymp
  let a := g ∘ b
  change Clean a U at hu
  have ho (i j : Fin q) : form (a i) (a j) = 0 :=
    isIsotropic_iff.mp S.isIsotropic_hat _ (toSymp_mem_hat (hm.mem (b i))) _
      (toSymp_mem_hat (hm.mem (b j)))
  have h₁ : #(singles M) ≤ #(light a 1) := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (siteLoad_rows g b i).trans (mem_filter.mp hi).2⟩
  have h₂ : #(light a 1) ≤ #(light a 2) := card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by decide : 1 ≤ 2)⟩
  let H := ∑ i, excess a i
  let R := S.rank - #(singles M)
  have he : H ≤ ∑ i, excess g i :=
    sum_le_sum fun i _ => Nat.sub_le_sub_right (siteLoad_rows g b i) 3
  have hh : (∑ i, excess a i ^ 2) + 24 * H ≤ (D + 21) * H := by
    unfold H
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hz : excess a i = 0
    · simp [hz]
    have h : siteLoad a i ≤ D := (siteLoad_rows g b i).trans (hD i)
    rw [sq, ← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold excess at *; omega)
  refine ⟨q, H, R, b, by unfold R; omega, Nat.sub_le _ _, ?_, ?_, ?_⟩
  · have hw : Fintype.card ι + 2 * k + (∑ i, excess g i) + S.rank ≤
        (∑ j, (M j).weight) + #(singles M) := hm.excess_budget hd hk
    unfold R
    omega
  · have hi : 3 * #U ≤ ∑ j, (M (b j)).weight := by
      have ht := sum_le_sum (s := U) (fun i hi => clean_load hu hi)
      rw [sum_const, smul_eq_mul, mul_comm] at ht
      exact ht.trans ((sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans_eq
        (sum_siteLoad a))
    omega
  have := moment hu ho
  have := S.rank_add_numLogical
  unfold R
  omega

/-- **Peak versus premium.** In particular, a gate excess
`e < k/3` forces `(D+21)e ≥ 9k`. -/
theorem IsGeneratedBy.peak_premium (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ Fintype.card ι + 2 * k + e)
    (hD : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ D) :
    9 * k ≤ max 27 (D + 21) * e := by
  obtain ⟨q, H, R, _, _, _, hg, _, ht⟩ := hm.peak_profile hd hk hD
  refine ht.trans (le_trans ?_ (Nat.mul_le_mul_left (max 27 (D + 21))
    (show H + R ≤ e by omega)))
  rw [mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
    (Nat.mul_le_mul_right _ (le_max_left _ _))

end StabCode
