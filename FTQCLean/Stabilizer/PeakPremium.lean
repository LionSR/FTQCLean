/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.VisibleCorners

/-!
# A lower bound coupling the gate premium and the site peak

At small excess `e` above `n+2k`, at most `2e` independent rows
can remain after restriction to the logical register. The excess
above load three on the whole block has to fit alongside half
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

/-- The total excess above load three on the full site set
shares a budget with every rank unit beyond fixed spectators. -/
theorem IsGeneratedBy.excess_budget (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ Fintype.card ι + 2 * k + e) :
    2 * (∑ i, excess (fun j => (M j).toSymp) i) + S.rank ≤ 2 * e + #(singles M) := by
  classical
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  let g (j : κ) := (M j).toSymp
  let a (j : κ) := comap f (g j)
  obtain ⟨τ, b, hb, he, hl⟩ := exists_linearIndependent' F2 a
  let := Fintype.ofInjective b hb
  have hs : Separate (a ∘ b) := by
    rw [separate_iff, he]
    exact hm.free_restriction hd f hf
  have hh : Fintype.card τ + #(singles M) ≤ S.rank := by
    have h₁ (i : ι) (h : i ∈ singles M) := hm.fixed_of_once hd (mem_filter.mp h).2
    have h₂ (i : ι) (h : i ∈ singles M) (j) : f j ≠ i := by
      obtain ⟨t, ht⟩ := h₁ i h
      intro hij
      have hz := hf _ ht (by rw [support_letter, coe_singleton]
                             exact Set.singleton_subset_iff.mpr ⟨j, hij⟩)
      have := weight_letter (i, t)
      rw [hz, weight_zero] at this
      contradiction
    have h := (Nat.add_le_add_left (fixed_kernel f h₂ h₁) _).trans_eq
      (LinearMap.finrank_range_add_finrank_ker _)
    rw [LinearMap.range_domRestrict, hm.hat_eq, Submodule.map_span, ← Set.range_comp] at h
    rw [← finrank_span_eq_card hl, he, rank, hm.hat_eq]
    exact h
  have hd' : #(light a 2) ≤ #(light (a ∘ b) 2) := by
    let u : τ ↪ κ := ⟨b, hb⟩
    exact card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _, (siteLoad_rows a u i).trans (mem_filter.mp hi).2⟩
  have hc : #(light g 2) + S.numLogical ≤ #(light a 2) + Fintype.card ι := by
    simpa only [Fintype.card_fin] using light_comap g f 2
  have hi := incidence_identity g (hm.touched hd)
  change 3 * Fintype.card ι + ∑ i, excess g i =
    (∑ j, (M j).weight) + #(singles M) + #(light g 2) at hi
  change 2 * (∑ i, excess g i) + S.rank ≤ _
  have := S.rank_add_numLogical
  have := hs.double_budget
  omega

/-- **Peak versus premium.** In particular, a gate excess
`e < k/6` forces `(D+21)e ≥ 9k`. -/
theorem IsGeneratedBy.peak_premium (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ Fintype.card ι + 2 * k + e)
    (hD : ∀ i, siteLoad (fun j => (M j).toSymp) i ≤ D) :
    9 * k ≤ max 54 (D + 21) * e := by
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
  have he : 2 * (∑ i, excess a i) + S.rank ≤ 2 * e + #(singles M) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_le_sum fun i _ =>
      Nat.sub_le_sub_right (siteLoad_rows g b i) 3)) _).trans (hm.excess_budget hd hk hw)
  let C := max 54 (D + 21)
  let H := ∑ i, excess a i
  have hl (i : ι) : excess a i + 24 ≤ C := by
    have h := (siteLoad_rows g b i).trans (hD i)
    change siteLoad a i ≤ D at h
    unfold excess C
    omega
  have hh : (∑ i, excess a i ^ 2) + 24 * H ≤ C * H := by
    unfold H
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq, ← add_mul]
    exact Nat.mul_le_mul_right _ (hl i)
  have ht : 9 * k ≤ C * H + 27 * (S.rank - #(singles M)) := by
    have := moment hu ho
    have := S.rank_add_numLogical
    omega
  have hr := Nat.mul_le_mul_right (S.rank - #(singles M)) (show 54 ≤ C from le_max_left _ _)
  have hp := Nat.mul_le_mul_left C (show 2 * H + (S.rank - #(singles M)) ≤ 2 * e by
    unfold H; omega)
  change 9 * k ≤ C * e
  linarith

end StabCode
