/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Percolation.CutPacking

/-!
# The leading local stochastic packing

Suppose every competing list touches a mask of size at least `t`.
Give masks of size `t` their original capacities, allow smaller
masks for free, and exclude all larger masks. This smaller packing
controls the full optimum at low noise. The primal proof pays at
most twice the packed mass at any smaller set. The dual proof
charges each extra fault via a subset of size `t+1`.
-/

open Finset

namespace FinitePacking

variable {I κ : Type*} [DecidableEq κ] {F : I → Finset κ}
    {C : Finset I → Prop} {b z : Finset κ → ℝ} {t : ℕ} {x : Contest C → ℝ} {q : ℝ}

/-- Keep only constraints at or above the first competing size. -/
noncomputable def tailCharge (F : I → Finset κ) (t : ℕ) (i : I) (A : Finset κ) : ℝ :=
  if t ≤ A.card then maskCharge F i A else 0

/-- The only nonzero capacities in the truncated problem. -/
noncomputable def layerCap (t : ℕ) (b : Finset κ → ℝ) (A : Finset κ) : ℝ :=
  if A.card = t then b A else 0

/-- Dilate all joint event budgets by a common noise parameter. -/
noncomputable def dilute (q : ℝ) (b : Finset κ → ℝ) (A : Finset κ) := q ^ A.card * b A

theorem tailCharge_nonneg (F : I → Finset κ) (t : ℕ) (i : I) (A : Finset κ) :
    0 ≤ tailCharge F t i A := ite_nonneg (maskCharge_nonneg ..) le_rfl

omit [DecidableEq κ] in
theorem layerCap_nonneg (hb : ∀ A, 0 ≤ b A) (t : ℕ) (A : Finset κ) :
    0 ≤ layerCap t b A := ite_nonneg (hb A) le_rfl

theorem tail_demand_pos {L : Contest C}
    (h : ∃ i ∈ L.val, t ≤ (F i).card) :
    ∃ A, 0 < demand C (tailCharge F t) L A := by
  obtain ⟨i, hi, ht⟩ := h
  exact ⟨F i, div_pos (sum_pos' (fun _ _ => tailCharge_nonneg ..)
    ⟨i, hi, by simp [tailCharge, ht, maskCharge]⟩) L.pos⟩

theorem mask_demand_le_two (C : Finset I → Prop) (F : I → Finset κ) (L : Contest C)
    (A : Finset κ) : demand C (maskCharge F) L A ≤ 2 := by
  rw [demand, div_le_iff₀ L.pos]
  have h : (2 : ℝ) ≤ L.val.card := by exact_mod_cast L.property.2
  have he : ∑ i ∈ L.val, maskCharge F i A ≤ ∑ _ ∈ L.val, (1 : ℝ) :=
    sum_le_sum fun _ _ => by unfold maskCharge; split <;> norm_num
  rw [sum_const, nsmul_eq_mul, mul_one] at he
  linarith

open scoped Classical in
/-- Scale a truncated packing into a valid fault law certificate. -/
theorem Packs.lift_layer [Fintype I] (hx : Packs (demand C (tailCharge F t)) (layerCap t b) x)
    (hb : ∀ A, 0 ≤ b A) (hq : 0 ≤ q)
    (ht : ∀ A : Finset κ, A.card < t → 2 * (q ^ t * ∑ L, x L) ≤ dilute q b A) :
    Packs (demand C (maskCharge F)) (dilute q b) (fun L => q ^ t * x L) := by
  refine ⟨fun L => mul_nonneg (pow_nonneg hq _) (hx.1 L), fun A => ?_⟩
  by_cases ha : t ≤ A.card
  · have he : ∀ L, demand C (maskCharge F) L A = demand C (tailCharge F t) L A := by
      simp [demand, tailCharge, ha]
    simp only [he, mul_assoc, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (hx.2 A) (pow_nonneg hq _)).trans ?_
    unfold layerCap dilute
    split
    · exact le_of_eq (by rw [‹A.card = t›])
    · rw [mul_zero]; exact mul_nonneg (pow_nonneg hq _) (hb A)
  · refine le_trans ?_ (ht A (lt_of_not_ge ha))
    rw [mul_comm 2, Finset.mul_sum, Finset.sum_mul]
    exact sum_le_sum fun L _ => mul_le_mul_of_nonneg_left (mask_demand_le_two ..)
      (mul_nonneg (pow_nonneg hq _) (hx.1 L))

/-- Preserve the layer prices and charge one at all sets of the next size. -/
noncomputable def liftLayer (t : ℕ) (z : Finset κ → ℝ) (A : Finset κ) : ℝ :=
  layerCap t z A + layerCap (t + 1) (fun _ => 1) A

variable [Fintype κ]

private theorem lift_score (hz : ∀ A, 0 ≤ z A) (T : Finset κ) :
    1 - price (liftLayer t z) T ≤ max (1 - ∑ A, z A * tailCharge id t T A) 0 := by
  by_cases h : T.card ≤ t
  · apply le_max_of_le_left
    apply sub_le_sub_left
    refine sum_le_sum fun A _ => ?_
    by_cases hs : A ⊆ T
    · have ht := (card_le_card hs).trans h
      by_cases he : A.card = t
      · simp [liftLayer, layerCap, tailCharge, he]
      · simp [liftLayer, layerCap, tailCharge, he, show ¬ t ≤ A.card by omega,
          show A.card ≠ t + 1 by omega]
    · simp [liftLayer, tailCharge, maskCharge, hs]
  · obtain ⟨A, ha, he⟩ := exists_subset_card_eq (show t + 1 ≤ T.card by omega)
    apply le_max_of_le_right
    apply sub_nonpos.mpr
    rw [price_eq_sum]
    refine le_trans ?_ (single_le_sum (f := liftLayer t z) (fun B _ =>
      add_nonneg (layerCap_nonneg hz _ B) (layerCap_nonneg (fun _ => zero_le_one) _ B))
      (mem_powerset.mpr ha))
    simp [liftLayer, layerCap, he]

/-- In the enlarged problem all expensive rows can have score zero. -/
theorem Covers.lift_layer (hz : Covers (demand C (tailCharge F t)) z)
    (hc : ∀ ⦃T U⦄, U ⊆ T → C T → C U) :
    Covers (demand C (maskCharge F)) (liftLayer t z) := by
  refine listCover_iff.mpr ⟨fun A => add_nonneg (layerCap_nonneg hz.1 _ A)
    (layerCap_nonneg (fun _ => zero_le_one) _ A), fun T ht _ => ?_⟩
  have hs := hz.scores (tailCharge_nonneg F t) hc T ht
  have h : ∑ i ∈ T, (1 - price (liftLayer t z) (F i)) ≤ 1 :=
    (sum_le_sum fun i _ => lift_score hz.1 (F i)).trans hs
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at h
  change (T.card : ℝ) - 1 ≤ ∑ i ∈ T, price (liftLayer t z) (F i)
  linarith

omit [DecidableEq κ] in
theorem lift_cost (q : ℝ) (t : ℕ) (z b : Finset κ → ℝ) :
    ∑ A, liftLayer t z A * dilute q b A =
      q ^ t * (∑ A, z A * layerCap t b A) +
        q ^ (t + 1) * ∑ A ∈ powersetCard (t + 1) (univ : Finset κ), b A := by
  have he : powersetCard (t + 1) (univ : Finset κ) =
      univ.filter (fun A => A.card = t + 1) := by ext; simp
  rw [he, sum_filter, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun A _ => ?_
  unfold liftLayer layerCap dilute
  split_ifs <;> simp_all
  ring

variable [Fintype I]

open scoped Classical in
theorem layer_attainment (hb : ∀ A, 0 ≤ b A)
    (h : ∀ L : Contest C, ∃ i ∈ L.val, t ≤ (F i).card) :
    ∃ x z, Packs (demand C (tailCharge F t)) (layerCap t b) x ∧
      Covers (demand C (tailCharge F t)) z ∧
      ∑ L, x L = optimum (demand C (tailCharge F t)) (layerCap t b) ∧
      ∑ A, z A * layerCap t b A = optimum (demand C (tailCharge F t)) (layerCap t b) := by
  exact attainment (fun L _ => div_nonneg
      (sum_nonneg fun _ _ => tailCharge_nonneg ..) L.pos.le)
    (layerCap_nonneg hb _) fun L => tail_demand_pos (h L)

open scoped Classical in
private theorem mask_attainment (C : Finset I → Prop) (F : I → Finset κ)
    (hb : ∀ A, 0 ≤ b A) (hq : 0 ≤ q) :
    ∃ x z, Packs (demand C (maskCharge F)) (dilute q b) x ∧
      Covers (demand C (maskCharge F)) z ∧
      ∑ L, x L = optimum (demand C (maskCharge F)) (dilute q b) ∧
      ∑ A, z A * dilute q b A = optimum (demand C (maskCharge F)) (dilute q b) := by
  refine attainment (fun L _ => div_nonneg
      (sum_nonneg fun _ _ => maskCharge_nonneg ..) L.pos.le)
    (fun A => mul_nonneg (pow_nonneg hq _) (hb A)) fun L => ⟨∅, div_pos ?_ L.pos⟩
  simp only [maskCharge, empty_subset, ite_true, sum_const, nsmul_eq_mul, mul_one]
  linarith [L.pos]

open scoped Classical in
omit [Fintype κ] in
theorem layer_lower [Finite κ] (hb : ∀ A, 0 ≤ b A)
    (h : ∀ L : Contest C, ∃ i ∈ L.val, t ≤ (F i).card) (hq : 0 ≤ q)
    (ht : ∀ A : Finset κ, A.card < t →
      2 * (q ^ t * optimum (demand C (tailCharge F t)) (layerCap t b)) ≤ dilute q b A) :
    q ^ t * optimum (demand C (tailCharge F t)) (layerCap t b) ≤
      optimum (demand C (maskCharge F)) (dilute q b) := by
  let := Fintype.ofFinite κ
  obtain ⟨x, _, hx, _, he, _⟩ := layer_attainment hb h
  obtain ⟨_, z, _, hz, _, hf⟩ := mask_attainment C F hb hq
  rw [← he] at ht ⊢
  rw [← hf, Finset.mul_sum]
  exact weak (hx.lift_layer hb hq ht) hz

open scoped Classical in
theorem layer_upper (hb : ∀ A, 0 ≤ b A)
    (h : ∀ L : Contest C, ∃ i ∈ L.val, t ≤ (F i).card)
    (hc : ∀ ⦃T U⦄, U ⊆ T → C T → C U) (hq : 0 ≤ q) :
    optimum (demand C (maskCharge F)) (dilute q b) ≤
      q ^ t * optimum (demand C (tailCharge F t)) (layerCap t b) +
        q ^ (t + 1) * ∑ A ∈ powersetCard (t + 1) (univ : Finset κ), b A := by
  obtain ⟨_, z, _, hz, _, he⟩ := layer_attainment hb h
  obtain ⟨x, _, hx, _, hf, _⟩ := mask_attainment C F hb hq
  rw [← hf, ← he, ← lift_cost]
  exact weak hx (hz.lift_layer hc)

end FinitePacking
