/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Chebyshev


/-!
# Solymosi's sum–product estimate

For a finite set `A` of positive reals,
`|A|⁴ ≤ 8 (⌊log₂ |A|⌋ + 1) · |A · A| · |A + A|²`,
so `max(|A + A|, |A · A|) ≫ |A|^{4/3} / log^{1/3}`.

Proof (Solymosi 2009): the multiplicative energy `E = #{a d = b c} = ∑_λ r(λ)²` counts pairs of
points of `A × A` on the lines `y = λ x`. Split the slopes dyadically by `r(λ) ∈ [2^j, 2^{j+1})`.
Within one class, for consecutive slopes `λ < λ'` the vector sums of a point on `y = λx` and a
point on `y = λ'x` are distinct (`card_P`), lie strictly between the two lines (`slope_P`), and lie
in `(A + A)²`. Hence `(m_j - 1) 4^j ≤ |A + A|²` (`sum_le_sq`), giving `E ≤ 8 (log₂|A| + 1)|A+A|²`
(`energy_le`); Cauchy–Schwarz finishes.

## Main results

* `Solymosi.energy_le`: `∑_λ r(λ)² ≤ 8 (⌊log₂ |A|⌋ + 1) |A + A|²`.
* `Solymosi.card_pow_four_le`: `|A|⁴ ≤ 8 (⌊log₂ |A|⌋ + 1) |A · A| |A + A|²`.
* `Solymosi.card_pow_four_le_div`: the same with the ratio set `A / A`.
-/

open Finset
open scoped Pointwise

namespace Solymosi

variable {A : Finset ℝ}

/-- The points of `A × A` on the line `y = λ x`, recorded by their `x`-coordinates. -/
noncomputable def L (A : Finset ℝ) (l : ℝ) : Finset ℝ := {a ∈ A | l * a ∈ A}

/-- `r(λ) = |A × A ∩ {y = λ x}|`. -/
noncomputable def r (A : Finset ℝ) (l : ℝ) : ℕ := #(L A l)

/-- The successor of `l` in `T`, or `l` itself if `l` is the maximum. -/
noncomputable def succ (T : Finset ℝ) (l : ℝ) : ℝ :=
  if h : ({m ∈ T | l < m}).Nonempty then ({m ∈ T | l < m}).min' h else l

lemma succ_spec {T : Finset ℝ} {l : ℝ} (h : ({m ∈ T | l < m}).Nonempty) :
    succ T l ∈ T ∧ l < succ T l ∧ ∀ m ∈ T, l < m → succ T l ≤ m := by
  rw [succ, dite_eq_left_of_eq_true (eq_true h)]
  have hm := min'_mem _ h
  rw [mem_filter] at hm
  exact ⟨hm.1, hm.2, fun m hm hlm => min'_le _ _ (mem_filter.mpr ⟨hm, hlm⟩)⟩

/-- The sums of a point on `y = l x` and a point on `y = m x`. -/
noncomputable def P (A : Finset ℝ) (l m : ℝ) : Finset (ℝ × ℝ) :=
  (L A l ×ˢ L A m).image fun q => (q.1 + q.2, l * q.1 + m * q.2)

lemma P_subset (l m : ℝ) : P A l m ⊆ (A + A) ×ˢ (A + A) := by
  intro z hz
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
  rw [mem_product] at hab ⊢
  obtain ⟨ha, hb⟩ := hab
  rw [L, mem_filter] at ha hb
  exact ⟨add_mem_add ha.1 hb.1, add_mem_add ha.2 hb.2⟩

lemma card_P {l m : ℝ} (hlm : l < m) : #(P A l m) = r A l * r A m := by
  rw [P, card_image_of_injOn, card_product, r, r]
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hb : b = b' := by
    have : (m - l) * (b - b') = 0 := by linear_combination h2 - l * h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  exact ⟨by linarith, hb⟩

lemma slope_P (hA : ∀ a ∈ A, 0 < a) {l m : ℝ} (hlm : l < m) {z : ℝ × ℝ} (hz : z ∈ P A l m) :
    0 < z.1 ∧ l * z.1 < z.2 ∧ z.2 < m * z.1 := by
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hz
  rw [mem_product, L, L, mem_filter, mem_filter] at hab
  have ha := hA a hab.1.1
  have hb := hA b hab.2.1
  simp only
  refine ⟨by linarith, by nlinarith, by nlinarith⟩

/-- **The sector argument**: for a set `T` of positive slopes, the sums of points on consecutive
lines are distinct points of `(A + A)²`. -/
lemma sum_le_sq (hA : ∀ a ∈ A, 0 < a) (T : Finset ℝ) :
    ∑ l ∈ T with ({m ∈ T | l < m}).Nonempty, r A l * r A (succ T l) ≤ #(A + A) ^ 2 := by
  set T' := {l ∈ T | ({m ∈ T | l < m}).Nonempty}
  have hdisj : (T' : Set ℝ).PairwiseDisjoint fun l => P A l (succ T l) := by
    intro l hl l' hl' hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz hz'
    have hs := succ_spec (mem_filter.mp hl).2
    have hs' := succ_spec (mem_filter.mp hl').2
    have h1 := slope_P hA hs.2.1 hz
    have h2 := slope_P hA hs'.2.1 hz'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hs.2.2 l' (mem_filter.mp hl').1 hlt
      nlinarith [h1.1, h1.2.2, h2.2.1]
    · have := hs'.2.2 l (mem_filter.mp hl).1 hlt
      nlinarith [h2.1, h2.2.2, h1.2.1]
  calc ∑ l ∈ T', r A l * r A (succ T l) = ∑ l ∈ T', #(P A l (succ T l)) :=
        sum_congr rfl fun l hl => (card_P (succ_spec (mem_filter.mp hl).2).2.1).symm
    _ = #(T'.biUnion fun l => P A l (succ T l)) := (card_biUnion hdisj).symm
    _ ≤ #((A + A) ×ˢ (A + A)) := card_le_card (biUnion_subset.mpr fun l _ => P_subset _ _)
    _ = #(A + A) ^ 2 := by rw [card_product, sq]

/-- All but at most one element of `T` have a successor. -/
lemma card_le_succ (T : Finset ℝ) : #T ≤ #({l ∈ T | ({m ∈ T | l < m}).Nonempty}) + 1 := by
  have h := card_filter_add_card_filter_not (s := T)
    (fun l => ({m ∈ T | l < m}).Nonempty)
  have h2 : #({l ∈ T | ¬ ({m ∈ T | l < m}).Nonempty}) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter, not_nonempty_iff_eq_empty, filter_eq_empty_iff] at ha hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact ha.2 hb.1 h
    · exact hb.2 ha.1 h
  omega

/-- The set of slopes `b / a`, `a, b ∈ A`. -/
noncomputable def R (A : Finset ℝ) : Finset ℝ := (A ×ˢ A).image fun p => p.2 / p.1

lemma fiber_card (hA : ∀ a ∈ A, 0 < a) (l : ℝ) :
    #{p ∈ A ×ˢ A | p.2 / p.1 = l} = r A l := by
  rw [r]
  refine card_nbij' (fun p => p.1) (fun a => (a, l * a)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hp
    simp only [L, coe_filter, Set.mem_ofPred_eq]
    have ha := (hA _ hp.1.1).ne'
    refine ⟨hp.1.1, ?_⟩
    rw [← hp.2, div_mul_cancel₀ _ ha]; exact hp.1.2
  · intro a ha
    simp only [L, coe_filter, Set.mem_ofPred_eq] at ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product]
    exact ⟨⟨ha.1, ha.2⟩, by rw [mul_div_assoc, div_self (hA a ha.1).ne', mul_one]⟩
  · intro p hp
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at hp
    have ha := (hA _ hp.1.1).ne'
    simp only
    rw [← hp.2, div_mul_cancel₀ _ ha]
  · intro a _; rfl

lemma sum_r (hA : ∀ a ∈ A, 0 < a) : ∑ l ∈ R A, r A l = #A ^ 2 := by
  rw [sq, ← card_product, card_eq_sum_card_fiberwise (f := fun p => p.2 / p.1)
    (t := R A) (fun p hp => mem_image_of_mem _ hp)]
  exact sum_congr rfl fun l _ => (fiber_card hA l).symm

lemma r_pos (hA : ∀ a ∈ A, 0 < a) {l : ℝ} (hl : l ∈ R A) : 0 < r A l := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
  rw [← fiber_card hA]
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩

lemma r_le (l : ℝ) : r A l ≤ #A := card_filter_le _ _

/-- **Solymosi's bound** for the (ratio) multiplicative energy:
`∑_λ r(λ)² ≤ 8 (⌊log₂ |A|⌋ + 1) |A + A|²`. -/
theorem energy_le (hA : ∀ a ∈ A, 0 < a) :
    ∑ l ∈ R A, r A l ^ 2 ≤ 8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2 := by
  rcases A.eq_empty_or_nonempty with hA0 | hAne
  · simp [hA0, R]
  set J := Nat.log 2 #A + 1
  have hmaps : ∀ l ∈ R A, Nat.log 2 (r A l) ∈ range J := fun l _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (r_le l)))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hAA : #A ≤ #(A + A) := card_le_card_add_left hAne
  calc ∑ j ∈ range J, ∑ l ∈ R A with Nat.log 2 (r A l) = j, r A l ^ 2
      ≤ ∑ j ∈ range J, 8 * #(A + A) ^ 2 := sum_le_sum fun j hj => ?_
    _ = 8 * J * #(A + A) ^ 2 := by rw [sum_const, card_range, smul_eq_mul]; ring
  set T := {l ∈ R A | Nat.log 2 (r A l) = j}
  have hT : ∀ l ∈ T, 2 ^ j ≤ r A l ∧ r A l < 2 ^ (j + 1) := by
    intro l hl
    rw [mem_filter] at hl
    have h0 := r_pos hA hl.1
    rw [← hl.2]
    exact ⟨Nat.pow_log_le_self 2 h0.ne', Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hj : 2 ^ j ≤ #A := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.lt_succ_iff.mp (mem_range.mp hj))
    exact this.trans (Nat.pow_log_le_self 2 (card_pos.mpr hAne).ne')
  -- upper bound by the number of lines
  have h1 : ∑ l ∈ T, r A l ^ 2 ≤ #T * (4 * 4 ^ j) := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun l hl => ?_
    have := (hT l hl).2
    have h4 : (2 : ℕ) ^ (j + 1) * 2 ^ (j + 1) = 4 * 4 ^ j := by
      have e4 : (4 : ℕ) = 2 * 2 := rfl
      rw [e4, ← mul_pow, pow_succ, mul_comm]
    rw [sq, ← h4]
    exact Nat.mul_le_mul this.le this.le
  -- lower bound by the sector argument
  have h2 : (#T - 1) * 4 ^ j ≤ #(A + A) ^ 2 := by
    refine le_trans ?_ (sum_le_sq hA T)
    have hc := card_le_succ T
    calc (#T - 1) * 4 ^ j ≤ #({l ∈ T | ({m ∈ T | l < m}).Nonempty}) * 4 ^ j :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ∑ l ∈ T with ({m ∈ T | l < m}).Nonempty, 4 ^ j := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun l hl => by
          have hs := succ_spec (mem_filter.mp hl).2
          have e : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
          rw [e]
          exact Nat.mul_le_mul (hT l (mem_filter.mp hl).1).1 (hT _ hs.1).1
  have h3 : 4 ^ j ≤ #(A + A) ^ 2 := by
    have e : (4 : ℕ) ^ j = (2 ^ j) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]; exact Nat.pow_le_pow_left (hj.trans hAA) 2
  have h5 : #T * 4 ^ j ≤ 2 * #(A + A) ^ 2 := by
    have : #T * 4 ^ j ≤ (#T - 1) * 4 ^ j + 4 ^ j := by
      rcases Nat.eq_zero_or_pos #T with h | h
      · rw [h]; simp
      · have : #T = (#T - 1) + 1 := by omega
        nth_rewrite 1 [this]; rw [add_mul, one_mul]
    omega
  calc ∑ l ∈ T, r A l ^ 2 ≤ #T * (4 * 4 ^ j) := h1
    _ = 4 * (#T * 4 ^ j) := by ring
    _ ≤ 4 * (2 * #(A + A) ^ 2) := Nat.mul_le_mul_left _ h5
    _ = 8 * #(A + A) ^ 2 := by ring

/-- **Solymosi's sum–ratio estimate**: for a finite set `A` of positive reals,
`|A|⁴ ≤ 8 (⌊log₂ |A|⌋ + 1) |A / A| |A + A|²`. -/
theorem card_pow_four_le_div (hA : ∀ a ∈ A, 0 < a) :
    #A ^ 4 ≤ 8 * (Nat.log 2 #A + 1) * #(A / A) * #(A + A) ^ 2 := by
  have hR : #(R A) ≤ #(A / A) := by
    refine card_le_card fun l hl => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hl
    rw [mem_product] at hp
    exact div_mem_div hp.2 hp.1
  have hcs := sq_sum_le_card_mul_sum_sq (s := R A) (f := fun l => r A l)
  rw [sum_r hA, ← pow_mul] at hcs
  calc #A ^ 4 ≤ #(R A) * ∑ l ∈ R A, r A l ^ 2 := hcs
    _ ≤ #(A / A) * (8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2) :=
        Nat.mul_le_mul hR (energy_le hA)
    _ = 8 * (Nat.log 2 #A + 1) * #(A / A) * #(A + A) ^ 2 := by ring

/-- Solutions of `a d = b c` in `A`. -/
noncomputable def Q (A : Finset ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | p.1.1 * p.2.2 = p.1.2 * p.2.1}

/-- The number of representations `t = a d`. -/
noncomputable def s (A : Finset ℝ) (t : ℝ) : ℕ := #{q ∈ A ×ˢ A | q.1 * q.2 = t}

lemma card_Q_eq_energy (hA : ∀ a ∈ A, 0 < a) : #(Q A) = ∑ l ∈ R A, r A l ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p => p.1.2 / p.1.1) (t := R A) (fun p hp => by
    rw [mem_coe, Q, mem_filter, mem_product] at hp
    exact mem_coe.mpr (mem_image_of_mem _ hp.1.1))]
  refine sum_congr rfl fun l _ => ?_
  rw [sq, r, ← card_product]
  refine card_nbij' (fun p => (p.1.1, p.2.1)) (fun q => ((q.1, l * q.1), (q.2, l * q.2)))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Q, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨ha, hb⟩, hc, hd⟩, hq⟩, hl⟩ := hp
    have ha0 := (hA _ ha).ne'
    have hb' : p.1.2 = l * p.1.1 := by rw [← hl, div_mul_cancel₀ _ ha0]
    have hd' : p.2.2 = l * p.2.1 := by
      rw [← hl, div_mul_eq_mul_div, ← hq, mul_comm, mul_div_assoc, div_self ha0, mul_one]
    simp only [coe_product, L, coe_filter, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨ha, hb' ▸ hb⟩, hc, hd' ▸ hd⟩
  · intro q hq
    simp only [coe_product, L, coe_filter, Set.mem_prod, Set.mem_ofPred_eq] at hq
    simp only [Q, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq]
    refine ⟨⟨⟨⟨hq.1.1, hq.1.2⟩, hq.2.1, hq.2.2⟩, by ring⟩, ?_⟩
    rw [mul_div_assoc, div_self (hA _ hq.1.1).ne', mul_one]
  · intro p hp
    simp only [Q, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨ha, -⟩, -, -⟩, hq⟩, hl⟩ := hp
    have ha0 := (hA _ ha).ne'
    have hb' : p.1.2 = l * p.1.1 := by rw [← hl, div_mul_cancel₀ _ ha0]
    have hd' : p.2.2 = l * p.2.1 := by
      rw [← hl, div_mul_eq_mul_div, ← hq, mul_comm, mul_div_assoc, div_self ha0, mul_one]
    simp only
    rw [← hb', ← hd']
  · intro q _; rfl

lemma card_Q_eq_sum_s : #(Q A) = ∑ t ∈ A * A, s A t ^ 2 := by
  rw [card_eq_sum_card_fiberwise (f := fun p => p.1.1 * p.2.2) (t := A * A) (fun p hp => by
    rw [mem_coe, Q, mem_filter, mem_product, mem_product, mem_product] at hp
    exact mem_coe.mpr (mul_mem_mul hp.1.1.1 hp.1.2.2))]
  refine sum_congr rfl fun t _ => ?_
  rw [sq, s, ← card_product]
  refine card_nbij' (fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1)))
    (fun q => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Q, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq] at hp
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_product]
    obtain ⟨⟨⟨⟨ha, hb⟩, hc, hd⟩, hq⟩, ht⟩ := hp
    exact ⟨⟨⟨ha, hd⟩, ht⟩, ⟨hb, hc⟩, hq ▸ ht⟩
  · intro q hq
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_product] at hq
    simp only [Q, coe_filter, mem_filter, mem_product, Set.mem_ofPred_eq]
    obtain ⟨⟨⟨ha, hd⟩, ht⟩, ⟨hb, hc⟩, ht'⟩ := hq
    exact ⟨⟨⟨⟨ha, hb⟩, hc, hd⟩, ht.trans ht'.symm⟩, ht⟩
  · intro p _; rfl
  · intro q _; rfl

lemma sum_s : ∑ t ∈ A * A, s A t = #A ^ 2 := by
  rw [sq, ← card_product, card_eq_sum_card_fiberwise (f := fun q => q.1 * q.2) (t := A * A)
    (fun q hq => by rw [mem_coe, mem_product] at hq; exact mem_coe.mpr (mul_mem_mul hq.1 hq.2))]
  rfl

/-- **Solymosi's sum–product estimate**: for a finite set `A` of positive reals,
`|A|⁴ ≤ 8 (⌊log₂ |A|⌋ + 1) |A · A| |A + A|²`; in particular
`max(|A + A|, |A · A|) ≥ c |A|^{4/3} / log^{1/3} |A|`. -/
theorem card_pow_four_le (hA : ∀ a ∈ A, 0 < a) :
    #A ^ 4 ≤ 8 * (Nat.log 2 #A + 1) * #(A * A) * #(A + A) ^ 2 := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := A * A) (f := fun t => s A t)
  rw [sum_s, ← pow_mul, ← card_Q_eq_sum_s, card_Q_eq_energy hA] at hcs
  calc #A ^ 4 ≤ #(A * A) * ∑ l ∈ R A, r A l ^ 2 := hcs
    _ ≤ #(A * A) * (8 * (Nat.log 2 #A + 1) * #(A + A) ^ 2) :=
        Nat.mul_le_mul_left _ (energy_le hA)
    _ = 8 * (Nat.log 2 #A + 1) * #(A * A) * #(A + A) ^ 2 := by ring

end Solymosi
