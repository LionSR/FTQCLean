/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RingParity

/-!
# Sums of local functions on many rings

The bits are those of rings `k : κ`, each with the places `P`, and further bits `ρ`. Let `f` be, for
fixed further bits, a sum of functions `F r k` of one ring each, which are sums of functions of two
adjacent blocks. Then the correlation of `f` with the parity of independent uniform logical bits of
the rings is at most `(1 - η)^|κ|`, with `η = (p / (1-p) / 2)^(2B) / 4` (`abs_correlation_le`).
-/

open Finset

namespace RingParity

/-- The sign `(-1)^a`. -/
def sgn (a : F2) : ℝ := if a = 0 then 1 else -1

theorem sgn_add (a b : F2) : sgn (a + b) = sgn a * sgn b := by
  have h : ∀ a b : F2, (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by decide
  unfold sgn
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [h, ha, hb]

theorem abs_sgn (a : F2) : |sgn a| = 1 := by unfold sgn; split_ifs <;> simp

theorem sgn_sum {ι : Type*} (s : Finset ι) (g : ι → F2) :
    sgn (∑ i ∈ s, g i) = ∏ i ∈ s, sgn (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sgn_add, ih]

variable {P : Type*} [Fintype P] [DecidableEq P] {m : ℕ} [NeZero m] {blk : P → ZMod (3 * m)}

/-- The correlation on one ring, with the logical bit summed over. -/
theorem abs_ring_le {F : (P → F2) → F2} (hF : IsLocalSum blk F) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ 1 / 2) {B : ℕ} (hB : ∀ j, #(univ.filter fun x => blk x = j) ≤ B) :
    |∑ a : F2 × (P → F2), weight p a.2 * sgn (F (fun x => a.2 x + a.1) + a.1)| ≤
      2 * (1 - (p / (1 - p) / 2) ^ (2 * B) / 4) := by
  classical
  set η := (p / (1 - p) / 2) ^ (2 * B) / 4
  set A : F2 → ℝ := fun a => ∑ s : F2, ∑ y : P → F2 with F (fun x => y x + s) + s = a, weight p y
  have h0 : η ≤ A 0 := by have := mass_ge hF hp0 hp hB 0; convert this
  have h1 : η ≤ A 1 := by have := mass_ge hF hp0 hp hB 1; convert this
  have hsplit : ∀ s : F2, ∑ y : P → F2, weight p y =
      ∑ y : P → F2 with F (fun x => y x + s) + s = 0, weight p y +
        ∑ y : P → F2 with F (fun x => y x + s) + s = 1, weight p y := by
    intro s
    rw [← sum_filter_add_sum_filter_not univ (fun y : P → F2 => F (fun x => y x + s) + s = 0)]
    congr 1
    refine sum_congr (filter_congr fun y _ => ?_) fun _ _ => rfl
    generalize F (fun x => y x + s) + s = b
    revert b; decide
  have hA : A 0 + A 1 = 2 := by
    rw [← sum_add_distrib, sum_congr rfl fun s _ => (hsplit s).symm]
    simp [sum_weight, F2, ZMod.card]
  have hT : ∑ a : F2 × (P → F2), weight p a.2 * sgn (F (fun x => a.2 x + a.1) + a.1) =
      A 0 - A 1 := by
    rw [Fintype.sum_prod_type, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_filter_add_sum_filter_not univ (fun y : P → F2 => F (fun x => y x + s) + s = 0),
      sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun y hy => ?_
      rw [(mem_filter.1 hy).2]; simp [sgn]
    · refine sum_congr (filter_congr fun y _ => ?_) fun y hy => ?_
      · generalize F (fun x => y x + s) + s = b
        revert b; decide
      · rw [(mem_filter.1 hy).2]; simp [sgn]
  rw [hT, abs_le]
  constructor <;> linarith

variable {κ ρ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

/-- **The correlation decays exponentially in the number of rings.** -/
theorem abs_correlation_le {F : (ρ → F2) → κ → (P → F2) → F2}
    (hF : ∀ r k, IsLocalSum blk (F r k)) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) {B : ℕ}
    (hB : ∀ j, #(univ.filter fun x => blk x = j) ≤ B) :
    |∑ S : κ → F2, ∑ Y : κ → P → F2, ∑ r : ρ → F2, (∏ k, weight p (Y k)) * weight p r *
        sgn (∑ k, F r k (fun x => Y k x + S k) + ∑ k, S k)| ≤
      (2 * (1 - (p / (1 - p) / 2) ^ (2 * B) / 4)) ^ Fintype.card κ := by
  set β := 2 * (1 - (p / (1 - p) / 2) ^ (2 * B) / 4)
  set t : (ρ → F2) → κ → ℝ := fun r k =>
    ∑ a : F2 × (P → F2), weight p a.2 * sgn (F r k (fun x => a.2 x + a.1) + a.1) with ht
  have hprod : ∀ r, ∏ k, t r k = ∑ S : κ → F2, ∑ Y : κ → P → F2,
      (∏ k, weight p (Y k)) * sgn (∑ k, F r k (fun x => Y k x + S k) + ∑ k, S k) := by
    intro r
    simp only [ht]
    rw [Fintype.prod_sum, ← Fintype.sum_prod_type',
      ← (Equiv.arrowProdEquivProdArrow κ (fun _ => F2) fun _ => P → F2).symm.sum_comp]
    refine sum_congr rfl fun A _ => ?_
    rw [prod_mul_distrib, ← sgn_sum, sum_add_distrib]
    rfl
  have hsum : ∑ S : κ → F2, ∑ Y : κ → P → F2, ∑ r : ρ → F2,
      (∏ k, weight p (Y k)) * weight p r *
        sgn (∑ k, F r k (fun x => Y k x + S k) + ∑ k, S k) = ∑ r, weight p r * ∏ k, t r k := by
    rw [sum_congr rfl fun S _ => sum_comm, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [hprod, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun Y _ => by ring
  rw [hsum]
  calc |∑ r, weight p r * ∏ k, t r k| ≤ ∑ r, |weight p r * ∏ k, t r k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : ρ → F2, weight p r * β ^ Fintype.card κ := by
        refine sum_le_sum fun r _ => ?_
        have hw := weight_nonneg hp0.le (by linarith) r
        rw [abs_mul, abs_of_nonneg hw, abs_prod]
        refine mul_le_mul_of_nonneg_left ?_ hw
        rw [← Finset.card_univ, ← prod_const]
        exact prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => abs_ring_le (hF r k) hp0 hp hB
    _ = β ^ Fintype.card κ := by rw [← sum_mul, sum_weight, one_mul]

end RingParity
