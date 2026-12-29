/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.MixedCount
import Mathlib.Data.Nat.Log

/-!
# A classical bound with one or two coordinates per site

Average the incidence inequality before and after eliminating unit directions.
The saving from each deleted row covers the unit-direction penalty in the
earlier inequality. Each round therefore halves the remaining error term.
-/

open Finset

namespace CheckWeight.Frame

private theorem average {A B P N n R r K k u X : ℕ}
    (hN : n + u = N) (hR : r + u = R) (hk : k ≤ K) (hslack : A + X ≤ B)
    (hnow : A * N ≤ B * R + K + X * u)
    (hnext : P * (A * n) ≤ P * (B * r + k) + X * n) :
    P * 2 * (A * N) ≤ P * 2 * (B * R + K) + X * N := by
  subst N R
  linarith only [Nat.mul_le_mul_left P hnow, hnext, Nat.mul_le_mul_left P hk,
    Nat.mul_le_mul_left (P * u) hslack, Nat.zero_le (X * u)]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {q w b m T H l t : ℕ} {F : Frame ι} {g : κ → Symp ι F2} {c : ι → ℕ}

omit [DecidableEq ι] in
private theorem high_le (hw : 0 < w) (ht : 0 < T)
    (hc : q * w ^ t * ∑ i, c i ≤ T * H) :
    q * (univ.filter fun i => T < c i).card ≤ H := by
  have he : T * (univ.filter fun i => T < c i).card ≤ ∑ i, c i := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact (sum_le_sum fun _ hi => (mem_filter.1 hi).2.le).trans (sum_le_sum_of_subset
      (subset_univ _))
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left q he).trans
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right q (pow_pos hw t))).trans hc)

private def slack (q b r p H : ℕ) : ℕ := 2 * (r + q + 1) + 2 * q * b * p + 12 * H

private theorem Safe.iterate (h : F.Safe g c l) (hw : 4 ≤ w) (hb : b ≤ 1)
    (hg : ∀ j, Symp.weight (g j) ≤ w) (ht : 0 < T)
    (hl : (2 * m + 1) * T ≤ l) (hT : 2 * T ≤ l)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hc : q * w ^ t * ∑ i, c i ≤ T * H) :
    2 ^ t * (q * (5 + b) * F.points.card) ≤
      2 ^ t * (q * (2 * (w + 1)) * Fintype.card κ +
        slack q b (Fintype.card κ) (tricolored g).card H) + 4 * q * F.points.card := by
  induction t generalizing κ F c with
  | zero =>
    have hs : (F.singles g c T).card ≤ F.points.card := by
      obtain ⟨E, _, _, he, _⟩ := h.step hT (by omega : 0 < w) hg
      omega
    rw [pow_zero, one_mul, one_mul]
    unfold slack
    linarith only [h.count hb hg hl hm, high_le (by omega : 0 < w) ht hc,
      Nat.mul_le_mul_left (4 * q) hs]
  | succ t ih =>
    obtain ⟨E, J, c', hn, hr, hc', he⟩ := h.step hT (by omega : 0 < w) hg
    have hJ := card_le_univ J
    have hj : q ^ m * (Fintype.card (↥J) + 1) < (q + 1) ^ m := by
      rw [Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hJ _)) hm
    have hcost : q * w ^ t * ∑ i, c' i ≤ T * H := by
      rw [pow_succ, ← mul_assoc q, mul_assoc (q * w ^ t)] at hc
      exact (Nat.mul_le_mul_left _ hc').trans hc
    have hx := ih he (fun j => hg j) hj hcost
    rw [Fintype.card_coe] at hx
    have htri : tricolored (rows g J) ⊆ tricolored g :=
      tricolored_mono g fun _ j _ => ⟨j.val, rfl⟩
    have hk : slack q b J.card (tricolored (rows g J)).card H ≤
        slack q b (Fintype.card κ) (tricolored g).card H := by
      unfold slack
      gcongr
    rw [pow_succ]
    refine average hn hr hk ?_ ?_ hx
    · rw [mul_comm 4 q, ← mul_add]
      exact Nat.mul_le_mul_left q (by omega)
    unfold slack
    linarith only [h.count hb hg hl hm, high_le (by omega : 0 < w) ht hc]

/-- Site-cost budget needed to eliminate the unit penalty in the mixed problem. -/
def innerCost (w q : ℕ) := q * w ^ (Nat.log 2 q + 1)

/-- **Mixed classical bound.** For an injective short-error test on an arbitrary
combination of local lines and planes, the coefficient of the coordinate count
is five in general and six with a penalty for three-label sites. -/
theorem Clear.mixed (h : F.Clear g l) (hw : 4 ≤ w) (hb : b ≤ 1)
    (hg : ∀ j, Symp.weight (g j) ≤ w) (hq : 0 < q) (hm' : 0 < m)
    (hl : (2 * m + 1) * innerCost w q ≤ l)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    q * ((5 + b) * F.points.card) ≤ q * ((2 * (w + 1)) * Fintype.card κ) +
      2 * (Fintype.card κ + q + 1) + 2 * q * b * (tricolored g).card +
      20 * Fintype.card ι := by
  have ht : 0 < innerCost w q := by unfold innerCost; positivity
  have hT : 2 * innerCost w q ≤ l :=
    (Nat.mul_le_mul_right _ (show 2 ≤ 2 * m + 1 by omega)).trans hl
  let t := Nat.log 2 q + 1
  have hc : q * w ^ t * ∑ _i : ι, 1 ≤ innerCost w q * Fintype.card ι := by
    simp [innerCost, t]
  have he := h.safe.iterate hw hb hg ht hl hT hm hc
  have hsize : F.points.card ≤ 2 * Fintype.card ι := by
    rw [F.points_card]
    exact (sum_le_sum fun i _ => F.cap i).trans
      (by rw [sum_const, card_univ, smul_eq_mul, mul_comm])
  have hpow : q ≤ 2 ^ t := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hrem : 4 * q * F.points.card ≤ 2 ^ t * (8 * Fintype.card ι) := by
    linarith only [Nat.mul_le_mul_left q hsize, Nat.mul_le_mul_right (Fintype.card ι) hpow]
  unfold slack at he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ t by positivity)
  linarith only [he, hrem]

end CheckWeight.Frame
