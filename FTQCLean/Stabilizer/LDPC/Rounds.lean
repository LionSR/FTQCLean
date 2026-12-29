/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.FixedSites
import FTQCLean.Stabilizer.LDPC.Shortening
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Log

/-!
# How many layers of shortening suffice?

Removing a row together with a site creates slack in the final incidence
inequality. Allow the number of remaining sites with unit syndromes to exceed the
initial tolerance by a multiple of the number of sites already removed. If
this test fails and the multiple is positive, the next layer makes the
accumulated savings grow geometrically. Thus logarithmically many layers in the inverse tolerance
suffice when the check weight is at least four.
-/

open Finset

namespace CheckWeight

variable {w a q t e : ℕ}

/-- Numerator of the accumulated savings with denominator w to the power t. -/
def savings (w a : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => w * savings w a t + (w + a) ^ t

theorem savings_eq (w a t : ℕ) : a * savings w a t + w ^ t = (w + a) ^ t := by
  induction t with
  | zero => simp [savings]
  | succ t ih =>
    rw [savings, pow_succ, pow_succ]
    linarith only [congrArg (w * ·) ih]

theorem savings_ge (w a t : ℕ) : t * w ^ t ≤ w * savings w a t := by
  induction t with
  | zero => simp [savings]
  | succ t ih =>
    rw [savings, pow_succ]
    have h := Nat.pow_le_pow_left (Nat.le_add_right w a) t
    linarith only [Nat.mul_le_mul_left w ih, Nat.mul_le_mul_left w h]

/-- A uniform linear schedule, valid even with zero slack. -/
theorem savings_linear (hw : 0 < w) (a q : ℕ) :
    q * w ^ (w * q) ≤ savings w a (w * q) := by
  apply Nat.le_of_mul_le_mul_left _ hw
  rw [← mul_assoc]
  exact savings_ge _ _ _

theorem pow_doubling (hw : 0 < w) (he : w ≤ e * a) : 2 * w ^ e ≤ (w + a) ^ e := by
  have h : w ^ e ≤ a * savings w a e := by
    apply Nat.le_of_mul_le_mul_left _ hw
    linarith only [Nat.mul_le_mul_right (w ^ e) he, Nat.mul_le_mul_left a (savings_ge w a e)]
  rw [← savings_eq]
  omega

/-- A power estimate used both for shortening and for the Moore bound. -/
theorem pow_growth (hw : 0 < w) (he : w ≤ e * a) (n : ℕ) :
    w ^ (e * (Nat.log 2 n + 1)) * n < (w + a) ^ (e * (Nat.log 2 n + 1)) := by
  rw [pow_mul, pow_mul]
  have h := Nat.pow_le_pow_left (pow_doubling hw he) (Nat.log 2 n + 1)
  rw [mul_pow, mul_comm] at h
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) (by positivity)) h

/-- A logarithmic schedule in the inverse tolerance q. -/
theorem savings_log (hw : 0 < w) (he : w ≤ e * a) (q : ℕ) :
    q * w ^ (e * (Nat.log 2 (a * q + 1) + 1)) ≤
      savings w a (e * (Nat.log 2 (a * q + 1) + 1)) := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h] at he; omega
  have h := pow_growth hw he (a * q + 1)
  rw [← savings_eq] at h
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [h]

namespace WeightedChecks

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l T N : ℕ} (C : WeightedChecks ι w l)

private theorem layers (hw : 2 ≤ w) (hT : T ≤ l) (hN : C.n ≤ N)
    (hs : w ^ t * (q * N) ≤ (w + a) ^ t * (q * (N - C.n)) + savings w a t * N) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.total ≤ (w - 1) ^ t * C.total ∧
      (∀ i ∈ B.low T, Full B.g i) ∧ q * (B.singletons T).card ≤ a * (q * (N - B.n)) + N := by
  induction t generalizing C with
  | zero =>
    have hz : q * C.n = 0 := by
      simp only [savings, pow_zero, one_mul, zero_mul, add_zero] at hs
      have he := congrArg (q * ·) (Nat.sub_add_cancel hN)
      rw [mul_add] at he
      omega
    obtain ⟨B, hB, ht, h⟩ := C.clean hT
    have hb : (B.singletons T).card ≤ C.n :=
      (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans hB.sites
    have := Nat.mul_le_mul_left q hb
    exact ⟨B, hB, by simp [ht], h, by omega⟩
  | succ t ih =>
    obtain ⟨B, hB, ht, h⟩ := C.clean hT
    by_cases hgood : q * (B.singletons T).card ≤ a * (q * (N - B.n)) + N
    · refine ⟨B, hB, ?_, h, hgood⟩
      rw [ht]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    obtain ⟨F, hF, hn, hc⟩ := B.shorten_singletons hw T
    have hFN := hF.sites.trans (hB.sites.trans hN)
    have hstep : (w + a) * (q * (N - C.n)) + N ≤ w * (q * (N - F.n)) := by
      have hle := Nat.mul_le_mul_left q (Nat.sub_le_sub_left hB.sites N)
      have he : N - F.n = N - B.n + (B.n - F.n) := by
        have := hB.sites.trans hN
        have := hF.sites
        omega
      have he' := Nat.sub_add_cancel hF.sites
      rw [he, mul_add q, mul_add w]
      linarith only [Nat.mul_le_mul_left (w + a) hle, not_le.1 hgood,
        Nat.mul_le_mul_left q hn, congrArg (fun x => w * (q * x)) he']
    have hs' : w ^ t * (q * N) ≤ (w + a) ^ t * (q * (N - F.n)) + savings w a t * N := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < w by omega)
      rw [savings, pow_succ, pow_succ] at hs
      linarith only [hs, Nat.mul_le_mul_left ((w + a) ^ t) hstep]
    obtain ⟨D, hD, hd, hf, hp⟩ := ih F hFN hs'
    refine ⟨D, (hB.trans hF).trans hD, hd.trans ?_, hf, hp⟩
    rw [pow_succ, mul_assoc, ← ht]
    exact Nat.mul_le_mul_left _ hc

/-- After at most t rounds, all low-cost sites have full local rank. Unit-syndrome
exceptions are controlled by the original site count and the number removed. -/
theorem reduce (hw : 2 ≤ w) (hT : T ≤ l) (hs : q * w ^ t ≤ savings w a t) :
    ∃ B : WeightedChecks ι w l, C.Shortens B ∧ B.total ≤ (w - 1) ^ t * C.total ∧
      (∀ i ∈ B.low T, Full B.g i) ∧ q * (B.singletons T).card ≤ a * (q * (C.n - B.n)) + C.n := by
  refine C.layers hw hT le_rfl ?_
  rw [Nat.sub_self, mul_zero, mul_zero, zero_add, ← mul_assoc, mul_comm (w ^ t)]
  exact Nat.mul_le_mul_right _ hs

end WeightedChecks

end CheckWeight
