/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Interpolation between binary Hamming ball volumes

The integer points in the estimate below are those of the ball case of
Harper's vertex isoperimetric theorem (1966), see also MIT 18.226 (2022),
Theorem 9.4.3. We prove the numerical induction needed to extend this
case to arbitrary subspaces of qubits. The two sections in that proof
are linear spaces and their sizes are their dimensions.

The inequality at an intermediate size is obtained by linear interpolation
between successive volumes. Log concavity of the binomial coefficients
makes the interpolated bound concave across each junction.
-/

namespace Reliability.Harper

/-- Number of binary strings of weight strictly below k. -/
def below (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => hammingBallCard 2 n k

/-- Include a fraction t of the next shell. -/
def volume (n k : ℕ) (t : ℚ) : ℚ := below n k + t * n.choose k

/-- Expanding x dimensions by the single-site errors on n qubits
produces at least y₀ dimensions whenever the rule here gives y₀. -/
def Expands (n x y : ℕ) : Prop :=
  0 < x → ∀ (k : ℕ) (t : ℚ), 0 ≤ t → t ≤ 1 → volume n k t ≤ x → volume n (k + 1) t ≤ y

variable {n k x y X Y : ℕ} {t : ℚ}

theorem Expands.ball (h : Expands n x y) (hx : hammingBallCard 2 n k ≤ x) :
    hammingBallCard 2 n (k + 1) ≤ y := by
  have hp := (hammingBallCard_pos 2 n k).trans_le hx
  simpa [volume, below] using h hp (k + 1) 0 le_rfl zero_le_one (by simpa [volume, below])

theorem below_succ (n k : ℕ) : below n (k + 1) = below n k + n.choose k := by
  cases k with
  | zero => simp [below]
  | succ k => simp [below, hammingBallCard_succ]

theorem volume_succ (n k : ℕ) (t : ℚ) :
    volume (n + 1) (k + 1) t = volume n k t + volume n (k + 1) t := by
  have hb : below (n + 1) (k + 1) = below n k + below n (k + 1) := by
    induction k with
    | zero => simp [below]
    | succ k ih =>
      rw [below_succ (n + 1), ih, Nat.choose_succ_succ', Nat.cast_add,
        below_succ n (k + 1), below_succ n k]
      ring
  unfold volume
  rw [hb, Nat.choose_succ_succ', Nat.cast_add]
  ring

private theorem concavity (n k : ℕ) :
    (n.choose k : ℚ) * n.choose (k + 2) ≤ n.choose (k + 1) * (n.choose (k + 1) : ℚ) := by
  have h : n.choose k * n.choose (k + 2) ≤ n.choose (k + 1) * n.choose (k + 1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    calc
      _ = n.choose k * (n.choose (k + 2) * (k + 1)) := Nat.mul_assoc _ _ _
      _ ≤ n.choose k * (n.choose (k + 2) * (k + 2)) := by gcongr; omega
      _ = n.choose k * (n.choose (k + 1) * (n - (k + 1))) := by
        rw [Nat.choose_succ_right_eq n (k + 1)]
      _ ≤ n.choose k * (n.choose (k + 1) * (n - k)) := by gcongr; omega
      _ = _ := by rw [Nat.mul_left_comm, Nat.mul_assoc (n.choose (k + 1)),
        Nat.choose_succ_right_eq]
  exact_mod_cast h

private theorem Expands.adjacent (h : Expands n x X) (hx : 0 < x) (k : ℕ)
    (u v : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hm : below n (k + 1) + (u * n.choose (k + 1) - v * n.choose k) ≤ x) :
    below n (k + 2) + (u * n.choose (k + 2) - v * n.choose (k + 1)) ≤ X := by
  let a : ℚ := n.choose k
  let b : ℚ := n.choose (k + 1)
  let c : ℚ := n.choose (k + 2)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hlog : a * c ≤ b * b := concavity n k
  let z := u * b - v * a
  change below n (k + 1) + z ≤ x at hm
  change below n (k + 2) + (u * c - v * b) ≤ X
  rcases le_or_gt 0 z with hz | hz
  · by_cases hb0 : b = 0
    · have hzero : n.choose (k + 1) = 0 := by unfold b at hb0; exact_mod_cast hb0
      have hc0 : c = 0 := by
        unfold c
        rw [Nat.choose_eq_zero_of_lt (by have := Nat.choose_eq_zero_iff.mp hzero; omega)]
        simp
      have hh := h hx (k + 1) 0 le_rfl zero_le_one (by simp [volume]; linarith)
      simpa [volume, hc0, hb0] using hh
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hle : z / b ≤ 1 := (div_le_one hb').mpr (by
      unfold z
      nlinarith only [mul_nonneg hv ha, mul_le_mul_of_nonneg_right hu' hb])
    have hh := h hx (k + 1) (z / b) (div_nonneg hz hb) hle (by
      change below n (k + 1) + z / b * b ≤ x
      rwa [div_mul_cancel₀ _ hb0])
    change below n (k + 2) + z / b * c ≤ X at hh
    suffices u * c - v * b ≤ z / b * c from (add_le_add_right this _).trans hh
    rw [div_mul_eq_mul_div, le_div_iff₀ hb']
    unfold z
    linarith only [mul_le_mul_of_nonneg_left hlog hv]
  · have ha' : 0 < a := by
      by_contra! hle
      unfold z at hz
      nlinarith only [hz, mul_nonneg hu hb, mul_nonpos_of_nonneg_of_nonpos hv hle]
    have ht : 0 ≤ 1 + z / a := by
      have hl : -1 ≤ z / a := (le_div_iff₀ ha').mpr (by
        unfold z
        nlinarith only [mul_nonneg hu hb, mul_le_mul_of_nonneg_right hv' ha])
      linarith
    have ht' : 1 + z / a ≤ 1 := by linarith [div_nonpos_of_nonpos_of_nonneg hz.le ha]
    have hh := h hx k (1 + z / a) ht ht' (by
      change below n k + (1 + z / a) * a ≤ x
      rw [below_succ n k] at hm
      rw [add_mul, one_mul, div_mul_cancel₀ _ ha'.ne']
      exact (add_assoc _ _ _).symm.le.trans hm)
    change below n (k + 1) + (1 + z / a) * b ≤ X at hh
    have ht'' : u * c - v * b ≤ z / a * b := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha']
      unfold z
      linarith only [mul_le_mul_of_nonneg_left hlog hu]
    rw [below_succ n (k + 1)]
    change below n (k + 1) + b + (u * c - v * b) ≤ X
    linarith only [ht'', hh]

private theorem Expands.segment (h : Expands n x X) (hx : 0 < x)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {r : ℚ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : r * volume n (k + 1) t + (1 - r) * volume n k t ≤ x) :
    r * volume n (k + 2) t + (1 - r) * volume n (k + 1) t ≤ X := by
  have he (j : ℕ) :
      r * volume n (j + 1) t + (1 - r) * volume n j t =
        below n (j + 1) + (r * t * n.choose (j + 1) - (1 - r) * (1 - t) * n.choose j) := by
    unfold volume
    rw [below_succ n j]
    ring
  rw [he] at hm ⊢
  exact h.adjacent hx k _ _ (mul_nonneg hr ht) ((mul_le_of_le_one_left ht hr').trans ht')
    (mul_nonneg (by linarith) (by linarith)) ((mul_le_of_le_one_left (by linarith : 0 ≤ 1 - t)
      (by linarith : 1 - r ≤ 1)).trans (by linarith)) hm

private theorem combine_ordered (hx : Expands n x X) (hy : Expands n y Y)
    (hxy : y ≤ x) (hY : x ≤ Y) : Expands (n + 1) (x + y) (X + Y) := by
  intro hp
  have hx' : 0 < x := by omega
  have hstep (k : ℕ) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hm : volume (n + 1) (k + 1) t ≤ ↑(x + y)) :
      volume (n + 1) (k + 2) t ≤ ↑(X + Y) := by
    rw [volume_succ, Nat.cast_add] at hm ⊢
    let a := volume n k t
    let b := volume n (k + 1) t
    change a + b ≤ ↑x + ↑y at hm
    by_cases hbx : b ≤ x
    · rw [add_comm (X : ℚ)]
      exact add_le_add (hbx.trans (by exact_mod_cast hY)) (hx hx' _ _ ht ht' hbx)
    have hxb : (x : ℚ) < b := not_le.mp hbx
    have h0 : 0 ≤ a := by
      unfold a volume
      cases k <;> rw [below] <;> positivity
    have hy' : 0 < y := by
      have hy0 : (0 : ℚ) < y := by linarith
      exact_mod_cast hy0
    have hax : a ≤ x := by linarith [show (y : ℚ) ≤ x by exact_mod_cast hxy]
    have hba := sub_pos.mpr (hax.trans_lt hxb)
    let r := ((x : ℚ) - a) / (b - a)
    have hr : 0 ≤ r := div_nonneg (by linarith) hba.le
    have hr' : r ≤ 1 := (div_le_one hba).mpr (by linarith)
    have he : r * (b - a) = (x : ℚ) - a := div_mul_cancel₀ _ hba.ne'
    have h₀ : r * b + (1 - r) * a ≤ x := by linarith only [he]
    have h₁ : (1 - r) * b + (1 - (1 - r)) * a ≤ y := by linarith only [hm, he]
    have hu := hx.segment hx' ht ht' hr hr' h₀
    have hv := hy.segment hy' ht ht' (by linarith : 0 ≤ 1 - r) (by linarith) h₁
    linarith only [hu, hv]
  intro k t ht ht' hm
  cases k with
  | succ k => exact hstep k t ht ht' hm
  | zero =>
    have hu := hstep 0 0 le_rfl zero_le_one (by
      simpa [volume, below] using (show (1 : ℚ) ≤ ↑(x + y) by exact_mod_cast hp))
    have ht'' : volume (n + 1) 1 t ≤ volume (n + 1) 2 0 := by
      rw [volume, volume, below_succ (n + 1) 1, zero_mul, add_zero]
      exact add_le_add_right (mul_le_of_le_one_left (by positivity) ht') _
    exact ht''.trans hu

/-- The two sections contain their own neighborhoods and at least the
dimensions of the opposite input sections. -/
theorem combine (hx : Expands n x X) (hy : Expands n y Y) (hX : y ≤ X) (hY : x ≤ Y) :
    Expands (n + 1) (x + y) (X + Y) := by
  rcases le_total y x with h | h
  · exact combine_ordered hx hy h hY
  · rw [Nat.add_comm x, Nat.add_comm X]
    exact combine_ordered hy hx h hX

theorem base (h : x ≤ y) : Expands 0 x y := by
  intro hx k t _ _
  have he : below 0 (k + 1) = 1 := by
    induction k with
    | zero => simp [below]
    | succ k ih => rw [below_succ, ih]; simp
  intro _
  simpa [volume, he] using (show (1 : ℚ) ≤ y by exact_mod_cast hx.trans_le h)

end Reliability.Harper
