/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Tolerance
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Charge

/-!
# Physical charges after choosing the integer exponent
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {c k v w d b n : ℕ} {ε : ℝ}

open PhysicalClock

def premium (c : ℕ) : ℝ := 180 * (c + 1 : ℝ)

theorem scale_log (c : ℕ) (hv : 0 < v) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    (scale c k v : ℝ) ≤ premium c * Entrance.logSize v ε := by
  have hp := precision_bound hv he
  rw [bitCount] at hp
  push_cast at hp
  have h₁ : 1 ≤ 20 * Entrance.logSize v ε := by
    linarith [Nat.cast_nonneg (α := ℝ) (Program.request ε), Nat.cast_nonneg (α := ℝ) v.size]
  have hn : (scale c k v : ℝ) ≤
      2 * targetBits c k v + 1 := by
    exact_mod_cast pow_two_size (targetBits c k v)
  unfold targetBits at hn
  push_cast at hn
  unfold premium
  linarith [show (k : ℝ) ≤ Program.request ε by exact_mod_cast hk,
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (c : ℝ) by positivity),
    Nat.cast_nonneg (α := ℝ) c]

theorem charge_log (c : ℕ) (hv : 0 < v) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    Entrance.logSize v (reserve c k v) ≤ premium c * Entrance.logSize v ε := by
  apply le_trans _ (scale_log c hv he hk)
  rw [Entrance.logSize, min_eq_left (reserve_half _ _ _),
    Real.log_div (by positivity) (reserve_pos _ _ _).ne', reserve_log]
  linarith [Real.log_le_log (by positivity : 0 < (v : ℝ))
    (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)), Real.log_two_gt_d9]

def raiseCharge (c : ℕ) (P : Entrance.Polylog) : Entrance.Polylog :=
  ⟨P.factor * premium c ^ P.degree, P.degree,
    mul_pos P.pos (pow_pos (by unfold premium; positivity) _), P.degree_pos⟩

theorem charge_bound (c : ℕ) (P : Entrance.Polylog) (hv : 0 < v)
    (he : 0 < ε) (hk : k ≤ Program.request ε) :
    P.cost v (reserve c k v) ≤ (raiseCharge c P).cost v ε := by
  let e := reserve c k v
  have hp : 0 ≤ Entrance.logSize v e := by
    have h₀ : 1 ≤ (v : ℝ) := by exact_mod_cast hv
    have he' : 0 < e := reserve_pos _ _ _
    rw [Entrance.logSize, min_eq_left (show e ≤ 1 / 2 from reserve_half _ _ _)]
    exact Real.log_nonneg ((le_div_iff₀ he').mpr (by
      have hh : e ≤ 1 / 2 := reserve_half _ _ _
      linarith))
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp (charge_log c hv he hk) P.degree) P.pos.le
  rw [mul_pow, ← mul_assoc] at h
  exact h

def adjusted (c : ℕ) (C : Entrance.Budget) : Entrance.Budget :=
  ⟨raiseCharge c C.space, raiseCharge c C.time, raiseCharge c C.size⟩

theorem bill {Q T A B C D : Ports} {G : Alphabet Q} {H : Alphabet T} {I J : Type}
    {u : Net G J A B} {v : Net H I C D} {Y : Entrance.Budget}
    (h : Y.Holds u v n (reserve c k u.events.length)) (he : 0 < ε) (hk : k ≤ Program.request ε) :
    (adjusted c Y).Holds u v n ε :=
  ⟨h.space.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity)),
    h.time.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity)),
    h.size.trans (mul_le_mul_of_nonneg_left (charge_bound c _ u.events_pos he hk) (by positivity))⟩

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
