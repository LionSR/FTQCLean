/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.ExponentialSizing
import FTQCLean.FT.Surface.FowlerCircuit.BlossomPassage

/-!
# Distances and qubit counts for first-passage bounds

For `T+1` rounds, target `2^(-k)`, and an exponential base at least
`num/den > 1`, the integer test is necessary and sufficient for the
*bound* at that base. It makes no claim about the minimum distance
of a physical implementation. Ancilla names in the full circuit and
qubit positions in a single round are counted separately.
-/

namespace FowlerCircuit

namespace Sizing

variable {num den T k d : ℕ}

/-- An integer comparison. `num/den` is the exponential base,
`T+1` is the number of rounds, and the target is `2^(-k)`. -/
def Fits (num den T k d : ℕ) : Prop :=
  2 ≤ d ∧ 10 * (T + 2) * 2 ^ k * d * den ^ d ≤ num ^ d

instance : Decidable (Fits num den T k d) := by unfold Fits; infer_instance

noncomputable def scale (T k : ℕ) : ℝ := 10 * (T + 2) * 2 ^ k

theorem scale_ge (T k : ℕ) : 3 ≤ scale T k := by
  unfold scale
  have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)
  nlinarith [Nat.cast_nonneg (α := ℝ) T]

theorem base_gt (hd : 0 < den) (hn : den < num) : 1 < (num : ℝ) / den := by
  exact (one_lt_div (by positivity)).mpr (by exact_mod_cast hn)

theorem fits_iff (hd : 0 < den) : Fits num den T k d ↔
    ExponentialSizing.Fits (scale T k) ((num : ℝ) / den) d := by
  rw [Fits, ExponentialSizing.Fits, scale, div_pow, le_div_iff₀ (by positivity)]
  norm_cast

/-- Convert the integer test back to a bound on the error of any
circuit whose exponential base is at least `num/den`. -/
theorem Fits.bound (fit : Fits num den T k d) (hd : 0 < den) (hn : den < num)
    {t : ℝ} (ht : (num : ℝ) / den ≤ t) :
    10 * (T + (2 : ℝ)) * d / t ^ d ≤ 1 / 2 ^ k := by
  have ht0 : 0 < t := lt_trans zero_lt_one ((base_gt hd hn).trans_le ht)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht d)
  exact le_trans (le_of_eq (by unfold scale; ring)) ((fits_iff hd).mp fit).2

private theorem exists_fit (hd : 0 < den) (hn : den < num) (T k : ℕ) :
    ∃ d, Fits num den T k d := by
  obtain ⟨d,h⟩ := ExponentialSizing.exists_fit (base_gt hd hn) (scale T k)
  exact ⟨d,(fits_iff hd).mpr h⟩

/-- Least certified distance, computed using natural numbers only. -/
def distance (num den T k : ℕ) (hd : 0 < den) (hn : den < num) : ℕ :=
  Nat.find (exists_fit hd hn T k)

theorem distance_fits (hd : 0 < den) (hn : den < num) (T k : ℕ) :
    Fits num den T k (distance num den T k hd hn) :=
  Nat.find_spec (exists_fit hd hn T k)

theorem distance_min (hd : 0 < den) (hn : den < num) (fit : Fits num den T k d) :
    distance num den T k hd hn ≤ d :=
  Nat.find_min' (exists_fit hd hn T k) fit

/-- Exact minimality by checking just two adjacent integers. -/
theorem distance_eq (hd : 0 < den) (hn : den < num) (fit : Fits num den T k d)
    (prev : ¬ Fits num den T k (d - 1)) : distance num den T k hd hn = d :=
  le_antisymm (distance_min hd hn fit)
    (ExponentialSizing.minimal (scale_ge _ _) (base_gt hd hn) (mt (fits_iff hd).mpr prev)
      ((fits_iff hd).mp (distance_fits hd hn T k)))

/-- **Sharp growth of the minimum certified distance** with the desired
reliability, duration and inverse logarithmic decay rate. -/
theorem distance_bounds (hd : 0 < den) (hn : den < num) (T k : ℕ) :
    let t := (num : ℝ) / den
    let g := Real.log t
    let M := ExponentialSizing.demand (scale T k) t
    let d := distance num den T k hd hn
    max (2 * g) (M + Real.log M) ≤ d * g ∧
      d * g ≤ max (2 * g) (M + Real.log M + Real.log 2 + g) := by
  have hf := distance_fits hd hn T k
  refine ExponentialSizing.distance_bounds (scale_ge _ _) (base_gt hd hn)
    ((fits_iff hd).mp hf) ?_
  intro h
  have := distance_min hd hn ((fits_iff hd).mpr h)
  have := hf.1
  omega

/-- Number of qubit positions of the patch selected by the test. -/
def positions (d : ℕ) := (2 * (d - 1) + 1) ^ 2

theorem positions_eq (d : ℕ) : positions d = Fintype.card (Qubit (d - 1) 0) :=
  (card_qubit_round (d - 1)).symm

theorem positions_mono : Monotone positions := by
  intro i j h
  unfold positions
  gcongr

/-- Minimality transfers to the number of positions. -/
theorem positions_min (hd : 0 < den) (hn : den < num) (fit : Fits num den T k d) :
    positions (distance num den T k hd hn) ≤ positions d :=
  positions_mono (distance_min hd hn fit)

/-- **Quadratic hardware bound** with the same leading constant
and logarithmic correction as the distance estimate. -/
theorem positions_le (hd : 0 < den) (hn : den < num) (T k : ℕ) :
    let t := (num : ℝ) / den
    let g := Real.log t
    let M := ExponentialSizing.demand (scale T k) t
    let D := max (2 * g) (M + Real.log M + Real.log 2 + g) / g
    (positions (distance num den T k hd hn) : ℝ) ≤ (2 * D - 1) ^ 2 := by
  have hg := Real.log_pos (base_gt hd hn)
  have hD := (le_div_iff₀ hg).mpr (distance_bounds hd hn T k).2
  have hd2 := (distance_fits hd hn T k).1
  dsimp only [positions]
  rw [Nat.cast_pow, Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ distance num den T k hd hn)]
  push_cast
  apply pow_le_pow_left₀
  · have h2 : (2 : ℝ) ≤ distance num den T k hd hn := by exact_mod_cast hd2
    linarith
  · linarith

end Sizing

end FowlerCircuit
