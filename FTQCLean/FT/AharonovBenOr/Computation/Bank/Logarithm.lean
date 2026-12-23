/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Bank.Factor

/-!
# Scale and take fifth powers of the polylogarithmic factor
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Launch

open Selector PhysicalClock SupportedChannel

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Entrance

def enlarge (k : ℕ) (C : Polylog) : Polylog where
  factor := C.factor * (1 + 2 * multiple k : ℝ) ^ C.degree
  degree := C.degree
  pos := by have := C.pos; positivity
  degree_pos := C.degree_pos

theorem volume_log (k : ℕ) (hn : 0 < n) (he : 0 < ε) :
    logSize (volume k n) ε ≤ (1 + 2 * multiple k : ℝ) * logSize n ε := by
  let e := min ε (1 / 2)
  have he' : 0 < e := by unfold e; positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (multiple k : ℝ) := by
    exact_mod_cast (show 0 < multiple k by unfold multiple; omega)
  have hl : 1 / 2 ≤ Real.log (n / e) := by
    refine le_trans (b := Real.log 2) (by linarith [Real.log_two_gt_d9]) ?_
    exact Real.log_le_log (by norm_num) ((le_div_iff₀ he').mpr (by
      unfold e
      linarith [min_le_right ε ((1 : ℝ) / 2)]))
  unfold logSize volume
  rw [Nat.cast_mul, mul_div_right_comm, Real.log_mul (by positivity) hp.ne']
  change Real.log (n / e) + _ ≤ _ * Real.log (n / e)
  nlinarith [Real.log_le_sub_one_of_pos hp]

theorem larger (C : Polylog) (k : ℕ) (hn : 0 < n) (he : 0 < ε) :
    C.cost (volume k n) ε ≤ (enlarge k C).cost n ε := by
  have hv : 0 < volume k n := Nat.mul_pos hn (by unfold multiple; omega)
  have h : 0 ≤ logSize (volume k n) ε := by
    have := digits_scale hv he
    linarith [digits_one (volume k n) (min ε 1)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (volume_log k hn he) C.degree)
    C.pos.le).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact le_rfl

def fifth (C : Polylog) (a : ℕ) : Polylog where
  factor := (a + 1 : ℝ) * C.factor ^ 5
  degree := C.degree * 5
  pos := by have := C.pos; positivity
  degree_pos := Nat.mul_pos C.degree_pos (by decide)

theorem fifth_bound {C : Polylog} {M : ℕ} (a : ℕ) (h : (M : ℝ) ≤ C.cost n ε) :
    ((a * M ^ 5 : ℕ) : ℝ) ≤ (fifth C a).cost n ε := by
  have h' := mul_le_mul (show (a : ℝ) ≤ a + 1 by linarith)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h 5) (by positivity) (by positivity)
  rw [Nat.cast_mul, Nat.cast_pow]
  refine h'.trans ?_
  unfold Polylog.cost fifth
  dsimp only
  rw [mul_pow, pow_mul, mul_assoc]

end Launch

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
