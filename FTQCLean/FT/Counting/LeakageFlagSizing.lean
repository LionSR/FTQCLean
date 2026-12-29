/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageFlags
import FTQCLean.FT.Counting.LeakageSizing

/-!
# Integer sizing of a memory with coarse leakage flags

For the same geometric ratio the flagged certificate needs at most
half the blind certificate's side, rounded up and subject to `L ≥ 2`.
For pure leakage the flagged ratio also has a substantially smaller
coefficient. All sizes are sufficient ones. The minimization is only
over sides passing the specified test.
-/

open Finset

namespace Toric.Extraction.Leakage.Flags

variable {L T ℓ m k u v : ℕ} {p pL s : ℝ}

/-- Rational bound on the joint ratio. A rational upper bound `s` on
the square root can be checked by squaring. -/
theorem ratio_le (hl : 0 ≤ pL) (hs : 0 ≤ s) (h : (16 * ℓ + 2) * p ≤ s ^ 2) :
    ratio ℓ p pL ≤ 805 * ℓ * pL + 403 * s := by
  have a : Real.sqrt ((16 * ℓ + 2) * p) ≤ s := (Real.sqrt_le_iff).mpr ⟨hs, h⟩
  have b : Real.exp 1 * 74 ≤ 1006 / 5 := by linarith [Real.exp_one_lt_d9]
  unfold ratio
  calc
    _ ≤ 1006 / 5 * (4 * ℓ * pL + 2 * s) := by gcongr
    _ ≤ _ := by linarith [show (0 : ℝ) ≤ ℓ * pL by positivity]

theorem ratio_pure_le (hl : 0 ≤ pL) (ℓ : ℕ) : ratio ℓ 0 pL ≤ 805 * ℓ * pL := by
  simpa using ratio_le (ℓ := ℓ) (p := 0) hl (s := 0) le_rfl (by simp)

/-- Integer test for a ratio bounded by `u / v`, `m` time blocks and
target `2⁻ᵏ`. -/
def Fits (u v m k L : ℕ) : Prop :=
  2 ≤ L ∧ L * m * 2 ^ k * v * u ^ ((L + 1) / 2) ≤
    100 * (v - u) * v ^ ((L + 1) / 2)

instance : Decidable (Fits u v m k L) := by unfold Fits; infer_instance

private theorem ratio_lt {r : ℝ} (huv : u < v) (hr : r ≤ (u : ℝ) / v) : r < 1 :=
  hr.trans_lt ((div_lt_one (by exact_mod_cast (show 0 < v by omega) : (0 : ℝ) < v)).mpr
    (by exact_mod_cast huv))

theorem Fits.bound (fit : Fits u v m k L) (huv : u < v) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (u : ℝ) / v) :
    (L : ℝ) * m / 100 * r ^ ((L + 1) / 2) / (1 - r) ≤ 1 / 2 ^ k := by
  have hv : (0 : ℝ) < v := by exact_mod_cast (show 0 < v by omega)
  have h : (L : ℝ) * m * 2 ^ k * v * ((u : ℝ) / v) ^ ((L + 1) / 2) ≤ 100 * ((v : ℝ) - u) := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), ← Nat.cast_sub huv.le]
    exact_mod_cast fit.2
  have hs := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr ((L + 1) / 2))
    (by positivity : (0 : ℝ) ≤ L * (m : ℝ) * 2 ^ k * v)).trans h
  rw [div_le_div_iff₀ (sub_pos.mpr (ratio_lt huv hr)) (by positivity), one_mul]
  apply le_of_mul_le_mul_left _ hv
  linarith [(le_div_iff₀ hv).mp hr]

theorem fits_half (fit : Leakage.Fits u v m k L) :
    Fits u v m k (max 2 ((L + 1) / 2)) := by
  have h := fit.1
  refine ⟨le_max_left _ _, ?_⟩
  rw [show (max 2 ((L + 1) / 2) + 1) / 2 = (L + 3) / 4 by omega]
  exact le_trans (by gcongr; omega) fit.2

private theorem exists_fit (huv : u < v) (m k : ℕ) : ∃ L, Fits u v m k L :=
  ⟨_, fits_half (Leakage.sideFor_fits huv m k)⟩

/-- Least legal side satisfying the flagged certificate. -/
def sideFor (u v m k : ℕ) (huv : u < v) : ℕ := Nat.find (exists_fit huv m k)

theorem sideFor_fits (huv : u < v) (m k : ℕ) : Fits u v m k (sideFor u v m k huv) :=
  Nat.find_spec (exists_fit huv m k)

theorem sideFor_min (huv : u < v) (fit : Fits u v m k L) : sideFor u v m k huv ≤ L :=
  Nat.find_min' (exists_fit huv m k) fit

/-- The comparison uses the same rational ratio. This applies directly
whenever that ratio bounds both, and is conservative when the flagged
ratio is smaller. -/
theorem sideFor_le_half (huv : u < v) (m k : ℕ) :
    sideFor u v m k huv ≤ max 2 ((Leakage.sideFor u v m k huv + 1) / 2) :=
  sideFor_min huv (fits_half (Leakage.sideFor_fits huv m k))

theorem sideFor_le_sideBound (huv : u < v) (m k : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hbits : u * 2 ^ b ≤ v) :
    sideFor u v m k huv ≤ max 2 ((sideBound m k b + 1) / 2) := by
  refine (sideFor_le_half huv m k).trans ?_
  have h := Leakage.sideFor_le_sideBound huv m k hb hbits
  omega

open Classical in
/-- A certificate for the actual logical failure of `recover` at this
size, with separate leakage flags and unflagged ordinary noise. -/
theorem failure_le_of_fits (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (he : ∀ ω, Mechanism.Explains (footprint ℓ) (A ω) (M ω))
    (hp : 0 ≤ p) (hl : 0 ≤ pL)
    (hn : IsLocalStochastic (Mechanism.mechanismLaw M w) (rate p pL))
    (huv : u < v) (hr : ratio ℓ p pL ≤ (u : ℝ) / v)
    (fit : Fits u v ((T + ℓ - 1) / ℓ) k L) :
    ∑ ω with RecordFailure fit.1 (A ω) (recover fit.1 (flags hℓ (M ω))), w ω ≤ 1 / 2 ^ k :=
  (failure_le fit.1 hℓ A M w hw he hp hl hn (ratio_lt huv hr)).trans
    (fit.bound huv (ratio_nonneg hl) hr)

end Toric.Extraction.Leakage.Flags
