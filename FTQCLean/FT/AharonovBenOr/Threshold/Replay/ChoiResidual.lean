/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiInterior

/-!
# An exact positive decomposition of the installed transition

After dividing by the virtual rate the difference is completely
positive by the Choi margin and has trace one on every density.
Its Kraus family can be used for the marked branch of a replay.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Calibrate

noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {δ ε q : ℝ}

open scoped ComplexOrder MatrixOrder

/-- Approximate the smoothed transition and split the *actual* implemented channel. -/
theorem residual {K M N : KrausFamily X Y} (hk : K.IsTP) (hn : N.IsTP)
    (hδ : 0 < δ) (hm : M.map = smooth K.map δ) (he : Diamond (N.map - M.map) ε)
    (hq : ε * Fintype.card X ≤ δ / Fintype.card Y) :
    ∃ R : KrausFamily X Y, R.IsTP ∧
      N.map = (↑(1 - δ : ℝ) : ℂ) • K.map + (↑δ : ℂ) • R.map := by
  let a : ℂ := ↑(1 - δ : ℝ)
  let L := (↑δ : ℂ)⁻¹ • (N.map - a • K.map)
  have hp : (table L).PosSemidef := by
    have hh : (table (N.map - M.map)).IsHermitian := by
      rw [map_sub]
      exact (table_positive N).isHermitian.sub (table_positive M).isHermitian
    have hb := buffer hh ((table_norm he).trans hq)
    rw [map_sub, hm, smooth_table, ← sub_sub, sub_add_cancel] at hb
    dsimp only [L]
    rw [map_smul, map_sub, map_smul]
    exact hb.smul (by rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (by positivity))
  have hd : (↑δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have ht (X) : (L X).trace = X.trace := by
    dsimp only [L, a]
    rw [LinearMap.smul_apply, Matrix.trace_smul, LinearMap.sub_apply, Matrix.trace_sub,
      LinearMap.smul_apply, Matrix.trace_smul, KrausFamily.trace_map hn,
      KrausFamily.trace_map hk, smul_eq_mul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    ring
  obtain ⟨R, hr, hr'⟩ := channel L hp ht
  refine ⟨R, hr, ?_⟩
  rw [hr']
  dsimp only [L, a]
  rw [smul_smul, mul_inv_cancel₀ hd, one_smul, add_sub_cancel]

end

end FTQCLean.AharonovBenOr.LevelReduction.Calibrate
