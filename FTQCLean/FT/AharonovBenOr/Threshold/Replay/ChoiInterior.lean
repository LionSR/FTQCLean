/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiMargin

/-!
# Synthesizing inside the positive cone

The auxiliary channel outputs the maximally mixed state. Mixing it
in at rate δ supplies a Choi margin δ divided by the output
dimension, uniformly over all desired channels.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Calibrate

noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {δ ε q : ℝ}

open scoped ComplexOrder MatrixOrder

def white (X Y : Type) [Fintype X] [DecidableEq Y] : Process X Y where
  toFun M := M.trace • (1 : Matrix Y Y ℂ)
  map_add' _ _ := by rw [Matrix.trace_add, add_smul]
  map_smul' _ _ := by rw [Matrix.trace_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

omit [Fintype Y] in
theorem white_table : table (white X Y) = (1 : Matrix (Y × X) (Y × X) ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change ((Matrix.single j l (1 : ℂ)).trace • (1 : Matrix Y Y ℂ)) i k = _
  by_cases h : j = l
  · subst j
    simp [Matrix.one_apply]
  simp [Matrix.one_apply, h]

def smooth (L : Process X Y) (δ : ℝ) : Process X Y :=
  (↑(1 - δ : ℝ) : ℂ) • L + (↑(δ / Fintype.card Y : ℝ) : ℂ) • white X Y

theorem smooth_table (L : Process X Y) :
    table (smooth L δ) =
      (↑(1 - δ : ℝ) : ℂ) • table L +
        (↑(δ / Fintype.card Y : ℝ) : ℂ) • (1 : Matrix (Y × X) (Y × X) ℂ) := by
  rw [smooth, map_add, map_smul, map_smul, white_table]

theorem smooth_channel [Nonempty Y] {K : KrausFamily X Y}
    (hk : K.IsTP) (hd : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ N : KrausFamily X Y, N.IsTP ∧ N.map = smooth K.map δ := by
  apply channel
  · rw [smooth_table]
    exact ((table_positive K).smul (Complex.zero_le_real.mpr (sub_nonneg.mpr hu))).add
      (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
  intro M
  have hn : (Fintype.card Y : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Y))
  change ((↑(1 - δ : ℝ) : ℂ) • K.map M +
    (↑(δ / Fintype.card Y : ℝ) : ℂ) • (M.trace • (1 : Matrix Y Y ℂ))).trace = _
  rw [Matrix.trace_add, Matrix.trace_smul, KrausFamily.trace_map hk, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub,
    Complex.ofReal_one]
  field_simp
  ring

end

end FTQCLean.AharonovBenOr.LevelReduction.Calibrate
