/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Headline
import FTQCLean.FT.AharonovBenOr.Network.Channel.Distances

/-!
# A seminorm for every reference system and test operator
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z]

def amplified (Y : Type) [Fintype Y] [DecidableEq Y]
    (M : Matrix (X × Z) (X × Z) ℂ) : Gauge (Process X Y) where
  size L := rectangularTraceNorm (tensorMapIdLM L M) / rectangularTraceNorm M
  nonneg _ := div_nonneg (rectangularTraceNorm_nonneg _) (rectangularTraceNorm_nonneg _)
  zero := by
    have he : tensorMapIdLM (0 : Process X Y) M = 0 := by ext i j; rfl
    rw [he, rectangularTraceNorm_zero, zero_div]
  add_le L H := by
    have he : tensorMapIdLM (L + H) M = tensorMapIdLM L M + tensorMapIdLM H M := by
      ext i j
      rfl
    rw [he, ← add_div]
    exact div_le_div_of_nonneg_right (rectangularTraceNorm_add_le _ _)
      (rectangularTraceNorm_nonneg M)
  zsmul_le z L := by
    have he : tensorMapIdLM ((z : ℂ) • L) M = (z : ℂ) • tensorMapIdLM L M := by
      ext i j
      rfl
    rw [← Int.cast_smul_eq_zsmul ℂ, he, rectangularTraceNorm_smul, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, mul_div_assoc]

theorem amplified_iff {L : Process X Y} {a : ℝ} (M : Matrix (X × Z) (X × Z) ℂ)
    (hm : M ≠ 0) :
    (amplified Y M).size L ≤ a ↔
      rectangularTraceNorm (tensorMapIdLM L M) ≤ a * rectangularTraceNorm M :=
  div_le_iff₀ ((rectangularTraceNorm_nonneg M).lt_of_ne'
    (mt (rectangularTraceNorm_eq_zero_iff M).mp hm))

omit [Fintype Z] [DecidableEq Z] in
theorem complete_bound {L : Process X Y} {a : ℝ}
    (h : ∀ (T : Type) [Fintype T] [DecidableEq T] (M : Matrix (X × T) (X × T) ℂ), M ≠ 0 →
      (amplified Y M).size L ≤ a) : Diamond L a := by
  intro T _ _ M
  by_cases hm : M = 0
  · rw [hm, map_zero, rectangularTraceNorm_zero, rectangularTraceNorm_zero, mul_zero]
  exact (amplified_iff M hm).mp (h T M hm)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
