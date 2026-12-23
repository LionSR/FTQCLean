/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput
import FTQCLean.FT.AharonovBenOr.Gadget.Readout.SignedChannel
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.RecoveryOutputError
import QICLean.Channel.KrausMap.KrausFamilyProd

/-!
# Signed quantum output, with spectators and no measurement

The path expansion takes values in matrices, including their
off-diagonal entries. The trace norm is taken on the whole joint system.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

def matrixGauge (u : ℕ) : Gauge (Matrix (Fin u) (Fin u) ℂ) where
  size := traceNorm
  nonneg := traceNorm_nonneg
  zero := traceNorm_zero
  add_le := traceNorm_add_le
  zsmul_le z X := by
    rw [← Int.cast_smul_eq_zsmul ℂ, traceNorm_smul, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

variable {B X Y E : Type} [Fintype B] [DecidableEq B] [Fintype X] [DecidableEq X]
  [Fintype E] [DecidableEq E] {m r k u : ℕ}

theorem matrix_le (a : ℝ) (x y : Matrix (Fin u) (Fin u) ℂ) (ha : 0 ≤ a) :
    (matrixGauge u).size (a • (x - y)) ≤
      a * ((matrixGauge u).size x + (matrixGauge u).size y) := by
  change traceNorm ((a : ℂ) • (x - y)) ≤ a * (traceNorm x + traceNorm y)
  rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ha, sub_eq_add_neg]
  apply mul_le_mul_of_nonneg_left _ ha
  have he : traceNorm (-y) = traceNorm y := by
    rw [← neg_one_smul ℂ y, traceNorm_smul, norm_neg, norm_one, one_mul]
  exact (traceNorm_add_le x (-y)).trans (by rw [he])

theorem quantum_le (T : (B × Address m r → Mode) → Matrix (Fin u) (Fin u) ℂ)
    (hk : 0 < k) {δ : B × Address m r → ℝ} (h : Difference T δ) (hd : ∀ i, 0 ≤ δ i)
    (hδ : ∀ i, 2 * δ i ≤ limit m) (hρ : ∀ x, (T x).PosSemidef) (ht : ∀ x, (T x).trace = 1)
    (h₀ : classify k (∅ : Finset (B × Address m r)) = ∅)
    (σ : Matrix (Fin u) (Fin u) ℂ)
    (hg : ∀ F, classify k F = ∅ → T (mask (fun _ => .actual) F) = σ) :
    traceNorm (T (fun _ => .actual) - σ) ≤
      (1 + rate m k (limit m) r) ^ Fintype.card B - 1 := by
  have hb (x) : (matrixGauge u).size (T x) ≤ 1 := by
    change traceNorm (T x) ≤ 1
    rw [recoveryTraceNorm_of_posSemidef _ (hρ x), ht, Complex.one_re]
  have hw := bounded_of_difference T (matrixGauge u) h hd (limit_pos m).le zero_le_one hδ
    matrix_le hb
  have he := error_expansion T (fun _ => .actual) (fun F => (classify k F).Nonempty)
    (fun _ _ hFG hh => hh.mono (classify_mono hFG)) (by simp [h₀]) σ
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  change (matrixGauge u).size (T (fun _ => .actual) - σ) ≤ _
  rw [he, ← push_sum _ _ Finset.Nonempty]
  simpa only [mul_one] using (hw.classify zero_le_one (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).nonempty

theorem Response.tensorRight {P : Prop} {δ : ℝ} {K : Mode → KrausFamily X Y}
    (h : Response P δ K) (S : Type) [Fintype S] [DecidableEq S] :
    Response P δ (fun t => (K t).tensorRight S) := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ ⟨y, j⟩ ⟨y', j'⟩
  have hs : single (x, i) (x', i') (1 : ℂ) =
      single x x' (1 : ℂ) ⊗ₖ single i i' (1 : ℂ) := by
    rw [single_kronecker_single, one_mul]
  simp only [hs, KrausFamily.tensorRight, KrausFamily.map_prod, kroneckerMap_apply]
  exact ((h x x' y y').mul (Entry.const False δ _) (fun _ => id)).extend
    (Or.resolve_right · id)

end

end FTQCLean.AharonovBenOr.SignedClock
