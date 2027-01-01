/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Concatenation.InterleavedDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Resource bounds for interleaved CSS codes

New consequences of exact interleaved distances. An asymmetric
`[[n,k]]` code of distances `a,b` and its dual yield a balanced
`[[n²,k²,ab]]` code. The minimum number of such pairs to reach
target distance `D` is `⌈log_{ab} D⌉` for a suitable fixed basis.
For repeated symmetric blocks the exact cost per encoded qubit is
within one block's ratio of a power law, including rounding.
-/

open Finset

namespace CSSCode

section Repeat

variable {ι : Type} [Fintype ι] {C : CSSCode ι} {a b : ℕ}

/-- A fixed logical basis whose repeated interleaving has exact sector
distances at all depths. -/
theorem exists_exact_repeat (hx : C.xDistance = a) (hz : C.zDistance = b) :
    ∃ lx lz : Fin C.toStabCode.numLogical → ι → F2, ∃ f : C.IsLogicalBasis lx lz, ∀ L,
      (iterate (fun _ => C) (fun _ => f) L).xDistance = ↑(a ^ L) ∧
      (iterate (fun _ => C) (fun _ => f) L).zDistance = ↑(b ^ L) := by
  obtain ⟨lx, lz, f, hw⟩ := exists_logicalBasis_min hx hz
  refine ⟨lx, lz, f, fun L => ?_⟩
  simpa using distances_iterate_eq (fun _ => C) (fun _ => f)
    (dx := fun _ => a) (dz := fun _ => b)
    (fun _ => ⟨le_xDistance_iff.mp hx.ge, le_zDistance_iff.mp hz.ge⟩) (fun _ => hw) L

/-- One complementary pair of layers. Each distance is the product of the
two distinct distances of the original code. -/
theorem exists_balanced_pair (hx : C.xDistance = a) (hz : C.zDistance = b) :
    ∃ D : CSSCode (ι × ι), D.toStabCode.numLogical = C.toStabCode.numLogical ^ 2 ∧
      D.xDistance = ↑(a * b) ∧ D.zDistance = ↑(a * b) := by
  obtain ⟨x, z, f, i, j, hi, hj⟩ := exists_logicalBasis_min hx hz
  let D := interleave C.dual C f
  have h := f.dual.interleave f
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold D
    rw [numLogical_interleave, numLogical_dual, sq]
  · apply le_antisymm
    · have hu := h.xDistance_le_weight (j, i)
      simpa only [encode_place, LinearCode.hammingNorm_tensor, hi, hj, mul_comm b a] using hu
    · rw [mul_comm]
      exact le_xDistance_iff.mpr (xDistGE_interleave C.dual f
        (le_zDistance_iff.mp hz.ge) (le_xDistance_iff.mp hx.ge))
  · apply le_antisymm
    · have hu := h.zDistance_le_weight (i, j)
      simpa only [encode_place, LinearCode.hammingNorm_tensor, hi, hj] using hu
    · exact le_zDistance_iff.mpr (zDistGE_interleave C.dual f
        (le_xDistance_iff.mp hx.ge) (le_zDistance_iff.mp hz.ge))

/-- Repetition of a balanced code with exact parameters. -/
theorem exists_power_family (hx : C.xDistance = a) (hz : C.zDistance = a) :
    ∃ D : ∀ L, CSSCode (IterIndex (fun _ => ι) L), ∀ L,
      Fintype.card (IterIndex (fun _ => ι) L) = Fintype.card ι ^ L ∧
      (D L).toStabCode.numLogical = C.toStabCode.numLogical ^ L ∧
      (D L).toStabCode.distance = ↑(a ^ L) := by
  obtain ⟨lx, lz, f, hd⟩ := exists_exact_repeat hx hz
  refine ⟨iterate (fun _ => C) (fun _ => f), fun L => ⟨?_, ?_, ?_⟩⟩
  · simp [card_iterIndex]
  · simp [numLogical_iterate]
  · rw [distance_toStabCode, (hd L).1, (hd L).2, min_self]

/-- Alternating a code and its dual. The improvement in distance over
multiplying the two worst-case distances is exponential in depth when
`a ≠ b` and both distances are positive. -/
theorem exists_complementary_family (hx : C.xDistance = a) (hz : C.zDistance = b) :
    ∃ D : ∀ L, CSSCode (IterIndex (fun _ => ι × ι) L), ∀ L,
      Fintype.card (IterIndex (fun _ => ι × ι) L) = Fintype.card ι ^ (2 * L) ∧
      (D L).toStabCode.numLogical = C.toStabCode.numLogical ^ (2 * L) ∧
      (D L).toStabCode.distance = ↑((a * b) ^ L) := by
  obtain ⟨P, hk, hx', hz'⟩ := exists_balanced_pair hx hz
  obtain ⟨D, h⟩ := exists_power_family hx' hz'
  refine ⟨D, fun L => ?_⟩
  simpa only [Fintype.card_prod, hk, pow_mul, sq] using h L

end Repeat

/-- Exact depth criterion when one level multiplies distance by `d`. -/
theorem depth_iff {ι : Type*} [Fintype ι] {C : CSSCode ι} {d L : ℕ} (hd : 1 < d)
    (h : C.toStabCode.distance = ↑(d ^ L)) (D : ℕ) :
    C.toStabCode.DistGE D ↔ Nat.clog d D ≤ L := by
  rw [← StabCode.le_distance_iff, h, Nat.clog_le_iff_le_pow hd, Nat.cast_le]

/-- Physical-to-logical ratio as an exact function of the distance at
level boundaries. -/
theorem overhead_eq {d : ℕ} (hd : 1 < d) {r : ℝ} (hr : 0 < r) (L : ℕ) :
    ((d : ℝ) ^ L) ^ Real.logb d r = r ^ L := by
  have hd' : 1 < (d : ℝ) := by exact_mod_cast hd
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity),
    Real.rpow_logb (by positivity) hd'.ne' hr]

/-- For target distance `D`, integer depth rounding costs at most a
single factor of the physical-to-logical ratio. -/
theorem overhead_bounds {d : ℕ} (hd : 1 < d) {r : ℝ} (hr : 1 ≤ r) {D : ℕ} (hD : 0 < D) :
    (D : ℝ) ^ Real.logb d r ≤ r ^ Nat.clog d D ∧
    r ^ Nat.clog d D ≤ r * (D : ℝ) ^ Real.logb d r := by
  have he := Real.logb_nonneg (show 1 < (d : ℝ) by exact_mod_cast hd) hr
  constructor
  · rw [← overhead_eq hd (by positivity : 0 < r)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_pow_clog hd D) he
  · rcases Nat.eq_or_lt_of_le hD with h | h
    · subst D
      simpa using hr
    let L := Nat.clog d D
    have hL : 0 < L := Nat.clog_pos hd h
    have hp : (d : ℝ) ^ L.pred < D := by exact_mod_cast Nat.pow_pred_clog_lt_self d h
    calc
      r ^ Nat.clog d D = r * r ^ L.pred := by
        rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hL]
      _ ≤ r * (D : ℝ) ^ Real.logb d r := by
        rw [← overhead_eq hd (by positivity : 0 < r)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp.le he) (by positivity)

end CSSCode
