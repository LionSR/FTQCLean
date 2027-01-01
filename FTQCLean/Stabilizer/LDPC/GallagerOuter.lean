/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.GallagerSSF
import FTQCLean.Stabilizer.LDPC.CSSRate
import FTQCLean.Stabilizer.LDPC.BoundedChecks

/-!
# Sparse outer codes of arbitrarily high rate

Specialize the two-sided Gallager expansion theorem to bit degree 14.
At scale t the code uses exactly A t² physical qubits, encodes at least
B t² qubits and has distance at least t+1. The ratio B/A is at least
1 − 28/r, independent of t. The very large length factor A records
the constants in the expansion proof. It does not enter the check bounds.
-/

open Matrix Finset StabCode

namespace CSSCode

/-- Each nonzero column entry contributes one check, across both sectors. -/
theorem checkDegree_checkGenerators {ι X Z : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Z] (HX : Matrix X ι F2) (HZ : Matrix Z ι F2) (i : ι) :
    checkDegree (checkGenerators HX HZ) i = hammingNorm (HX.col i) + hammingNorm (HZ.col i) := by
  rw [checkDegree_sum]
  simp [checkDegree, GenPauli.mem_support, hammingNorm, Matrix.col, Matrix.row]
  congr 2

theorem boundedChecks_ofCheck {ι X Z : Type} [Fintype ι] [DecidableEq ι]
    [Fintype X] [Fintype Z] {HX : Matrix X ι F2} {HZ : Matrix Z ι F2} (h : HX * HZᵀ = 0)
    {w a b : ℕ} (hx : HX.RowWeightLe w) (hz : HZ.RowWeightLe w)
    (hc : HX.ColWeightLe a) (hd : HZ.ColWeightLe b) :
    (ofCheck HX HZ h).toStabCode.HasBoundedChecks w (a + b) := by
  refine ⟨_, inferInstance, _, ofCheck_isGeneratedBy HX HZ h,
    checkGenerators_weight_le hx hz, fun i => ?_⟩
  rw [checkDegree_checkGenerators]
  exact Nat.add_le_add (hc i) (hd i)

end CSSCode

namespace GallagerOuter

open HGPSSF

/-- Classical groups per unit distance in the expansion theorem. -/
def scale (r : ℕ) : ℕ := 4 * 36 ^ r * r

/-- Physical and guaranteed logical qubits per unit of t². -/
def size (r : ℕ) : ℕ := (r ^ 2 + 14 ^ 2) * (scale r) ^ 2

/-- Lower bound on the number of logical qubits per unit of t². -/
def payload (r : ℕ) : ℕ := (r - 14) ^ 2 * (scale r) ^ 2

abbrev Sites (r t : ℕ) := Qb (Fin 14 × Fin (scale r * t)) (Fin (scale r * t) × Fin r)

theorem card_sites (r t : ℕ) : Fintype.card (Sites r t) = size r * t ^ 2 := by
  simp only [Sites, Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, size]
  ring

variable {r : ℕ}

theorem size_pos (hr : 14 ≤ r) : 0 < size r := by
  have : 0 < r := by omega
  unfold size scale
  positivity

/-- Redundancy at most 28/r. -/
theorem redundancy (hr : 14 ≤ r) : r * size r ≤ r * payload r + 28 * size r := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [size, payload, Nat.add_sub_cancel_left]
  ring_nf
  omega

/-- High-rate outer family from the existing linear Gallager construction. -/
theorem exists_code (hr : 14 ≤ r) (t : ℕ) :
    ∃ S : StabCode (Sites r t), S.HasBoundedChecks (r + 14) (r + r) ∧
      payload r * t ^ 2 ≤ S.numLogical ∧ S.DistGE (t + 1) := by
  obtain ⟨H, hcol, hrow, hk, hx, hz, -⟩ := exists_hgp_ssf_linear (b := scale r * t)
    (le_refl 14) hr (A := t) (by unfold scale; exact le_of_eq (by ring))
  have hc : H.ColWeightLe 14 := fun i => (hcol i).le
  have hw : H.RowWeightLe r := fun j => (hrow j).le
  refine ⟨(CSSCode.hgp H H).toStabCode, ?_, ?_, CSSCode.distGE_toStabCode_iff.mpr ⟨hx, hz⟩⟩
  · have h := CSSCode.boundedChecks_ofCheck (hgpHX_mul_hgpHZ_transpose H H)
      (rowWeightLe_hgpHX hw hc) (rowWeightLe_hgpHZ hc hw)
      (colWeightLe_hgpHX hc hw) (colWeightLe_hgpHZ hw hc)
    rwa [max_eq_right hr] at h
  · refine le_trans (le_of_eq ?_) hk
    rw [payload, Nat.mul_comm 14, ← Nat.mul_sub]
    ring

end GallagerOuter
