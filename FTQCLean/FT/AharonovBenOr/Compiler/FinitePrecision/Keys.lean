/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Round
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Search

/-!
# The same list of offsets covers every scale

The center is the identity in units of the current precision.
The displacement ranges over a fixed finite box. Its size can
depend on the dimension and the chosen offset.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

abbrev Key (d b : ℕ) := Fin d → Fin d → Span (2 ^ (2 * b)) × Span (2 ^ (2 * b))

def materialize (x : Key d b) : Grid d := fun i j =>
  (signedPair (x i j).1, signedPair (x i j).2)

def keyList (d b : ℕ) : List (Grid d) :=
  (Finset.univ : Finset (Key d b)).toList.map materialize

def Charts (d b : ℕ) (l : List (Grid d)) :=
  ∀ n (U : Matrix.specialUnitaryGroup (Fin d) ℂ), dist U 1 ≤ radius n →
    ∃ X ∈ l, At (n + 2 * b) (X + Grid.diag d (2 ^ (n + 2 * b))) U.val

theorem charts (d b : ℕ) : Charts d b (keyList d b) := by
  intro n U hu
  let k := n + 2 * b
  let V := U.val - (1 : Matrix (Fin d) (Fin d) ℂ)
  have hV : ‖V‖ ≤ radius n := by rw [dist_specialUnitary] at hu; exact hu
  let f (i j : Fin d) := (2 : ℂ) ^ k * V i j
  have hf (i j) : ‖f i j‖ ≤ (↑(2 ^ (2 * b) : ℕ) : ℝ) := by
    rw [show f i j = (2 : ℂ) ^ k * V i j from rfl, norm_mul, norm_pow]
    norm_num
    rw [scaled_bound, show k = n + 2 * b from rfl, radius_add,
      mul_left_comm, radius_cancel, mul_one]
    exact (Matrix.norm_apply_le_l2_opNorm _ _ _).trans hV
  choose x hx using fun i j => digit_fits (hf i j)
  let X := materialize (b := b) x
  have hv (i j) : X i j = digit (f i j) := hx i j
  refine ⟨X, List.mem_map.mpr ⟨x, ?_, rfl⟩, ?_⟩
  · simp
  intro i j
  rw [value_add, value_diag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change ‖Digit.value (X i j) + (↑(2 ^ k : ℕ) : ℂ) * _ - (2 : ℂ) ^ k * _‖ ≤ 3
  rw [hv, Nat.cast_pow, Nat.cast_ofNat, add_sub_assoc, ← mul_sub, ← neg_sub,
    mul_neg, ← sub_eq_add_neg]
  exact (digit_error (f i j)).trans (by norm_num)

end

end FTQCLean.AharonovBenOr.FinitePrecision
