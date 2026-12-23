/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Interpret
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Compare

/-!
# Errors in a product of approximate letters

One guard bit per letter absorbs a factor two at each step.
This choice keeps the arithmetic simple and the precision
polynomial in the requested bit count.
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

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

theorem step_error (A B : SU) (X Y : Mat) (h : ‖X - A.val‖ ≤ 1) :
    ‖X * Y - A.val * B.val‖ ≤ 2 * ‖Y - B.val‖ + ‖X - A.val‖ := by
  have he : X * Y - A.val * B.val =
      (X - A.val) * (Y - B.val) + A.val * (Y - B.val) + (X - A.val) * B.val := by
    noncomm_ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [CStarRing.norm_mem_unitary_mul _ (coe_mem_unitary A),
    CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary B), two_mul]
  exact add_le_add (add_le_add ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h)) le_rfl) le_rfl

theorem product_error {X : Γ → Mat} {η : ℝ} (hη : η ≤ 1)
    (h : ∀ x, ‖X x - (g x).val‖ ≤ η) (w : Word Γ) :
    ‖(w.map X).prod - (run g w).val‖ ≤ (2 ^ w.length - 1 : ℝ) * η := by
  induction w with
  | nil => change ‖(1 : Mat) - 1‖ ≤ _; simp
  | cons x w ih =>
    change ‖X x * (w.map X).prod - (g x).val * (run g w).val‖ ≤ _
    refine (step_error (g x) (run g w) _ _ ((h x).trans hη)).trans ?_
    rw [List.length_cons, pow_succ]
    linarith [h x]

theorem input_precision (ho : Offset d b) {X : Grid d} {U : Mat}
    (h : At (bits b k n) X U) :
    ‖((radius (bits b k n) : ℝ) : ℂ) • Grid.value X - U‖ ≤ radius (k + n) := by
  apply h.decoded.trans
  rw [bits, show k + b + n = k + n + b by omega]
  have ha := ho.finer (k + n)
  refine le_trans ?_ (ha.trans (radius_anti (Nat.le_succ _)))
  have hw := width_nonneg (d := d)
  have hr := radius_pos (k + n + b)
  gcongr
  norm_num

end

end FTQCLean.AharonovBenOr.FinitePrecision
