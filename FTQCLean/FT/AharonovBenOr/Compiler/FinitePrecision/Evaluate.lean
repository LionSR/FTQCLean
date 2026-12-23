/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Perturbation

/-!
# Every nonempty or empty word has a guaranteed grid value

The proofs bound the product before quantization, then pay
two units for the final rounded real and imaginary coordinates.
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

def Reads (x : ℕ → Γ → Grid d) (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) :=
  ∀ k a, At k (x k a) (g a).val

variable {x : ℕ → Γ → Grid d}

theorem decoded_product (t : Γ → Grid d) (s : ℕ) (w : Word Γ) :
    (radius (s * w.length) : ℂ) • Grid.value (product t w) =
      (w.map (fun y => (radius s : ℂ) • Grid.value (t y))).prod := by
  induction w with
  | nil => simp [product, value_diag, radius_zero]
  | cons y w ih =>
    rw [List.length_cons, Nat.mul_succ, radius_add, Complex.ofReal_mul,
      product, value_times, List.map_cons, List.prod_cons, ← ih, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_comm]

theorem Reads.before_cut (h : Reads x g) (ho : Offset d b) (k : ℕ) (w : Word Γ) :
    let s := bits b k w.length
    ‖(radius (s * w.length) : ℂ) • Grid.value (product (x s) w) - (run g w).val‖ ≤
      radius k := by
  intro s
  rw [decoded_product]
  have he := product_error (g := g) (radius_le_one (k + w.length))
    (fun y => input_precision (n := w.length) (k := k) ho (h _ y)) w
  refine he.trans ?_
  rw [radius_add]
  have hh := congrArg (fun r => r * radius k) (radius_cancel w.length)
  nlinarith [radius_pos k, radius_pos w.length]

theorem Reads.sound (h : Reads x g) (ho : Offset d b) (k : ℕ) (w : Word Γ) :
    At k (evaluate x b k w) (run g w).val := by
  intro i j
  let s := bits b k w.length
  let l := s * w.length
  have ha := value_cut (product (x s) w) (2 ^ k) (by positivity : 0 < 2 ^ l) i j
  have he : ((↑(2 ^ k : ℕ) / ↑(2 ^ l : ℕ) : ℝ) : ℂ) =
      (2 : ℂ) ^ k * (radius l : ℂ) := by
    simp [radius, div_eq_mul_inv]
  rw [he, mul_assoc] at ha
  have hb := scaled_entry (h.before_cut ho k w) i j
  have htr (a b c : ℂ) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  exact (htr _ _ _).trans ((add_le_add ha hb).trans (by norm_num))

end

end FTQCLean.AharonovBenOr.FinitePrecision
