/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Words
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Dimension

/-!
# Semantics of named words and commutator products

The word and the inverse table are data. Their matrix interpretation
appears only in the correctness proof.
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

def run (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (w : Word Γ) : SU := (w.map g).prod

def Inverse (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (rev : Γ → Γ) :=
  ∀ a, g (rev a) = (g a)⁻¹

variable {g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ} {rev : Γ → Γ}

theorem run_nil : run g [] = 1 := rfl

theorem run_append (u v : Word Γ) : run g (u ++ v) = run g u * run g v := by
  simp [run]

theorem run_invert (hr : Inverse g rev) (w : Word Γ) :
    run g (invert rev w) = (run g w)⁻¹ := by
  unfold Inverse at hr
  unfold run invert
  rw [← prod_wordInv]
  simp [wordInv, List.map_reverse, Function.comp_def, hr]

theorem run_loop (hr : Inverse g rev) (u v : Word Γ) :
    run g (loopWord rev u v) = run g u * run g v * (run g u)⁻¹ * (run g v)⁻¹ := by
  simp only [loopWord, run_append, run_invert hr]

theorem run_flat (w : Fin m → Word Γ) :
    run g (List.ofFn w).flatten = (List.ofFn fun i => run g (w i)).prod := by
  induction m with
  | zero => simp [run_nil]
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons, run_append, ih, List.ofFn_succ, List.prod_cons]

theorem right_dist (X Y P : SU) : dist (X * P) (Y * P) = dist X Y := by
  rw [dist_specialUnitary, dist_specialUnitary, coe_mul_sub_coe_mul,
    CStarRing.norm_mul_mem_unitary _ (coe_mem_unitary _)]

theorem residual_dist (X Y : SU) : dist (X * Y⁻¹) 1 = dist X Y := by
  rw [← right_dist _ _ Y, inv_mul_cancel_right, one_mul]

theorem correction_dist (X Y U : SU) :
    dist (X * Y) U = dist X (U * Y⁻¹) := by
  rw [← right_dist X (U * Y⁻¹) Y, inv_mul_cancel_right]

end

end FTQCLean.AharonovBenOr.FinitePrecision
