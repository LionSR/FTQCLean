/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Commutator
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Interpret

/-!
# Producing a close candidate by enumeration

The exact decomposition is used only to prove that the finite
list contains a good word. No decomposition is performed when
the list is constructed.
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

theorem product_dist (A B X Y : Fin m → SU)
    (ha : ∀ i, ‖(A i).val - 1‖ ≤ radius j)
    (hb : ∀ i, ‖(B i).val - 1‖ ≤ radius j)
    (hx : ∀ i, ‖(X i).val - (A i).val‖ ≤ radius (j + a))
    (hy : ∀ i, ‖(Y i).val - (B i).val‖ ≤ radius (j + a)) :
    dist (List.ofFn fun i => X i * Y i * (X i)⁻¹ * (Y i)⁻¹).prod
      (List.ofFn fun i => A i * B i * (A i)⁻¹ * (B i)⁻¹).prod ≤
        m * (10 * radius a * radius j ^ 2) := by
  rw [dist_specialUnitary, coe_prod_ofFn_groupComm, coe_prod_ofFn_groupComm]
  have h := norm_prod_ofFn_sub_le
    (fun i => groupComm (A i).val (B i).val)
    (fun i => groupComm (X i).val (Y i).val)
    (fun i => groupComm_mem_unitary (coe_mem_unitary _) (coe_mem_unitary _))
    (fun i => groupComm_mem_unitary (coe_mem_unitary _) (coe_mem_unitary _))
  refine h.trans ?_
  calc
    _ ≤ ∑ _ : Fin m, 10 * radius a * radius j ^ 2 :=
      sum_le_sum fun i _ => turn_error _ _ _ _ (ha i) (hb i) (hx i) (hy i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem product_mem {t : Table Γ} (hr : Inverse g rev) {u v : Fin m → Word Γ}
    (hu : ∀ i, u i ∈ t) (hv : ∀ i, v i ∈ t) :
    ∃ w ∈ loops rev m t, run g w = (List.ofFn fun i =>
      run g (u i) * run g (v i) * (run g (u i))⁻¹ * (run g (v i))⁻¹).prod := by
  let w (i) := loopWord rev (u i) (v i)
  refine ⟨(List.ofFn w).flatten, ?_, ?_⟩
  · exact mem_power fun i => mem_cross (hu i) (hv i)
  simp only [run_flat, w, run_loop hr]

end

end FTQCLean.AharonovBenOr.FinitePrecision
