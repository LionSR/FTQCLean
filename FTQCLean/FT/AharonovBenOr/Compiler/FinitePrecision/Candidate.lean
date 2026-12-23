/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Cascade
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Products

/-!
# Enumerating a cover two offsets finer than the requested radius

The operands are supplied by coarser scales and the exact
commutator lemma. This proof establishes coverage before
rounding or removing redundant candidates.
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

theorem candidates_cover {t : ℕ → Table Γ} (hr : Inverse g rev) (ho : Offset d b)
    (h : ∀ i, n / 2 ≤ i → i < n / 2 + 3 * b → Covers g i (t i) (radius (i + 1))) :
    Covers g n (loops rev (d - 1) (cascade t (n / 2) (3 * b))) (radius (n + 2 * b)) := by
  intro U hu
  have hu' : ‖U.val - 1‖ ≤ radius n := by rw [dist_specialUnitary] at hu; exact hu
  have hc : HasCommProducts N (d - 1) 1 1 := by
    simpa using (hasCommProducts_specialUnitary (n := N))
  obtain ⟨A, B, he, hv⟩ := hc U (hu'.trans (radius_le_one _))
  have hroot : 1 * Real.sqrt ‖U.val - 1‖ ≤ radius (n / 2) := by
    rw [one_mul]
    exact (Real.sqrt_le_sqrt hu').trans (root_radius n).1
  have ha (i) := (hv i).1.trans hroot
  have hb (i) := (hv i).2.trans hroot
  obtain ⟨u, hu, hx⟩ := cascade_operands h ha
  obtain ⟨v, hv, hy⟩ := cascade_operands h hb
  obtain ⟨w, hw, he'⟩ := product_mem hr hu hv
  refine ⟨w, hw, ?_⟩
  rw [he, he']
  exact (product_dist A B (fun i => run g (u i)) (fun i => run g (v i))
    ha hb hx hy).trans (sum_turns ho n)

end

end FTQCLean.AharonovBenOr.FinitePrecision
