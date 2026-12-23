/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.Register

/-!
# Physical initialization and tracing on the target register
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {I J O X Y Z : Type}

open PolynomialDensity

namespace Target

variable (T : SetUp Q)

local notation "T₁" => alphabet T
local notation "Cell" => Layout.atom Q
local notation "Vacuum" => Layout.nil Q
local notation "Active" => Script.bus Q T.arity

open PolynomialMachine (freshState report delta_product)

variable (L : Layout Q X) [Nonempty L.ports] [DecidableEq X]

theorem load_exact : (load T L).Exact (freshState (origin T L)) := by
  intro M h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast T L (blank T)).exact_all (fun _ => blank_matrix T) _ ha]
  ext x y
  change (∏ i, if (flatten L).basis x i = T.blank then (1 : ℂ) else 0) = _
  have he : (flatten L).basis x = (fun _ => T.blank) ↔ x = origin T L :=
    L.unpack.symm_apply_eq
  rw [delta_product ((flatten L).basis x) (fun _ => T.blank)]
  simp only [he, freshState, Matrix.of_apply]

theorem unload_row {M : Matrix Unit X ℂ} (h : (unload T L).act 0 M) :
    ∃ x, M = report x := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, hb, rfl⟩ := (broadcast T L (drop T)).quiet ha
  choose y hy using fun i => drop_matrix T (hb i)
  refine ⟨L.unpack y, ?_⟩
  ext x j
  rw [Matrix.submatrix_apply, Matrix.piKron_apply]
  simp only [hy, Matrix.of_apply, delta_product, report]
  change (if y = (flatten L).basis j then (1 : ℂ) else 0) =
    if L.unpack y = j then 1 else 0
  have he : y = (flatten L).basis j ↔ L.unpack y = j := L.unpack.eq_symm_apply
  simp only [he]

end Target

end

end FTQCLean.AharonovBenOr.LevelReduction
