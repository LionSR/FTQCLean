/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Restrict

/-!
# Uniform finite data from density and inverse closure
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

theorem finite_ready {S : Set SU} (hr : IsInvClosed S)
    (hd : Dense (Subgroup.closure S : Set SU)) :
    ∃ (m : ℕ) (h : Fin m → SU) (q : Data (Fin m) d), Set.range h ⊆ S ∧ Ready q h := by
  let g := fun i : S => i.val
  have hg : Set.range g = S := Subtype.range_coe
  have hr' : IsInvClosed (Set.range g) := hg.symm ▸ hr
  obtain ⟨q, hq⟩ := ready_of_dense hr' (by rw [hg]; exact hd)
  obtain ⟨m, h, hh, hv, hc⟩ := table_alphabet g hr' q.base
  obtain ⟨rev, he⟩ := inverse_of_range hv
  obtain ⟨t, ht⟩ := rename_seed hc
  refine ⟨m, h, ⟨q.b, rev, t, q.keys⟩, hh.trans hg.subset, hq.offset, he, hq.keys, ?_⟩
  intro U
  obtain ⟨w, hw, hd⟩ := hq.seed U
  obtain ⟨v, hu, hr⟩ := ht w hw
  exact ⟨v, hu, by rw [hr]; exact hd⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
