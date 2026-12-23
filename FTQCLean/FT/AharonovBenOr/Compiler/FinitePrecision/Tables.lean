/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Select
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Keys
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Candidate
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.History

/-!
# A uniform covering guarantee for every computed table

The seed is required at one fixed accuracy. In later steps the
same finite array of offsets is reused at successively smaller
radii. The induction calls only previously stored tables.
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
variable {x : Input Γ d} {q : Data Γ d} {l : Table Γ} {Y : Grid d}

structure Ready (q : Data Γ d) (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) : Prop where
  offset : Offset d q.b
  reverse : Inverse g q.rev
  keys : Charts d q.b q.keys
  seed : ∀ U : SU, ∃ w ∈ q.base, dist (run g w) U ≤ radius (14 * q.b)

theorem Ready.retains (hq : Ready q g) (h : Reads x g)
    (hl : Covers g n l (radius (n + 2 * q.b))) :
    Covers g n (q.retain x n l) (radius (n + q.b)) := by
  intro U hu
  obtain ⟨Y, hy, hv⟩ := hq.keys n U hu
  refine ⟨_, List.mem_map.mpr ⟨Y, hy, rfl⟩, ?_⟩
  have he := hl U hu
  rw [show n + 2 * q.b = n + q.b + q.b by omega] at hv he
  have hm := selected h hq.offset hv he
  rw [show n + 2 * q.b = n + q.b + q.b by omega]
  exact hm.trans (radius_anti (Nat.le_succ _))

theorem Ready.covers (hq : Ready q g) (h : Reads x g) (n : ℕ) :
    Covers g n (q.table x n) (radius (n + q.b)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Data.table, Data.next]
    split
    next hn =>
      intro U _
      obtain ⟨w, hw, he⟩ := hq.seed U
      exact ⟨w, hw, he.trans (radius_anti (by omega))⟩
    next hn =>
      apply hq.retains h
      apply candidates_cover hq.reverse hq.offset
      intro i _ hi
      have hlt : i < n := by omega
      rw [Data.lookup_tables _ _ hlt]
      intro U hu
      obtain ⟨w, hw, he⟩ := ih i hlt U hu
      exact ⟨w, hw, he.trans (radius_anti (Nat.add_le_add_left hq.offset.pos i))⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
