/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Tables

/-!
# Accuracy of the finite-precision algorithm

A fixed initial list handles an arbitrary target. After that
first step each stage chooses a correction to a previous word
using integer comparisons against the given target name.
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

variable {y : ℕ → Grid d} {U : Matrix.specialUnitaryGroup (Fin d) ℂ}

theorem Ready.starts (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) :
    dist (run g (q.compile x y 0)) U ≤ radius 1 := by
  rw [Data.compile, Data.advance]
  apply selected h hq.offset (hy _)
  have hpos := hq.offset.pos
  obtain ⟨w, hw, hd⟩ := hq.seed U
  have ht : q.table x 0 = q.base := by
    rw [Data.table, Data.next, ite_eq_left (by omega)]
  rw [ht]
  exact ⟨w, List.mem_map.mpr ⟨w, hw, List.append_nil _⟩,
    hd.trans (radius_anti (by omega))⟩

theorem Ready.improves (hq : Ready q g) (h : Reads x g) (hy : Names y U.val)
    {w : Word Γ} (hw : dist (run g w) U ≤ radius n) :
    dist (run g (q.advance x y n w)) U ≤ radius (n + 1) := by
  have he : dist (U * (run g w)⁻¹) 1 ≤ radius n := by
    rw [residual_dist, dist_comm]
    exact hw
  obtain ⟨v, hv, hd⟩ := hq.covers h n _ he
  rw [Data.advance]
  apply selected h hq.offset (hy _)
  refine ⟨v ++ w, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
  rw [run_append, correction_dist]
  exact hd

theorem Ready.accuracy (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) (k : ℕ) :
    dist (run g (q.compile x y k)) U ≤ radius (k + 1) := by
  induction k with
  | zero => exact hq.starts h hy
  | succ k ih => rw [Data.compile]; exact hq.improves h hy ih

theorem Ready.strict (hq : Ready q g) (h : Reads x g) (hy : Names y U.val) (k : ℕ) :
    ‖(run g (q.compile x y k)).val - U.val‖ < radius k := by
  have hh := hq.accuracy h hy k
  rw [dist_specialUnitary, radius_step] at hh
  linarith [radius_pos k]

end

end FTQCLean.AharonovBenOr.FinitePrecision
