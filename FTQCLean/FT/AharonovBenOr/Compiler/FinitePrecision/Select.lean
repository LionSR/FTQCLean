/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Evaluate
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Search

/-!
# Correctness of selection by the first passing integer test

Outside the specified input domain the program is total and
can return the empty word. On covered targets the test succeeds.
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

theorem pick_of_mem {test : Word Γ → Bool} {l : Table Γ}
    (h : ∃ u ∈ l, test u = true) : test (pick test l) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [pick]
    split
    · assumption
    next ha =>
      apply ih
      obtain ⟨u, hu, he⟩ := h
      rcases List.mem_cons.mp hu with rfl | h'
      · exact (ha he).elim
      exact ⟨u, h', he⟩

theorem pick_mem (test : Word Γ → Bool) (l : Table Γ) :
    pick test l ∈ l ∨ pick test l = [] := by
  induction l with
  | nil => exact .inr rfl
  | cons a l ih =>
    rw [pick]
    split
    · exact .inl List.mem_cons_self
    exact ih.imp_left (List.mem_cons_of_mem a)

theorem selected {U : SU} (h : Reads x g) (ho : Offset d b)
    (hy : At (n + b) Y U.val)
    (hw : ∃ w ∈ l, dist (run g w) U ≤ radius (n + b)) :
    dist (run g (select x b (n + b) Y l)) U ≤ radius (n + 1) := by
  rw [dist_specialUnitary]
  apply At.sound ho (h.sound ho _ _) hy
  apply pick_of_mem (l := l) (test := fun w => Grid.close 7 (evaluate x b (n + b) w) Y)
  obtain ⟨w, hm, hv⟩ := hw
  rw [dist_specialUnitary] at hv
  exact ⟨w, hm, (h.sound ho _ w).accepts hy hv⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
