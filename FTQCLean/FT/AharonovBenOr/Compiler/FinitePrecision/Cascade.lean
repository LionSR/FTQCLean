/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Interpret

/-!
# Refining a residual through a finite sequence of tables

The induction uses previously certified tables at every scale
from j through j+a−1. Each factor contracts the remaining
error by at least one half.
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

def Covers (g : Γ → Matrix.specialUnitaryGroup (Fin d) ℂ) (n : ℕ)
    (l : Table Γ) (ε : ℝ) :=
  ∀ U : SU, dist U 1 ≤ radius n → ∃ w ∈ l, dist (run g w) U ≤ ε

theorem cascade_covers {t : ℕ → Table Γ}
    (h : ∀ n, j ≤ n → n < j + a → Covers g n (t n) (radius (n + 1))) :
    Covers g j (cascade t j a) (radius (j + a)) := by
  intro U hu
  induction a with
  | zero =>
    refine ⟨[], by simp [cascade], ?_⟩
    rw [run_nil, dist_comm, Nat.add_zero]
    exact hu
  | succ a ih =>
    obtain ⟨w, hw, he⟩ := ih (fun n hj hn => h n hj (by omega))
    have hr : dist (U * (run g w)⁻¹) 1 ≤ radius (j + a) := by
      rw [residual_dist, dist_comm]
      exact he
    obtain ⟨v, hv, hd⟩ := h (j + a) (by omega) (by omega) _ hr
    refine ⟨v ++ w, mem_chain hv hw, ?_⟩
    rw [run_append, correction_dist]
    exact hd

theorem cascade_operands {t : ℕ → Table Γ} {V : Fin m → SU}
    (h : ∀ n, j ≤ n → n < j + a → Covers g n (t n) (radius (n + 1)))
    (hv : ∀ i, ‖(V i).val - 1‖ ≤ radius j) :
    ∃ w : Fin m → Word Γ, (∀ i, w i ∈ cascade t j a) ∧
      ∀ i, ‖(run g (w i)).val - (V i).val‖ ≤ radius (j + a) := by
  have hv' (i) : dist (V i) 1 ≤ radius j := by rw [dist_specialUnitary]; exact hv i
  choose w hw he using fun i => cascade_covers h _ (hv' i)
  exact ⟨w, hw, fun i => by rw [← dist_specialUnitary]; exact he i⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
