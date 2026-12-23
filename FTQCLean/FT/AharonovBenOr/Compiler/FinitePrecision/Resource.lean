/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.TableLength
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Initial

/-!
# Resource bound for the actual finite-precision algorithm

The gate count is a polynomial in the requested precision in
bits. The seed, all table widths, the polynomial and its degree
are fixed before the target and the precision are given.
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

namespace Data

variable {q : Data Γ d}

def size (q : Data Γ d) (n : ℕ) := (n + 1) * q.limit n

theorem size_eq (q : Data Γ d) (n : ℕ) :
    q.size n = q.baseline * (n + 1) ^ (3 * q.fan + 1) := by
  rw [size, limit, pow_succ]
  ring

theorem size_mono (q : Data Γ d) : Monotone q.size := by
  intro m n h
  exact Nat.mul_le_mul (Nat.succ_le_succ h) (q.limit_mono h)

theorem stage_le_size (q : Data Γ d) (n : ℕ) : q.limit n ≤ q.size n :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem short_output (hb : 1 ≤ q.b) (x : Input Γ d) (y : ℕ → Grid d) (n : ℕ) :
    (q.compile x y n).length ≤ q.size n := by
  induction n with
  | zero =>
    rw [compile]
    simpa only [size, zero_add, one_mul, List.length_nil, add_zero]
      using short_advance hb x y 0 []
  | succ n ih =>
    rw [compile]
    apply (short_advance hb _ _ _ _).trans
    have hh := ih.trans (Nat.mul_le_mul_left (n + 1) (q.limit_mono (Nat.le_succ n)))
    rw [size, Nat.succ_mul, Nat.add_comm _ (q.limit (n + 1))]
    exact Nat.add_le_add le_rfl hh

end Data

theorem compile_special (hr : IsInvClosed (Set.range g))
    (hd : Dense (Subgroup.closure (Set.range g) : Set SU)) :
    ∃ q : Data Γ d, Ready q g ∧
      ∀ x : Input Γ d, Reads x g → ∀ (U : SU) (y : ℕ → Grid d), Names y U.val →
      ∀ k, ‖(run g (q.compile x y k)).val - U.val‖ < radius k ∧
      (q.compile x y k).length ≤ q.baseline * (k + 1) ^ (3 * q.fan + 1) := by
  obtain ⟨q, hq⟩ := ready_of_dense hr hd
  refine ⟨q, hq, fun x h U y hy k => ⟨hq.strict h hy k, ?_⟩⟩
  rw [← Data.size_eq]
  exact Data.short_output hq.offset.pos _ _ _

end

end FTQCLean.AharonovBenOr.FinitePrecision
