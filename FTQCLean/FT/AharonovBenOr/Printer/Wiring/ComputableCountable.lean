/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Names.ProgramOutput
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Matrix
import FTQCLean.FT.AharonovBenOr.BitMachine.Unique

/-!
# Countability of effective entry values follows from machine determinism
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

open GateNames

theorem digitCode_inj : Function.Injective digitCode :=
  both_inj (both_inj binary_inj binary_inj) (both_inj binary_inj binary_inj)

theorem PolyNumber.certificate (h : PolyNumber z) :
    ∃ M : ProgramCode, ∀ k : ℕ,
      ∃ v : Digit, M.Output (unary k) (digitCode v) ∧ Accurate k v z 3 := by
  obtain ⟨v, hv, he⟩ := h
  obtain ⟨M, _, hp⟩ := hv.budget (Bound.same _)
  exact ⟨program M, fun k => ⟨v k, program_outputs M (hp k), he k⟩⟩

theorem unique_number {M : ProgramCode}
    (hx : ∀ k, ∃ v, M.Output (unary k) (digitCode v) ∧ Accurate k v x 3)
    (hy : ∀ k, ∃ v, M.Output (unary k) (digitCode v) ∧ Accurate k v y 3) : x = y := by
  by_contra h
  have ht : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (6 / ‖x - y‖) (show (1 : ℝ) < 2 by norm_num)
  have hl : 6 * radius k < ‖x - y‖ := by
    rw [radius, ← div_eq_mul_inv, div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ ht).mp hk
  obtain ⟨v, hv, h₁⟩ := hx k
  obtain ⟨u, hu, h₂⟩ := hy k
  obtain rfl := digitCode_inj (hv.unique hu)
  have hr := norm_sub_le_norm_sub_add_norm_sub x (dyad k v) y
  rw [norm_sub_rev x (dyad k v)] at hr
  unfold Accurate at h₁ h₂
  linarith

theorem countable_numbers : Countable {z : ℂ // PolyNumber z} := by
  choose M h using fun z : {z : ℂ // PolyNumber z} => z.property.certificate
  have hi : Function.Injective M := by
    intro x y he
    have hx := h x
    rw [he] at hx
    exact Subtype.ext (unique_number hx (h y))
  exact hi.countable

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
