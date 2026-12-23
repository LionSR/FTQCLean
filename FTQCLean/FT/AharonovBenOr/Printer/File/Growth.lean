/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.PanelsSize

/-!
# A constant expansion factor for each complete level
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

def footprint (a : E → Bits) (b : Buffer E) :=
  b.1.1 + b.1.2 + (file a b.2.1).length + (file a b.2.2).length + 1

theorem footprint_bound (a : E → Bits) (b : Buffer E) :
    footprint a b ≤ (memory a b).length ∧ (memory a b).length ≤ 4 * footprint a b := by
  simp only [footprint, memory, both, pair_length, unary_length]
  omega

variable (P : Book G S m) (F R : Reader G S m) (a : G.Symbol → Bits) [Fintype G.Symbol]

def growth := Fintype.card S + multiplier P a + panelCharge F a + panelCharge R a +
  2 * (file a [serial]).length + 5

theorem growth_pos : 0 < growth P F R a := Nat.succ_pos _

theorem pass_growth (b : Buffer G.Symbol) :
    footprint a (pass P F R b) ≤ growth P F R a * footprint a b := by
  rcases b with ⟨⟨i, j⟩, l, t⟩
  have h₁ := (serial_size a (panelFile F i) (growFile P l)).trans
    (Nat.add_le_add_right (Nat.add_le_add (panel_size F a i) (grow_size P a l)) _)
  have h₂ := end_size P R a j t
  simp only [footprint, pass]
  apply (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left h₁ _) h₂) 1).trans
  unfold growth
  ring_nf
  omega

theorem iterated_growth (b : Buffer G.Symbol) (i : ℕ) :
    footprint a ((pass P F R)^[i] b) ≤ growth P F R a ^ i * footprint a b := by
  induction i with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ', Nat.mul_assoc]
    exact (pass_growth _ _ _ _ _).trans (Nat.mul_le_mul_left _ ih)

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
