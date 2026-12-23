/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Registers

/-!
# Blank columns, discarded rows and charged delays

The proof keeps all discarded basis indices. A clean uncomputation
therefore contributes its zero column on every nonzero transcript.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

theorem delta_product [Fintype I] [DecidableEq X] (x y : I → X) :
    (∏ i, if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable (L : Layout (fieldPorts p) X) [Occupied L] [DecidableEq X]

theorem load_exact : (load L).Exact (freshState (origin L)) := by
  intro T h
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  rw [(broadcast L (blank p)).exact_all (fun _ => blank_matrix) _ ha]
  ext x y
  change (∏ i, if (flatten L).basis x i = 0 then (1 : ℂ) else 0) = _
  have he : (flatten L).basis x = (fun _ => (0 : κ)) ↔ x = origin L :=
    L.unpack.symm_apply_eq
  rw [delta_product ((flatten L).basis x) (fun _ => 0)]
  simp only [he, freshState, Matrix.of_apply]

theorem unload_row {T : Matrix Unit X ℂ} (h : (unload L).act 0 T) :
    ∃ x, T = report x := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, hb, rfl⟩ := (broadcast L (drop p)).quiet ha
  choose y hy using fun i => drop_matrix (hb i)
  refine ⟨L.unpack y, ?_⟩
  ext x j
  rw [Matrix.submatrix_apply, Matrix.piKron_apply]
  simp only [hy, Matrix.of_apply, delta_product, report]
  change (if y = (flatten L).basis j then (1 : ℂ) else 0) =
    if L.unpack y = j then 1 else 0
  have he : y = (flatten L).basis j ↔ L.unpack y = j := L.unpack.eq_symm_apply
  simp only [he]

def extraWait {M : Layout Σp X} [Occupied M] {N : Layout Σp Y}
    (u : Program G₁ N M) : ℕ → Program G₁ N M
  | 0 => u
  | n+1 => (extraWait u n).seq (hold M)

variable {L} {M : Layout (fieldPorts p) Y} (u : Program (polynomialAlphabet p) M L)

omit [DecidableEq X] in
theorem wait_time (n : ℕ) : (extraWait u n).time = u.time + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [extraWait, Program.seq_time, ih, hold_time, Nat.add_assoc]

omit [DecidableEq X] in
theorem wait_exact {T : Matrix X Y ℂ} (h : u.Exact T) (n : ℕ) :
    (extraWait u n).Exact T := by
  let := Fintype.ofEquiv _ L.unpack
  let := L.unpack.symm.decidableEq
  induction n with
  | zero => exact h
  | succ n ih =>
    have hs := ih.seq (hold_exact L)
    rw [Matrix.one_mul] at hs
    exact hs

omit [DecidableEq X] in
theorem wait_line {T : Matrix X Y ℂ} (h : u.Line T) (n : ℕ) :
    (extraWait u n).Line T := by
  let := Fintype.ofEquiv _ L.unpack
  let := L.unpack.symm.decidableEq
  induction n with
  | zero => exact h
  | succ n ih =>
    have hs := ih.seq (hold_exact L).line
    rw [Matrix.one_mul] at hs
    exact hs

end

end FTQCLean.AharonovBenOr.PolynomialMachine
