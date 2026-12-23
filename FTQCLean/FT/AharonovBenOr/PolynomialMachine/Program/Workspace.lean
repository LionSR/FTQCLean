/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Columns

/-!
# Allocate and return private workspace

The output map is resolved by the actual record on discarded wires.
If the workspace is restored, only the all-zero record contributes.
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

variable (L : Layout (fieldPorts p) X) (M : Layout (fieldPorts p) Y)
  [Occupied L] [Occupied M]

def allocate : Program G₁ L (L.pair M) :=
  ((hold L).par (load M) ((hold_time L).trans (load_time M).symm)).route
    (Wiring.addRight L) (Wiring.refl _)

def release : Program G₁ (L.pair M) L :=
  ((hold L).par (unload M) ((hold_time L).trans (unload_time M).symm)).route
    (Wiring.refl _) (Wiring.addRight L)

theorem allocate_time : (allocate L M).time = 1 := by
  rw [allocate, Program.route_time, Program.par_time, hold_time]

theorem release_time : (release L M).time = 1 := by
  rw [release, Program.route_time, Program.par_time, hold_time]

variable [DecidableEq X] [DecidableEq Y]

def selectRow (X : Type) [DecidableEq X] (y : Y) : Matrix X (X × Y) ℂ :=
  Matrix.of fun x z => if x = z.1 ∧ y = z.2 then 1 else 0

theorem allocate_matrix :
    (allocate L M).Exact (columnsOf fun x => (x, origin M)) := by
  intro T ht
  obtain ⟨A, ha, rfl⟩ := Program.route_act ht
  rw [(hold_exact L).par (load_exact M) _ _ ha]
  ext z x
  change ((1 : Matrix X X ℂ) z.1 x) * freshState (origin M) z.2 () = _
  simp [Matrix.one_apply, freshState, columnsOf, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

theorem release_matrix {T : Matrix X (X × Y) ℂ} (h : (release L M).act 0 T) :
    ∃ y, T = selectRow X y := by
  obtain ⟨A, ha, rfl⟩ := Program.route_act h
  obtain ⟨B, C, hb, hc, rfl⟩ := Program.par_clean ha
  obtain ⟨y, rfl⟩ := unload_row _ hc
  rw [hold_exact _ _ hb]
  refine ⟨y, ?_⟩
  ext x z
  change ((1 : Matrix X X ℂ) x z.1) * report y () z.2 = _
  simp [Matrix.one_apply, report, selectRow, ite_and]
  split_ifs <;> rfl

variable {L M}

def scratch (U : Program G₁ (L.pair M) (L.pair M)) : Program G₁ L L :=
  ((allocate L M).seq U).seq (release L M)

omit [DecidableEq X] [DecidableEq Y] in
theorem scratch_time (U : Program G₁ (L.pair M) (L.pair M)) :
    (scratch U).time = U.time + 2 := by
  rw [scratch, Program.seq_time, Program.seq_time, allocate_time, release_time]
  omega

theorem scratch_perm
    {U : Program G₁ (L.pair M) (L.pair M)} {u : Equiv.Perm (X × Y)}
    (h : U.Line (forwardMatrix u)) (a : Equiv.Perm X)
    (ha : ∀ x, u (x, origin M) = (a x, origin M)) :
    (scratch U).Line (forwardMatrix a) := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  intro T ht
  obtain ⟨A, B, he, hb, rfl⟩ := Program.seq_clean ht
  obtain ⟨w, rfl⟩ := ((allocate_matrix L M).line.seq h) A he
  obtain ⟨y, rfl⟩ := release_matrix L M hb
  rw [Matrix.mul_smul, ← Matrix.mul_assoc]
  refine ⟨w * if y = origin M then 1 else 0, ?_⟩
  ext z x
  simp only [Matrix.smul_apply, post_map, post_perm, ha, selectRow, Matrix.of_apply,
    smul_eq_mul, fwd]
  split_ifs <;> simp_all

end

end FTQCLean.AharonovBenOr.PolynomialMachine
