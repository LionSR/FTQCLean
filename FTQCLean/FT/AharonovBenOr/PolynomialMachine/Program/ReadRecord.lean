/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.ReadPair

/-!
# The records seen by the physical decision lanes

A nonzero output entry admits a compatible record at each clean
decision lane. The records can disagree on the failed copy columns.
No reader gets a noiseless broadcast of a global decoded value.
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

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

omit [DecidableEq I] in
theorem local_output [DecidableEq X]
    {s : Finset I} {d : Decision I X Y} {A : Matrix (I → X) (I → X × Y) ℂ}
    (h : LocalDecisions s d A) {y : I → X} {t : I → X × Y}
    (ht : A y t ≠ 0) (i : I) (hi : i ∉ s) :
    ∃ w, Agrees s (fun j => (t j).2) w ∧ y i = d i w (t i).1 := by
  let v : I → Y := fun j => (t j).2
  let u : I → X := fun j => (t j).1
  by_contra hn
  suffices he : ∀ M ∈ response s d v, M y u = 0 from ht (he _ (h v))
  intro M hm
  induction hm using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨L, hl, rfl⟩ := hT
    obtain ⟨w, hw, he⟩ := hl i hi
    rw [Matrix.piKron_apply]
    apply prod_eq_zero (mem_univ i)
    rw [he, fwd, ite_eq_right (fun hx => hn ⟨w, hw, hx⟩)]
  | zero => rfl
  | add _ _ _ _ ha hb => rw [Matrix.add_apply, ha, hb, zero_add]
  | smul _ _ _ ha => rw [Matrix.smul_apply, ha, smul_zero]

variable [Nonempty I]

def readProgram (d : Decision I κ κ) : Program G₁ (Wₚ I) (Wₚ I) :=
  ((readBank I p).program.seq (feed C₁ C₁ d)).route
    (Wiring.flatten Σp I) (Wiring.flatten Σp I)

theorem local_records {d : Decision I κ κ} {n : ℕ} {A : Matrix Wd Wd ℂ}
    (h : (readProgram d).act n A) {y x : Wd} (ht : A y x ≠ 0) :
    ∃ s : Finset I, s.card ≤ n ∧
      ∀ i ∉ s, ∃ w, Agrees s x w ∧ y i = d i w 0 := by
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.seq_act hb
  change (D * C) y x ≠ 0 at ht
  rw [Matrix.mul_apply] at ht
  obtain ⟨t, _, hh⟩ := exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨s, hs, he⟩ := readBank_spread hc (right_ne_zero_of_mul hh)
  obtain ⟨r, hr, hp⟩ := feed_spread C₁ C₁ d hd
  refine ⟨s ∪ r, (card_union_le s r).trans (Nat.add_le_add hs hr), ?_⟩
  intro i hi
  obtain ⟨hi, hj⟩ := not_or.mp (mt mem_union.mpr hi)
  obtain ⟨w, hw, hw'⟩ := local_output hp (left_ne_zero_of_mul hh) i hj
  refine ⟨w, ?_, hw'.trans (congrArg (d i w) (he i hi).1)⟩
  intro j hj
  obtain ⟨ha, hb⟩ := not_or.mp (mt mem_union.mpr hj)
  exact (he j ha).2.symm.trans (hw j hb)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
