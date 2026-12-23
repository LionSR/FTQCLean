/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Lane

/-!
# A timed connected feed-forward program

Copies travel on distinct physical wires. A bad copy column is allowed
to send unrelated values to all decoders. A bad decoder can act
arbitrarily on its own output. The two exceptions share one budget.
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
  [Occupied L] [Occupied M] [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq Y] (f : Decision I X Y)

def forkBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Program.Batch (fun _ : I => forkColumn L M I) (forkColumn L M I).time :=
  Program.Batch.assemble _ (fun _ => rfl)

def privateBank : Program.Batch (decisionLane L M f) (duration L M f + 1) :=
  Program.Batch.assemble _ (decision_time L M f)

def feed : Program G₁ ((L.pair M).many I) (L.many I) :=
  (forkBank L M I).program.seq ((privateBank L M f).program.route
    (crossWires L M I) (Wiring.refl _))

theorem feed_time :
    (feed L M f).time = (forkColumn L M I).time + (duration L M f + 1) := by
  rw [feed, Program.seq_time, Program.route_time, (forkBank L M I).time,
    (privateBank L M f).time]

variable [DecidableEq X] [Fintype X] [Fintype Y]

theorem feed_columns {s : Finset I}
    {A : I → Matrix (X × Bundle I Y) (X × Y) ℂ}
    {B : I → Matrix X (X × Bundle I Y) ℂ}
    (ha : ∀ i ∉ s, (forkColumn L M I).act 0 (A i))
    (hb : ∀ i ∉ s, (decisionLane L M f i).act 0 (B i)) :
    LocalDecisions s f ((Matrix.piKron B).submatrix id handed * Matrix.piKron A) := by
  intro v
  rw [crossed]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases ht : ∀ i ∉ s, t i = identical I (v i)
  · apply response_scaled
    intro i hi
    obtain ⟨a, ea, _⟩ := copy_clean L M (ha i hi) (t i) (v i)
    obtain ⟨b, eb⟩ := decision_clean L M f i (hb i hi) (exchange t i)
    refine ⟨(exchange t i).2, ?_, b * a, ?_⟩
    · intro j hj
      change v j = (t j).2 i
      rw [ht j hj]
      rfl
    rw [ea, eb, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  push Not at ht
  obtain ⟨i, hi, hne⟩ := ht
  obtain ⟨a, ea, hz⟩ := copy_clean L M (ha i hi) (t i) (v i)
  suffices he : atLane (B i) (exchange t i) * atCopy (A i) (t i) (v i) = 0 by
    rw [piKron_dead (i := i)
      (F := fun j => atLane (B j) (exchange t j) * atCopy (A j) (t j) (v j)) he]
    exact Submodule.zero_mem _
  rw [ea, hz hne, zero_smul, Matrix.mul_zero]

omit [Fintype X] [Fintype Y] in
theorem feed_spread {n : ℕ} {V : Matrix (I → X) (I → X × Y) ℂ}
    (h : (feed L M f).act n V) :
    ∃ s : Finset I, s.card ≤ n ∧ LocalDecisions s f V := by
  let := Fintype.ofEquiv _ L.unpack
  let := Fintype.ofEquiv _ M.unpack
  obtain ⟨a, b, A, B, rfl, ha, hb, rfl⟩ := Program.seq_act h
  obtain ⟨B, hroute, rfl⟩ := Program.route_act hb
  obtain ⟨j, A, rfl, hja, rfl⟩ := (forkBank L M I).factors ha
  obtain ⟨k, B, rfl, hkb, rfl⟩ := (privateBank L M f).factors hroute
  let s := univ.filter fun i => j i + k i ≠ 0
  have hs (i : I) (hi : i ∉ s) : j i = 0 ∧ k i = 0 := by simpa [s] using hi
  refine ⟨s, ?_, feed_columns L M f (A := A) (B := B)
    (fun i hi => (hs i hi).1 ▸ hja i) (fun i hi => (hs i hi).2 ▸ hkb i)⟩
  rw [← Finset.sum_add_distrib]
  exact Program.count_failed (fun i => j i + k i)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
