/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Paired

/-!
# Synchronized programs on interleaved inputs

The input error can be a coherent sum of joint operators in the
bad columns. The spectator sites in particular execute one charged
memory gate per tick of the target operation.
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

variable {K : Type} [Fintype I] [DecidableEq I]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}
  {P : Program (polynomialAlphabet p) (L.many I) (L.many I)}
  {R : Program (polynomialAlphabet p) (M.many I) (M.many I)}

def inParallel (P : Program G₁ (L.many I) (L.many I))
    (R : Program G₁ (M.many I) (M.many I)) (ht : P.time = R.time) :
    Program G₁ ((L.pair M).many I) ((L.pair M).many I) :=
  (P.par R ht).route (Wiring.separate L M I) (Wiring.separate L M I)

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {U A : Matrix (I → X) J ℂ} {V B : Matrix (I → Y) K ℂ} {k : ℕ}

theorem Moves.parallel (hp : Moves P k U A) (hr : Moves R k V B) (ht : P.time = R.time) :
    Moves (inParallel P R ht) k (paired U V) (paired A B) := by
  intro n Z hn h
  obtain ⟨F, hf, rfl⟩ := Program.route_act h
  obtain ⟨a, b, C, D, rfl, hc, hd, rfl⟩ := Program.par_act hf
  obtain ⟨s, hs, hs'⟩ := hp (by omega) hc
  obtain ⟨t, ht', ht''⟩ := hr (by omega) hd
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht'), ?_⟩
  intro d T hn' hT
  let shift : Matrix (I → X × Y) (J × K) ℂ →ₗ[ℂ] Matrix (I → X × Y) (J × K) ℂ :=
    { toFun := fun F => together C D * F
      map_add' := fun F G => Matrix.mul_add _ F G
      map_smul' := fun z F => Matrix.mul_smul _ _ _ }
  let W := (Window (s ∪ t ∪ d) (paired A B)).comap shift
  refine paired_induction hT W ?_
  intro E he F hf
  change together C D * paired E F ∈ Window (s ∪ t ∪ d) (paired A B)
  rw [paired_mul, show s ∪ t ∪ d = s ∪ d ∪ (t ∪ d) by ext; simp]
  exact paired_window (hs' _ (t := d) (by omega) he) (ht'' _ (t := d) (by omega) hf)

variable [Occupied M] [Nonempty I]

def spectators (L : Layout Σp X) [Occupied L] (R : Program G₁ (M.many I) (M.many I)) :
    Program G₁ ((L.pair M).many I) ((L.pair M).many I) :=
  inParallel (delay L I R.time) (R.seq (delay M I 0)) (by
    rw [delay_time, Program.seq_time, delay_time])

theorem Moves.spectators (L : Layout Σp X) [Occupied L] (U : Matrix (I → X) J ℂ)
    (hr : Moves R k V B) :
    Moves (PolynomialMachine.spectators L R) k (paired U V) (paired U B) := by
  intro n Z hn h
  exact Moves.parallel (delay_moves (L := L) R.time U) (Moves.seq hr (delay_moves (L := M) 0 B))
    (by rw [delay_time, Program.seq_time, delay_time]) hn h

end

end FTQCLean.AharonovBenOr.PolynomialMachine
