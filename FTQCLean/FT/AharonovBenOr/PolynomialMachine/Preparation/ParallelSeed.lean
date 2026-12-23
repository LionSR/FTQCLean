/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Seed

/-!
# Preparing separate blocks in lockstep

Parallel preparation gives a Kronecker product even on an arbitrary
charged path. The proof uses no probabilistic independence.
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

variable {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y}

def pairSource (P : Program G₁ ∅ₚ (L.many I)) (Q : Program G₁ ∅ₚ (M.many I))
    (h : P.time = Q.time) : Program G₁ ∅ₚ ((L.pair M).many I) :=
  (P.par Q h).route (Wiring.addRight _) (Wiring.separate L M I)

theorem pair_time (P : Program G₁ ∅ₚ (L.many I)) (Q : Program G₁ ∅ₚ (M.many I))
    (h : P.time = Q.time) : (pairSource P Q h).time = P.time := by
  rw [pairSource, Program.route_time, Program.par_time]

theorem pair_act {P : Program G₁ ∅ₚ (L.many I)} {Q : Program G₁ ∅ₚ (M.many I)}
    {e : P.time = Q.time} {n A} (h : (pairSource P Q e).act n A) :
    ∃ a b B D, a + b = n ∧ P.act a B ∧ Q.act b D ∧ A = zipped B D := by
  obtain ⟨F, hf, rfl⟩ := Program.route_act h
  obtain ⟨a, b, B, D, rfl, hb, hd, rfl⟩ := Program.par_act hf
  exact ⟨_, _, _, _, rfl, hb, hd, rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem zip_smul (A : Matrix (I → X) J ℂ) (B : Matrix (I → Y) J ℂ) (a b : ℂ) :
    zipped (a • A) (b • B) = (a * b) • zipped A B := by
  ext x j
  simp [zipped]
  ring

theorem pair_line {P : Program G₁ ∅ₚ (L.many I)} {Q : Program G₁ ∅ₚ (M.many I)}
    (e : P.time = Q.time) {U V} (hp : P.Line U) (hq : Q.Line V) :
    (pairSource P Q e).Line (zipped U V) := by
  intro A ha
  obtain ⟨a, b, B, D, hab, hb, hd, rfl⟩ := pair_act ha
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨r, rfl⟩ := hp B hb
  obtain ⟨s, rfl⟩ := hq D hd
  exact ⟨_, zip_smul _ _ _ _⟩

abbrev duo (q : ℕ) [Fact q.Prime] := (cell q).pair (cell q)

abbrev triple (q : ℕ) [Fact q.Prime] := (duo q).pair (cell q)

abbrev five (q : ℕ) [Fact q.Prime] := (duo q).pair (triple q)

variable [Nonempty I] (C : LinearCode (ZMod p) I)

def twinSeed : Program G₁ ∅ₚ ((duo p).many I) := pairSource (seed C) (seed C) rfl

def threeSeed : Program G₁ ∅ₚ ((triple p).many I) :=
  pairSource (twinSeed C) (seed C) (pair_time (seed C) (seed C) rfl)

def fiveSeed : Program G₁ ∅ₚ ((five p).many I) :=
  pairSource (twinSeed C) (threeSeed C) (by
    unfold threeSeed
    exact (pair_time _ _ _).symm)

def idealLot :=
  let A := uniformColumn C
  zipped (zipped A A) (zipped (zipped A A) A)

theorem five_clean : (fiveSeed C).Line (idealLot C) := by
  have hs : (twinSeed C).Line (zipped (uniformColumn C) (uniformColumn C)) :=
    pair_line _ (seed_clean C) (seed_clean C)
  exact pair_line _ hs (pair_line _ hs (seed_clean C))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
