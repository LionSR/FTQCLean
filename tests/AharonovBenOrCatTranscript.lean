/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean

/-!
# A late two-output fault changes the final qutrit syndrome

The first two records have parity zero. The last SUM location has a
data dit shift by one and a target dit shift by two. Its report describes
the old sector with the target bias, while the outgoing data is in sector one.
-/

open Matrix QuantumCircuit
open FTQCLean.AharonovBenOr
open FTQCLean.ReversibleArithmetic
open Cat.Transcript

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev J := Fin 1
private abbrev W := Cat.Word J 3

private def rootDit (e : ZMod 3) : W := Pi.single none e

private def shifted : Late J 3 := Late.coordinate 3 none 1 2

private def hs : List (Round J 3) :=
  idealRounds 3 [0, 0] ++ [⟨shifted, rootDit 2⟩]

private theorem compatible_hs : compatible 3 hs 0 = true := by decide
private theorem total_hs : totalShift 3 hs = rootDit 1 := by decide
private theorem raw_parity_two : Cat.parity 3 (rootDit 2) = 2 := by decide
private theorem data_parity_one : Cat.parity 3 (rootDit 1) = 1 := by decide

private theorem amp_ne_zero : syndromeAmplitude (Cat.parityCode (I := J) 3) ≠ 0 := by
  intro h
  have ha := syndromeAmplitude_star_mul (Cat.parityCode (I := J) 3)
  simp only [h, star_zero, mul_zero, Cat.parityCode_card, Fintype.card_fin, pow_one,
    Nat.cast_ofNat] at ha
  norm_num at ha

-- The majority returns the old parity although the branch is physically nonzero
-- at an outgoing word of a different parity.
example : Cat.Coupling.reportVote (0 : ZMod 3) 0 (Cat.parity 3 (rootDit 2)) = 0 ∧
    Cat.parity 3 (rootDit 1) = 1 ∧
    nativeTranscript 3 Bool hs (false, rootDit 1) (false, 0) =
      syndromeAmplitude (Cat.parityCode (I := J) 3) ^ 3 ∧
    syndromeAmplitude (Cat.parityCode (I := J) 3) ^ 3 ≠ 0 := by
  refine ⟨?_, data_parity_one, ?_, pow_ne_zero 3 amp_ne_zero⟩
  · rw [raw_parity_two]
    decide
  · rw [nativeTranscript_apply, total_hs, zero_add, map_zero, compatible_hs]
    simp [hs, idealRounds]

-- An ideal subsequent measurement distinguishes the two sectors.
example : compatible 3 (hs ++ [⟨Late.ideal 3, rootDit 1⟩]) 0 = true ∧
    compatible 3 (hs ++ [⟨Late.ideal 3, 0⟩]) 0 = false := by decide

example (ρ : Matrix (Bool × W) (Bool × W) ℂ) (hρ : InSector 3 0 ρ) :
    InSector 3 1 ((KrausFamily.single (nativeTranscript 3 Bool hs)).map ρ) := by
  have h := nativeTranscript_output_sector 3 hs 0 ρ hρ
  simpa only [total_hs, data_parity_one, zero_add] using h

-- The local inverse retains the entire data/reference state and the
-- correct unnormalized branch weight.
example (ρ : Matrix (Bool × W) (Bool × W) ℂ) (hρ : InSector 3 0 ρ) :
    let U : Matrix (Bool × W) (Bool × W) ℂ := forwardMatrix (pairShift 3 (-rootDit 1))
    U * (KrausFamily.single (nativeTranscript 3 Bool hs)).map ρ * Uᴴ =
      (3 : ℂ)⁻¹ ^ 3 • ρ := by
  have h := one_coordinate_restores 3 [0, 0] [] (rootDit 2) none 1 2 0 ρ hρ
  change (let U : Matrix (Bool × W) (Bool × W) ℂ := forwardMatrix (pairShift 3 (-rootDit 1))
    U * (KrausFamily.single (nativeTranscript 3 Bool hs)).map ρ * Uᴴ =
      if compatible 3 hs 0 then weight 3 hs • ρ else 0) at h
  rw [ite_eq_left compatible_hs, weight, Cat.parityCode_card, Fintype.card_fin,
    pow_one, Nat.cast_ofNat, show hs.length = 3 from rfl] at h
  exact h

private def silent : List (Round J 3) :=
  idealRounds 3 [0, 0] ++ [⟨Late.coordinate 3 none 1 0, 0⟩]

private def alwaysIdeal : List (Round J 3) := idealRounds 3 [0, 0, 0]

-- A terminal data shift can even leave all raw records unchanged, while both
-- corresponding physical histories have nonzero branches and different outputs.
example :
    (silent.map Round.raw = alwaysIdeal.map Round.raw) ∧
      nativeTranscript 3 Bool silent (true, rootDit 1) (true, 0) ≠ 0 ∧
      nativeTranscript 3 Bool alwaysIdeal (true, 0) (true, 0) ≠ 0 ∧
      Cat.parity 3 (totalShift 3 silent) ≠ Cat.parity 3 (totalShift 3 alwaysIdeal) := by
  refine ⟨by decide, ?_, ?_, by decide⟩
  · have ht : totalShift 3 silent = rootDit 1 := by decide
    have hc : compatible 3 silent 0 = true := by decide
    rw [nativeTranscript_apply, ht, zero_add, map_zero, hc]
    simp [silent, idealRounds, amp_ne_zero]
  · have ht : totalShift 3 alwaysIdeal = 0 := by decide
    have hc : compatible 3 alwaysIdeal 0 = true := by decide
    rw [nativeTranscript_apply, ht, add_zero, map_zero, hc]
    simp [alwaysIdeal, idealRounds, amp_ne_zero]
