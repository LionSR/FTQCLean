/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.Qutrit

/-!
# Checks for the qutrit middle range

At length 4400 and distance 2001, Singleton alone allows 400 logical
qutrits. Even the last summand of the packing bound rules out 365.
The example is a necessary condition and claims no construction.
-/

open QCode Finset Module

namespace QutritHammingTest

example (t n : ℕ) (ht : 48 ≤ t) (hl : 72 * t + 68 ≤ 17 * n)
    (hu : 84 * n ≤ 373 * t + 84) : QuditBridge.BridgeCore t n :=
  QuditBridge.Middle.core ⟨ht,hl,hu⟩

private theorem shell (t n : ℕ) (Q : QCode (Fin n → ZMod 3)) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : Fin n => ZMod 3) Q (2 * t + 1)) :
    finrank ℂ Q * 8 ^ t * n.descFactorial t ≤ 3 ^ n * t.factorial := by
  have h := Q.quditHammingBound_three t hK hd
  rw [Fintype.card_fin,quditVolume,show 3 ^ 2 - 1 = (8 : ℕ) by rfl] at h
  have ht := single_le_sum (f := fun i => 8 ^ i * n.choose i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_self t))
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial t),← mul_assoc,
    mul_assoc (finrank ℂ Q)]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ ht).trans h)

example (Q : QCode (Fin 4400 → ZMod 3)) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : Fin 4400 => ZMod 3) Q 2001) :
    finrank ℂ Q < 3 ^ 365 := by
  have h : 3 ^ 4400 * Nat.factorial 1000 <
      3 ^ 365 * 8 ^ 1000 * Nat.descFactorial 4400 1000 := by decide +kernel
  by_contra! he
  exact (not_le.mpr h) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans
    (shell 1000 4400 Q hK hd))

example (Q : QCode (Fin 440 → ZMod 3)) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : Fin 440 => ZMod 3) Q 202) :
    finrank ℂ Q < 3 ^ 39 := by
  have h : 3 ^ 440 * Nat.factorial 100 < 3 ^ 39 * 8 ^ 100 * Nat.descFactorial 440 100 :=
    by decide +kernel
  by_contra! he
  exact (not_le.mpr h) ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)).trans
    (shell 100 440 Q hK (hd.mono (by decide))))

end QutritHammingTest
