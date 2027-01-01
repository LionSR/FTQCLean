/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.ProfiledReduction

open Finset
open FTQCLean

private def mixedWitnesses (_ : Unit) : Finset (Finset (Fin 3)) :=
  {{0, 1}, {2}}

private def mixedOrder (a : Fin 3) : ℕ :=
  if a = 2 then 4 else 2

private theorem mixedProfile :
    WitnessProfile mixedWitnesses (fun _ => 1 / 4) (fun _ => 1 / 2)
      mixedOrder (fun _ => 2) 2 := by
  constructor
  · intro b
    unfold mixedWitnesses witnessRate
    have hne : ({0, 1} : Finset (Fin 3)) ∉ ({({2} : Finset (Fin 3))} :
        Finset (Finset (Fin 3))) := by decide
    rw [sum_insert hne, sum_singleton,
      prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
      prod_singleton, prod_singleton]
    norm_num
  · intro b S hS
    simp only [mixedWitnesses, mem_insert, mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp [mixedOrder, sum_insert]

-- This certificate gets a squared profile even though one witness has only one location.
example (p : Fin 3 → ℝ) (x : ℝ) (hx : 0 ≤ x) (hx₁ : x ≤ 1) (h0 : ∀ a, 0 ≤ p a)
    (h : ∀ a, p a ≤ 1 / 4 * x ^ mixedOrder a) :
    witnessRate (mixedWitnesses ()) p ≤ 1 / 2 * x ^ (4 : ℕ) := by
  have hh := mixedProfile.step (q := fun b => witnessRate (mixedWitnesses b) p)
    hx hx₁ 1 (fun _ => by norm_num) h0
    (by intro a; simpa only [one_div, Nat.mul_one] using h a) (fun _ => le_rfl) ()
  simpa only [Nat.mul_one, Nat.reduceMul] using hh

-- With zero exposure the same depth interface is well-defined and valid.
example (x ε : ℝ) (hx : 0 < x) (hx₁ : x < 1) (hε : 0 < ε) :
    (0 : ℝ) * x ^ (2 ^ ⌈Real.logb 2 (profileDemand 0 x ε)⌉₊) ≤ ε := by
  have hz : 1 ≤ profileDemand 0 x ε := le_max_left _ _
  have bound := le_pow_natCeil_logb (b := 2) (by norm_num) hz
  have h := mass_mul_pow_le_of_profileDemand (mass := 0) (e := 2 ^ ⌈Real.logb 2
    (profileDemand 0 x ε)⌉₊) hx hx₁ hε (by exact_mod_cast bound)
  exact h

-- The exact output equality does not require the noise to be independent.
example {L : ℕ → Type} [∀ j, DecidableEq (L j)] [∀ j, Finite (L j)]
    {O I : Type} [Fintype O] [Fintype I] (N : ∀ j, NoisyCircuit (L j) O)
    (R : ∀ j, LevelReduction (N (j + 1)) (N j)) (j : ℕ) (ν : AdvNoise (N j) I) :
    (LevelReduction.reduceTower R j ν).out = ν.out :=
  LevelReduction.reduceTower_out R ν
