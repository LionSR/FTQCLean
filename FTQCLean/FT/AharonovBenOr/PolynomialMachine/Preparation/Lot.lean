/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.ParallelSeed

/-!
# The one-fault preparation alternatives

A faulty preparation is completely unconstrained on its word.
Only the other four words inherit their clean amplitude equations.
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

abbrev SeedColumn (I : Type) (p : ℕ) := Matrix (I → ZMod p) Unit ℂ

structure Lot (I : Type) (p : ℕ) where
  data : SeedColumn I p
  spare : SeedColumn I p
  tap : SeedColumn I p
  guard : SeedColumn I p
  control : SeedColumn I p

def Lot.state (a : Lot I p) :=
  zipped (zipped a.data a.spare) (zipped (zipped a.tap a.guard) a.control)

def perfect (C : LinearCode κ I) : Lot I p :=
  let U := uniformColumn C
  ⟨U, U, U, U, U⟩

def CleanSeed (C : LinearCode κ I) (A : SeedColumn I p) : Prop :=
  ∃ c : ℂ, A = c • uniformColumn C

def MainOk (C : LinearCode κ I) (a : Lot I p) : Prop :=
  CleanSeed C a.data ∧ CleanSeed C a.tap

def CheckOk (C : LinearCode κ I) (a : Lot I p) : Prop :=
  CleanSeed C a.control ∧ CleanSeed C a.guard

def AtMostOne (C : LinearCode κ I) (a : Lot I p) : Prop :=
  (MainOk C a ∧ CheckOk C a) ∨ (CleanSeed C a.spare ∧
    ((CheckOk C a ∧ (CleanSeed C a.data ∨ CleanSeed C a.tap)) ∨
    (MainOk C a ∧ (CleanSeed C a.control ∨ CleanSeed C a.guard))))

omit [DecidableEq I] [Fintype I] in
theorem clean_uniform (C : LinearCode κ I) : CleanSeed C (uniformColumn C) :=
  ⟨1, (one_smul _ _).symm⟩

omit [DecidableEq I] [Fintype I] in
theorem CleanSeed.mem {C : LinearCode κ I} {A : SeedColumn I p} (h : CleanSeed C A)
    {x : Wd} (hx : A x () ≠ 0) : x ∈ C := by
  obtain ⟨c, rfl⟩ := h
  by_contra hn
  apply hx
  rw [Matrix.smul_apply, uniformColumn, Matrix.of_apply, syndromeTarget,
    ite_eq_right (show x ∉ C.toAddSubgroup from hn), smul_zero]

omit [DecidableEq I] [Fintype I] in
theorem CleanSeed.shift {C : LinearCode κ I} {A : SeedColumn I p} (h : CleanSeed C A)
    (x : Wd) {d : Wd} (hd : d ∈ C) : A (x + d) () = A x () := by
  classical
  obtain ⟨c, rfl⟩ := h
  have he : x + d ∈ C ↔ x ∈ C :=
    ⟨fun hm => by simpa using C.sub_mem hm hd, fun hm => C.add_mem hm hd⟩
  exact congrArg (fun a : ℂ => c • a)
    (ite_congr (propext he) (fun _ => rfl) (fun _ => rfl))

theorem five_alternatives [Nonempty I] (C : LinearCode κ I) {n A}
    (h : (fiveSeed C).act n A) (hn : n ≤ 1) :
    ∃ a, A = Lot.state a ∧ AtMostOne C a := by
  obtain ⟨u, v, B, H, huv, hb, hh, rfl⟩ := pair_act h
  obtain ⟨d, m, D, F, hdm, hd, hm, rfl⟩ := pair_act hb
  obtain ⟨w, b, G, R, hwb, hg, hr, rfl⟩ := pair_act hh
  obtain ⟨a, e, T, E, hae, ht, he, rfl⟩ := pair_act hg
  have ok {k W} (hw : (seed C).act k W) (hk : k = 0) : CleanSeed C W :=
    seed_clean C W (hk ▸ hw)
  refine ⟨⟨D, F, T, E, R⟩, rfl, ?_⟩
  by_cases hf : m = 0
  · right
    refine ⟨ok hm hf, ?_⟩
    by_cases hj : b + e = 0
    · refine Or.inl ⟨⟨ok hr (by omega), ok he (by omega)⟩, ?_⟩
      by_cases hd' : d = 0
      · exact .inl (ok hd hd')
      exact .inr (ok ht (by omega))
    refine Or.inr ⟨⟨ok hd (by omega), ok ht (by omega)⟩, ?_⟩
    by_cases hb' : b = 0
    · exact .inl (ok hr hb')
    exact .inr (ok he (by omega))
  exact Or.inl ⟨⟨ok hd (by omega), ok ht (by omega)⟩, ok hr (by omega), ok he (by omega)⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
