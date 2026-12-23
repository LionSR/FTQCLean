/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Feed

/-!
# Preparing the private decoder registers

Before copying the input each symbol waits for a fresh blank on
its own lane. Each compromised pair contributes to the same set
of exceptions for the data and the blank.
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

def readPair (p : ℕ) [Fact p.Prime] :
    Program (polynomialAlphabet p) (cell p) ((cell p).pair (cell p)) :=
  ((blank p).par (single .idle) rfl).route (Wiring.addLeft _) (Wiring.refl _)

theorem readPair_clean {A : Matrix (κ × κ) κ ℂ} (h : (readPair p).act 0 A)
    (t : κ × κ) (x : κ) (hn : A t x ≠ 0) : t.1 = 0 ∧ t.2 = x := by
  obtain ⟨B, hb, rfl⟩ := Program.route_act h
  obtain ⟨C, D, hc, hd, rfl⟩ := Program.par_clean hb
  change C t.1 () * D t.2 x ≠ 0 at hn
  rw [blank_matrix C hc, idle_matrix D hd, Matrix.of_apply, Matrix.one_apply] at hn
  by_cases ht : t.1 = 0
  · refine ⟨ht, ?_⟩
    by_contra he
    simp [he] at hn
  simp [ht] at hn

variable [Nonempty I]

def readBank (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (p : ℕ) [Fact p.Prime] :
    Program.Batch (fun _ : I => readPair p) 1 :=
  Program.Batch.assemble _ (fun _ => rfl)

theorem readBank_spread {n : ℕ} {A : Matrix (I → κ × κ) Wd ℂ}
    (h : (readBank I p).program.act n A)
    {t : I → κ × κ} {x : Wd} (hn : A t x ≠ 0) :
    ∃ s : Finset I, s.card ≤ n ∧ ∀ i ∉ s, (t i).1 = 0 ∧ (t i).2 = x i := by
  obtain ⟨k, M, rfl, hm, rfl⟩ := (readBank I p).factors h
  refine ⟨univ.filter (fun i => k i ≠ 0), Program.count_failed k, ?_⟩
  intro i hi
  have hz : k i = 0 := by simpa using hi
  rw [Matrix.piKron_apply] at hn
  exact readPair_clean (hz ▸ hm i) _ _ ((prod_ne_zero_iff.mp hn) i (mem_univ _))

end

end FTQCLean.AharonovBenOr.PolynomialMachine
