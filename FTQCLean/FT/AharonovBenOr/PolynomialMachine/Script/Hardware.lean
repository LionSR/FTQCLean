/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Moves
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Carries

/-!
# Installed hardware for a charged program

A branch law on layouts descends to arbitrary Kraus histories of
the same circuit with any injective event numbering. The marked
budget includes previously damaged columns.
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

open LevelReduction.Layout

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} {m ℓ : ℕ}

local notation "Γi" => Ports.of I

variable {c : Coding (fieldPorts p) (Ports.of I)}
  {P : Program (polynomialAlphabet p) (L.many I) (M.many I)}
  {V : Act (fieldPorts p) M.ports L.ports} {U : Space (fieldPorts p) M.ports L.ports}

theorem Moves.carries (hc : SiteCode c ℓ) (hk : 1 ≤ ℓ) (hv : V ∈ U)
    (hp : Moves P 1 (L.encoded c.encode) (M.encoded c.encode * readGate M L V))
    {u : Stage G₁ m Γi L.ports M.ports} (he : u.forget = P.net) :
    Carries c u U := by
  intro h d i n hn T ht
  let F := (u.run h d).op i
  have ha : P.act (u.fired h) (readStage I M L F) := by
    refine ⟨_, ?_, rfl⟩
    rw [← he]
    exact Net.run_branch h d u i
  obtain ⟨s, hs, hm⟩ := hp (by omega) ha
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun N _ => blocks F * N ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨t, R, ht, hr, rfl⟩
    have hm' := hm (t := t) _ ((Nat.add_le_add_right ht _).trans hn)
      (read_insert (L := L) c.encode R hr)
    rw [readStage_mul] at hm'
    have he' : (s ∪ (t : Finset I)).card ≤ ℓ :=
      (card_union_le _ _).trans ((Nat.add_le_add hs ht).trans (by omega))
    have hr' := leave_window hc hv he' hm'
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at hr'
    exact hr'
  · simp
  · intro a b _ _ ha hb
    rw [Matrix.mul_add]
    exact W.add_mem ha hb
  · intro a b _ hb
    rw [Matrix.mul_smul]
    exact W.smul_mem a hb

end

end FTQCLean.AharonovBenOr.PolynomialMachine
