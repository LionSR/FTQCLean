/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Accepted
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Resolved
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Erase

/-!
# Private selection and the reserve

If the tap, data, guard and control are clean then any nonzero
candidate record is accepted by every undamaged decoder, even when
its private view has one corrupted letter. If a preparation fault
leads to rejection, only the reserve will be retained.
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

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

open Classical in
def selectPair (C : LinearCode κ I) : Decision I (κ × κ) (TripleField p) :=
  fun _ r => if Accepted C r then Equiv.refl _ else Equiv.prodComm _ _

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem accept_view (hm : MainOk C a) (hc : CheckOk C a) (hn : candidate a r ≠ 0)
    {s : Finset I} (hs : s.card ≤ 1) {u : Records} (hu : Agrees s r u) : Accepted C u := by
  have hx : ∃ x, candidate a r x () ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i _ => h i)
  obtain ⟨_, hx⟩ := hx
  obtain ⟨hd, he, hz⟩ := clean_views hm hc hx
  refine ⟨s, hs, ⟨_, hd, ?_⟩, ⟨_, he, ?_⟩, ⟨_, hz, ?_⟩⟩
  · exact fun i hi => congrArg (fun z => z.1.1) (hu i hi).symm
  · exact fun i hi => congrArg (fun z => z.1.2) (hu i hi).symm
  exact fun i hi => congrArg Prod.snd (hu i hi).symm

theorem perfect_decisions (hm : MainOk C a) (hc : CheckOk C a) (hn : candidate a r ≠ 0)
    {s : Finset I} (hs : s.card ≤ 1) : Reliable s (selectPair C) r := by
  intro i _ u hu
  unfold selectPair
  rw [ite_eq_left (accept_view hm hc hn hs hu),
    ite_eq_left (accept_view hm hc hn hs (fun _ _ => rfl))]

theorem accept_map (h : Accepted C r) (A B : SeedColumn I p) :
    decided (selectPair C) r * zipped A B = zipped A B := by
  ext x j
  rw [decided, perm_pull]
  unfold selectPair
  rw [ite_eq_left h]
  rfl

theorem reject_map (h : ¬Accepted C r) (A B : SeedColumn I p) :
    decided (selectPair C) r * zipped A B = zipped B A := by
  ext x j
  rw [decided, perm_pull]
  unfold selectPair
  rw [ite_eq_right h]
  exact mul_comm _ _

theorem checks_effective (C : LinearCode κ I) :
    Effective (selectPair C) 1 (examined (idealLot C))
      (besideFresh (uniformColumn C) (uniformColumn C)) := by
  intro s hs r
  let b := perfect C
  have hm : MainOk C b := ⟨clean_uniform C, clean_uniform C⟩
  have hc : CheckOk C b := ⟨clean_uniform C, clean_uniform C⟩
  rw [show idealLot C = b.state from rfl, examined_rows]
  by_cases hn : candidate b r = 0
  · left
    ext
    simp [zipped, hn]
  refine Or.inr ⟨perfect_decisions hm hc hn hs, ?_⟩
  rw [accept_map (accept_view hm hc hn hs (fun _ _ => rfl))]
  obtain ⟨c, he⟩ := perfect_candidate hm hc r
  rw [he]
  have hv : zipped (c • uniformColumn C) b.spare =
      c • besideFresh (uniformColumn C) (uniformColumn C) := by
    ext x j
    exact mul_assoc _ _ _
  rw [hv]
  exact Submodule.smul_mem _ _ (window_unit _ _)

end

end FTQCLean.AharonovBenOr.PolynomialMachine
