/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Candidate

/-!
# Translation laws on the checked candidate

With clean data and tap the amplitude is invariant under code
translations. With clean control and guard it is an eigenvector,
with eigenvalue determined by the observed phase word.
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

omit [DecidableEq I] in
theorem phase_add (z b d : Wd) : phase z (b + d) = phase z b * phase z d := by
  rw [phase, add_dotProduct, AddChar.map_add_eq_mul]
  rfl

omit [DecidableEq I] in
theorem kernel_add (z b d : Wd) :
    phaseKernel z (b + d) = phase z d * phaseKernel z b := by
  rw [phaseKernel, phase_add, phaseKernel]
  ring

variable {C : LinearCode (ZMod p) I} {a : Lot I p} {r : I → TripleField p}

theorem MainOk.invariant (h : MainOk C a) (r : Records) (x : Wd) {d : Wd} (hd : d ∈ C) :
    candidate a r (x + d) () = candidate a r x () := by
  change (∑ b, compareTerm a r (x + d) b) = ∑ b, compareTerm a r x b
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold compareTerm
  rw [show x + d - b = x - b + d by abel, h.1.shift _ hd,
    show viewData r - (x - b + d) = viewData r - (x - b) + -d by abel,
    h.2.shift _ (C.neg_mem hd)]

theorem CheckOk.eigen (h : CheckOk C a) (r : Records) (x : Wd) {d : Wd} (hd : d ∈ C) :
    candidate a r (x + d) () = phase (viewPhase r) d * candidate a r x () := by
  change (∑ b, compareTerm a r (x + d) b) =
    phase (viewPhase r) d * ∑ b, compareTerm a r x b
  rw [← Equiv.sum_comp (Equiv.addRight d), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change compareTerm a r (x + d) (b + d) = _
  unfold compareTerm
  rw [add_sub_add_right_eq_sub, kernel_add, h.1.shift _ hd,
    show viewGuard r - (b + d) = viewGuard r - b + -d by abel,
    h.2.shift _ (C.neg_mem hd), mul_assoc]

theorem clean_views (hm : MainOk C a) (hc : CheckOk C a) {x : Wd}
    (hx : candidate a r x () ≠ 0) :
    viewData r ∈ C ∧ viewGuard r ∈ C ∧ viewPhase r ∈ C.dual := by
  obtain ⟨b, hd, ha, he, hb⟩ := term_present hx
  refine ⟨?_, ?_, LinearCode.mem_dual.mpr ?_⟩
  · simpa using C.add_mem (hm.2.mem ha) (hm.1.mem hd)
  · simpa using C.add_mem (hc.2.mem he) (hc.1.mem hb)
  intro d h
  have hh := (hc.eigen r x h).symm.trans (hm.invariant r x h)
  have hp : phase (viewPhase r) d = 1 :=
    mul_right_cancel₀ hx (hh.trans (one_mul _).symm)
  rw [phase, ← (QuditPauli.phaseChar p).map_zero_eq_one] at hp
  exact ZMod.injective_stdAddChar hp

end

end FTQCLean.AharonovBenOr.PolynomialMachine
