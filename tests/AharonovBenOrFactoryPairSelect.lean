/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.RecoveryCosetReserve
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.RecoveryFactoryPairSelect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation

/-! # Exact complementary-code syndrome checks over seven sites in `ZMod 11` -/

namespace FTQCLean.AharonovBenOr.FactoryPairSelect.Test

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private abbrev K := ZMod 11
private abbrev W := Fin 7 → K

private def nodes : W := ![1, 2, 3, 4, 5, 6, 7]
private def dual : W := ![7, 1, 2, 9, 10, 4, 1]
private def syndrome : W →+ (K × K) := twoMomentSyndrome nodes (fun i => dual i * nodes i)

private def firstKick : W := Pi.single 4 2
private def secondKick : W := Pi.single 5 10
private def wrongLeader : W := Pi.single 6 3
private def addKicks (_i : Fin 7) (a b : K) : K := a + b

example : syndrome firstKick = (1, 5) ∧ syndrome secondKick = (9, 10) := by
  decide

-- Checking the combined syndrome aliases the two-site error with a
-- different one-site leader. Checking the two inputs separately does not.
example : syndrome (firstKick + secondKick) = syndrome wrongLeader ∧
    hammingNorm (firstKick + secondKick) = 2 ∧ hammingNorm wrongLeader = 1 ∧
    (firstKick + secondKick - wrongLeader) 6 = 8 := by
  decide

example (baseline : K × K) :
    selectKick (baseline + syndrome firstKick) (baseline + syndrome secondKick)
      addKicks firstKick secondKick 0 0 = 0 := by
  have he : syndrome firstKick ≠ syndrome secondKick := by decide
  have hr : usePrimary (baseline + syndrome firstKick) (baseline + syndrome secondKick) ≠ true :=
    fun h => he ((report_agreement_iff syndrome baseline firstKick secondKick).mp h)
  rw [selectKick, ite_eq_right hr]
  funext i
  exact add_zero 0

-- Agreement at the same faulty site need not mean clean, but the
-- output stays on that one site.
example :
    hammingNorm (selectKick (syndrome firstKick) (syndrome firstKick) addKicks
      firstKick firstKick 0 0) = 1 := by
  decide

-- One already-spent primary charge still allows one bad reserve output;
-- the guarantee is one site, not a clean fallback unless two were spent.
example :
    hammingNorm (selectKick (syndrome firstKick) (syndrome 0) addKicks
      firstKick 0 secondKick 0) = 1 := by
  decide

private theorem nodes_injective : Function.Injective nodes := by
  intro i j
  revert i j
  decide

private theorem weight_ne_zero : ∀ i, dual i * nodes i ≠ 0 := by
  decide

private theorem no_small_kernel {x : W} (h : syndrome x = 0) (hw : hammingNorm x ≤ 2) :
    x = 0 :=
  kernel_two_sites_of_single_separation syndrome
    (twoMoment_single_separation nodes _ nodes_injective weight_ne_zero) h hw

-- Apply the general selector to the aliasing values, with budgets on
-- the four disjoint source regions and an arbitrary common report offset.
example (baseline : K × K) :
    hammingNorm (selectKick (baseline + syndrome firstKick) (baseline + syndrome secondKick)
      addKicks firstKick secondKick 0 0) ≤ 1 :=
  selectKick_two_faults syndrome (fun _ => no_small_kernel) addKicks (fun _ => add_zero 0)
    firstKick secondKick 0 0 (fa := 1) (fb := 1) (fc := 0) (fd := 0)
    (by decide) (by decide) (by decide) (by decide) (by decide) baseline

open Polynomial

private noncomputable def aliasPolynomial : Polynomial K :=
  (X - C 1) * (X - C 2) * (X - C 3) * (X - C 4)

private noncomputable def residual : W := fun i => aliasPolynomial.eval (nodes i)

private theorem alias_degree : aliasPolynomial.natDegree ≤ 4 := by
  unfold aliasPolynomial
  have ha : ((X - C 1) * (X - C 2) : Polynomial K).natDegree ≤ 2 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_sub_C, natDegree_X_sub_C]
  have hb : ((X - C 1) * (X - C 2) * (X - C 3) : Polynomial K).natDegree ≤ 3 := by
    refine natDegree_mul_le.trans ?_
    simpa only [natDegree_X_sub_C] using Nat.add_le_add_right ha 1
  refine natDegree_mul_le.trans ?_
  simpa only [natDegree_X_sub_C] using Nat.add_le_add_right hb 1

private theorem residual_code : residual ∈ reedSolomon nodes 5 := by
  apply mem_reedSolomon.mpr
  refine ⟨aliasPolynomial, (degree_le_of_natDegree_le alias_degree).trans_lt (by decide), ?_⟩
  intro i
  rfl

private theorem alias_eq :
    firstKick + secondKick = residual + wrongLeader := by
  funext i
  simp only [Pi.add_apply, residual, aliasPolynomial, eval_mul, eval_sub, eval_X, eval_C]
  revert i
  decide

private theorem residual_at_last : residual 6 = 8 := by
  simp only [residual, aliasPolynomial, eval_mul, eval_sub, eval_X, eval_C]
  decide

-- This is an actual mismatch in the radius-one coset leader. The
-- accepted difference is a polynomial with nonzero value at zero.
example :
    correctionLeader (reedSolomon nodes 5) (firstKick + secondKick) = wrongLeader ∧
      (firstKick + secondKick) - correctionLeader (reedSolomon nodes 5) (firstKick + secondKick) =
        residual ∧ aliasPolynomial.eval 0 = 2 := by
  have hg : (3 : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon nodes 5 : Set W) := by
    apply (ENat.add_le_add_iff_right (by simp : (5 : ℕ∞) ≠ ⊤)).mp
    change (3 : ℕ∞) + (5 : ℕ∞) ≤ ClassicalCode.minDist (reedSolomon nodes 5 : Set W) +
      ((5 : ℕ) : ℕ∞)
    rw [minDist_reedSolomon nodes_injective (by decide : 1 ≤ 5) (by decide)]
    decide
  have hv : residual ≠ 0 := by
    intro he
    have hh := congrFun he 6
    rw [residual_at_last] at hh
    exact (by decide : (8 : K) ≠ 0) hh
  obtain ⟨h₁, h₂, _⟩ := RecoveryCosetReserve.accepted_collision
    (reedSolomon nodes 5) residual_code hv alias_eq (q := 1) (by decide) hg
  refine ⟨h₁, h₂, ?_⟩
  simp only [aliasPolynomial, eval_mul, eval_sub, eval_X, eval_C]
  decide

end FTQCLean.AharonovBenOr.FactoryPairSelect.Test
