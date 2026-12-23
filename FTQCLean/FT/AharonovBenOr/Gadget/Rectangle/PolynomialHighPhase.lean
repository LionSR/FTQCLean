/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialPhases
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.PhysicalChoi

/-!
# Why the controlled phase of §4.4 cannot close §4.6 as printed

At m = 3d+1 there are two degree-2d words of nonzero logical
labels with disjoint physical support. A product of arbitrary
diagonal two-letter matrices satisfies a multiplicative rectangle
identity on these words and zero. A logical controlled phase violates
it, even allowing an arbitrary nonzero common scalar.

This test concerns the last gate after degree increase in the
published teleportation argument. It does not concern the low-degree
case of Lemma 1, and does not exclude other teleportation circuits.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open Polynomial

omit [DecidableEq I] in
theorem label_supported (g : Polynomial Q) (n : ℕ) (h : g.natDegree ≤ n) :
    polynomialLabelKet f.points f.nz n (g.eval 0) (fun i => g.eval (f.points i)) ≠ 0 := by
  have hm : (fun i => g.eval (f.points i)) - (fun _ : I => g.eval 0) ∈
      zeroLabelCode f.points f.nz n := by
    apply (mem_polynomialLabelFiber_iff _ _ _ _ _).mpr
    exact ⟨⟨⟨g, Polynomial.mem_degreeLT.mpr ((degree_le_of_natDegree_le h).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n))⟩, rfl⟩, fun _ => rfl⟩
  unfold polynomialLabelKet syndromeTarget
  have ht : (fun i => g.eval (f.points i)) - (fun _ : I => g.eval 0) ∈
      (zeroLabelCode f.points f.nz n).toAddSubgroup := hm
  rw [ite_eq_left ht]
  exact polynomialSampleScale_ne_zero f.points f.nz n

omit [DecidableEq I] in
theorem disjoint_high_words (hp : 0 < f.degree) :
    ∃ (x y : W) (a b : Q), a ≠ 0 ∧ b ≠ 0 ∧
      polynomialLabelKet f.points f.nz (2 * f.degree) a x ≠ 0 ∧
      polynomialLabelKet f.points f.nz (2 * f.degree) b y ≠ 0 ∧
      ∀ i, x i = 0 ∨ y i = 0 := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset I))
    (n := 2 * f.degree) (by rw [card_univ, f.length]; omega)
  have ht : sᶜ.card ≤ 2 * f.degree := by
    rw [card_compl, f.length, hs]
    omega
  have left := locator_exact_zero_word f.points f.inj s (fun i _ => f.nz i)
  have right := locator_exact_zero_word f.points f.inj sᶜ (fun i _ => f.nz i)
  refine ⟨_, _, _, _, left.1, right.1, f.label_supported (locator f.points s) _
    (by rw [natDegree_locator, hs]), f.label_supported (locator f.points sᶜ) _
    (by rw [natDegree_locator]; exact ht), ?_⟩
  intro i
  by_cases hi : i ∈ s
  · exact Or.inl ((left.2 i).mpr hi)
  exact Or.inr ((right.2 i).mpr (mem_compl.mpr hi))

def HighPhase (c : Q) (D : I → Q → Q → ℂ) (r : ℂ) : Prop :=
  ∀ (x y : W) (a b : Q),
    polynomialLabelKet f.points f.nz (2 * f.degree) a x ≠ 0 →
    polynomialLabelKet f.points f.nz (2 * f.degree) b y ≠ 0 →
    (∏ i, D i (x i) (y i)) = r * QuditPauli.phaseChar p (c * (a * b))

omit [DecidableEq I] in
theorem high_phase_impossible (hp : 0 < f.degree) {c : Q} (hc : c ≠ 0)
    (D : I → Q → Q → ℂ) {r : ℂ} (hr : r ≠ 0) : ¬ f.HighPhase c D r := by
  obtain ⟨x, y, a, b, ha, hb, hx, hy, hxy⟩ := f.disjoint_high_words hp
  have hz : polynomialLabelKet f.points f.nz (2 * f.degree) 0 (0 : W) ≠ 0 := by
    simpa only [eval_zero, Pi.zero_def] using f.label_supported 0 (2 * f.degree) (by simp)
  intro h
  have he : (∏ i, D i (x i) (y i)) * (∏ i, D i ((0 : W) i) ((0 : W) i)) =
      (∏ i, D i (x i) ((0 : W) i)) * (∏ i, D i ((0 : W) i) (y i)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rcases hxy i with hi | hi
    · simp only [hi, Pi.zero_apply, mul_comm]
    simp only [hi, Pi.zero_apply]
  rw [h x y a b hx hy, h 0 0 0 0 hz hz, h x 0 a 0 hx hz, h 0 y 0 b hz hy] at he
  simp only [zero_mul, mul_zero, AddChar.map_zero_eq_one, mul_one] at he
  have hphase := mul_left_cancel₀ hr ((mul_right_cancel₀ hr he).trans (mul_one r).symm)
  rw [← (QuditPauli.phaseChar p).map_zero_eq_one] at hphase
  exact (mul_ne_zero hc (mul_ne_zero ha hb)) (QuditPauli.phaseChar_injective p hphase)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
