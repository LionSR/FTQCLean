/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialCoding
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs

/-!
# The substitution rule detects an uncorrected block

A clean identity on an incoming polynomial word is correct on all
encoded inputs. It fails the stronger requirement on arbitrary
inputs even if arbitrary logical actions and coherent sums of
boundary factorizations are allowed. This example also checks that
the reset obligation survived passage from products to spans.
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

/-- A word in the larger Reed–Solomon code but outside the data code
has distance larger than the correction budget from every data word. -/
theorem out_of_sector (hp : 0 < f.degree) :
    ∃ x : W, ∀ E ∈ f.sector f.budget, ∀ a, E x a = 0 := by
  let U := reedSolomon f.points (f.degree + 1)
  let V := reedSolomon f.points (2 * f.degree + 1)
  have hl := f.length
  have hk := f.room
  have hle : ¬ V ≤ U := by
    intro h
    have hf := Submodule.finrank_mono h
    dsimp only [U, V] at hf
    rw [finrank_reedSolomon f.inj (by omega), finrank_reedSolomon f.inj (by omega)] at hf
    omega
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (V : Set W) ⊆ U from hle)
  refine ⟨x, ?_⟩
  intro E he
  refine Submodule.span_induction (p := fun T _ => ∀ a, T x a = 0) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨S, e, z, hs, het, _, rfl⟩ a
    rw [disturbed_apply]
    apply mul_eq_zero_of_right
    by_contra h
    have hc : x - e ∈ U := f.dit_support (a, x - e) h
    have hd : x - e ∈ V := reedSolomon_mono f.points (by omega) hc
    have hv : e ∈ V := by simpa using V.sub_mem hx hd
    have hn : e ≠ 0 := by
      intro hz
      rw [hz, sub_zero] at hc
      exact hx' hc
    have h₁ := card_lt_hammingNorm_add_of_mem_reedSolomon f.inj hv hn
    have h₂ := (hammingNorm_eq_support_card e).trans_le (card_le_card het)
    omega
  · exact fun _ => rfl
  · intro T Y _ _ ht hy a
    rw [Matrix.add_apply, ht, hy, zero_add]
  · intro c T _ ht a
    rw [Matrix.smul_apply, ht, smul_zero]

theorem raw_delay_excluded (hp : 0 < f.degree) (U : Space Σp one one) :
    (1 : Act Ωb one one) ∉ f.nativeBoundary.through (Clean one) (Clean one) U := by
  obtain ⟨x, hx⟩ := f.out_of_sector hp
  let y : LevelReduction.Wire one Ωb := fun _ => x
  intro h
  have he : (1 : Act Ωb one one) y y = 0 := by
    refine Submodule.span_induction (p := fun M _ => M y y = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨L, R, G, _, hr, _, rfl⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_eq_zero fun a _ => mul_eq_zero_of_left ?_ _
      exact Finset.prod_eq_zero (mem_univ ()) (hx _ (hr () rfl) (a ()))
    · rfl
    · intro M N _ _ hm hn
      rw [Matrix.add_apply, hm, hn, zero_add]
    · intro a M _ hm
      rw [Matrix.smul_apply, hm, smul_zero]
  exact one_ne_zero ((Matrix.one_apply_eq (α := ℂ) y).symm.trans he)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
