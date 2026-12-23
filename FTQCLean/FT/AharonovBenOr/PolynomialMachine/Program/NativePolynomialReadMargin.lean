/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialCoding
import FTQCLean.FT.AharonovBenOr.Network.Read.Population
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Gates

/-!
# Classical readout margin for the native polynomial code

After one admissible write and one additional displacement, the
word stays strictly inside the Reed–Solomon decoding radius.
This also holds for coherent linear combinations of errors.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

open RecoveryLaneFault

theorem sector_extra (hk : 0 < f.budget)
    {E : Matrix (I → ZMod p) (ZMod p) ℂ} (h : E ∈ f.sector f.budget)
    (x : Wd) (a : κ) (y : Wd) (ha : Adjacent (B := positionsOf I) (Q := fieldPorts p) x y) :
    E x a ≠ 0 → f.reportWord y = a := by
  change ∃ i : I, ∀ j : I, j ≠ i → x j = y j at ha
  obtain ⟨i, hi⟩ := ha
  refine Submodule.span_induction (p := fun M _ => M x a ≠ 0 → f.reportWord y = a)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨S, e, z, hs, he, _, rfl⟩ hn
    rw [disturbed_apply] at hn
    have hl := f.length
    have hroom := f.room
    have hd : f.degree < Fintype.card I := by omega
    have hh : wordSupport (y - (x - e)) ⊆ insert i S := by
      intro j hj
      rw [mem_insert]
      by_cases hji : j = i
      · exact Or.inl hji
      right
      apply he
      rw [mem_wordSupport] at hj ⊢
      rw [Pi.sub_apply, Pi.sub_apply, hi _ hji, sub_sub_cancel] at hj
      exact hj
    have hw : (insert i S).card ≤ S.card + 1 := card_insert_le _ _
    have hr := readoutDistance_of_support f.points f.inj hd hh (by omega)
    have hread := polynomialReadLabel_of_error f.points f.inj f.nz hd
      (right_ne_zero_of_mul hn) hr
    rwa [add_sub_cancel] at hread
  · simp
  · intro M N _ _ hm hn hmn
    by_cases hm' : M x a = 0
    · apply hn
      simpa only [Matrix.add_apply, hm', zero_add] using hmn
    exact hm hm'
  · intro c M _ hm hcm
    apply hm
    intro hz
    exact hcm (by rw [Matrix.smul_apply, hz, smul_zero])

theorem polynomial_margin [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    (polynomialCoding f hp hk).Margin where
  same _ h x a := f.sector_support h x a
  extra _ h x a he y ha := f.sector_extra hk h x a y ha he

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
