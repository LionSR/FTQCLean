/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.BoundaryChannel
import FTQCLean.FT.AharonovBenOr.Network.Induction.Aligned
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.FaultyReadout

/-!
# Native polynomial comparison maps for recursive simulation

The recovery circuit gives a complete decoder. The classical
label is the Reed–Solomon decoder applied to all physical reports.
Alignment proves that this actual readout implements the comparison,
including for coherent sums of errors on different sets of sites.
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

abbrev fieldPorts (p : ℕ) [Fact p.Prime] : Ports := Ports.of (ZMod p)

abbrev positionsOf (I : Type) [Fintype I] [DecidableEq I] : Ports := Ports.of I

def nativeBoundary : Boundary (fieldPorts p) (words (positionsOf I) (fieldPorts p)) where
  read := f.Reads
  write E := E ∈ f.sector f.budget
  pair h g := h _ g

def reportWord : W → Q := polynomialReadLabel f.points f.degree

theorem sector_support {E : Op} (h : E ∈ f.sector f.budget) (x : W) (a : Q) :
    E x a ≠ 0 → f.reportWord x = a := by
  refine Submodule.span_induction (p := fun M _ => M x a ≠ 0 → f.reportWord x = a)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨S, e, z, hs, he, _, rfl⟩ hn
    rw [disturbed_apply] at hn
    have hl := f.length
    have hk := f.room
    have hd : f.degree < Fintype.card I := by omega
    have hr := readoutDistance_of_support f.points f.inj hd he (by omega)
    have hread := polynomialReadLabel_of_error f.points f.inj f.nz hd
      (right_ne_zero_of_mul hn) hr
    rwa [sub_add_cancel] at hread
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

def polynomialCoding [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    Coding (fieldPorts p) (positionsOf I) where
  letter := (0 : Q)
  cut := f.nativeBoundary
  encode := f.encodeWord
  gram := f.encodeWord_gram
  writes := f.encoder_mem _
  decode := aligned (f.comparisonDecoder hp hk).family f.reportWord (0 : Q)
  tp := aligned_tp _ _ _ (f.comparisonDecoder hp hk).complete
  reads i E he :=
    aligned_read _ _ _ i (f.sector_support he) ((f.comparisonDecoder hp hk).reads _ E he)
  report := f.reportWord
  support := aligned_support _ _ _

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
