/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.PolynomialCoding
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Pairs
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Step

/-!
# The protected polynomial SUM satisfies the wire-factor rule

This connects the full charged, two-pass native channel to the
same local submodule used in the substitution theorem. It is an
inclusion for the native interpreter. Compiling the interpreter's
internal vertices into a closed recipe alphabet is a separate step.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Dq" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Dq ℂ
local notation "Rows" => Matrix Dq W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open LevelReduction

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

def sumOnWires (p : ℕ) [Fact p.Prime] : Act (fieldPorts p) two two :=
  (logicalSUM p).submatrix (twoBasis (fieldPorts p)) (twoBasis (fieldPorts p))

theorem sumOnWires_tp (p : ℕ) [Fact p.Prime] :
    (KrausFamily.single (sumOnWires p)).IsTP := by
  have h : (KrausFamily.single (logicalSUM p)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, logicalSUM_gram]
  exact h.reindex (twoBasis (fieldPorts p)) (twoBasis (fieldPorts p))

theorem two_outputs (L R : Op) :
    bank (A := two) (X := Σp) (Q := Ωb) (doublet L R) =
      (outputPair L R).submatrix (collect two Γi Σp).symm (twoBasis Σp) := by
  exact two_bank (Q := Ωb) (X := Σp) L R

theorem two_inputs (L R : Rows) :
    bank (A := two) (Q := Σp) (X := Ωb) (doublet L R) =
      (inputPair L R).submatrix (twoBasis Σp) (collect two Γi Σp).symm := by
  exact two_bank (Q := Σp) (X := Ωb) L R

def sumContract : Space Ωb two two :=
  f.nativeBoundary.through (Clean two) (Clean two) (Submodule.span ℂ {sumOnWires p})

def pairedBlocks (T : Both) : Act Ωb two two :=
  LevelReduction.blocks (A := two) (B := two) (S := Γi) (Q := Σp) T

private theorem rearrange_sum {X Y U V : Type} [Fintype Y] [Fintype V]
    (d : U ≃ X) (e : V ≃ Y) (T : Matrix X Y ℂ) (G : Matrix Y Y ℂ) (M : Matrix Y X ℂ) :
    (T * G * M).submatrix d d =
      T.submatrix d e * G.submatrix e e * M.submatrix e d := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem native_sum_term {L R : Rows} (hl : f.Reads L) (hr : f.Reads R)
    {E F : Op} (he : E ∈ f.sector f.budget) (hf : F ∈ f.sector f.budget) :
    pairedBlocks (outputPair E F * logicalSUM p * inputPair L R) ∈ f.sumContract := by
  have h := f.nativeBoundary.factor (U := Submodule.span ℂ {sumOnWires p})
    (L := doublet L R) (R := doublet E F)
    (allows_pair hl hr) (allows_pair he hf) (Submodule.subset_span (Set.mem_singleton _))
  rw [two_inputs, two_outputs] at h
  have hv := rearrange_sum (collect two Γi Σp).symm (twoBasis Σp)
    (outputPair E F) (logicalSUM p) (inputPair L R)
  exact (congrArg (fun M => M ∈ f.sumContract) hv).mpr h

theorem native_sum_rule {T : Both} {n : ℕ} (h : f.SumHandoff n T) (hn : n ≤ f.budget) :
    pairedBlocks T ∈ f.sumContract := by
  obtain ⟨L, R, Y, hl, hr, hy, rfl⟩ := h
  refine Submodule.span_induction
    (p := fun M _ => pairedBlocks (M * logicalSUM p * inputPair L R) ∈ f.sumContract)
    ?_ ?_ ?_ ?_ (f.pair_sector_mono hn hy)
  · rintro _ ⟨E, he, F, hf, rfl⟩
    exact f.native_sum_term hl hr he hf
  · rw [Matrix.zero_mul, Matrix.zero_mul]
    exact f.sumContract.zero_mem
  · intro M N _ _ hm hn
    rw [Matrix.add_mul, Matrix.add_mul]
    exact f.sumContract.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul, Matrix.smul_mul]
    exact f.sumContract.smul_mem a hm

variable [Nonempty I] (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A]
    (c : f.GuardClock (withTurns w) ↪ A) (F : Finset A)

/-- Span over all installed physical replacements and their hidden outcomes. -/
def nativeResponse : Space Σp (grid two Γi) (grid two Γi) :=
  Submodule.span ℂ {T | ∃ (d e : f.NativeStation (withTurns w)), ∃ i,
    (f.protectedSUM hp c F d e).op i = T}

theorem native_local_rule (hk : 0 < f.budget) (h : (hits c F).card ≤ 1) :
    grouping (f.nativeResponse hp c F) ≤ f.sumContract := by
  rintro _ ⟨T, ht, rfl⟩
  refine Submodule.span_induction (p := fun M _ => pairedBlocks M ∈ f.sumContract)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, e, i, rfl⟩
    exact f.native_sum_rule (f.protectedSUM_handoff hp c F d e hk h i) (h.trans hk)
  · exact f.sumContract.zero_mem
  · intro M N _ _ hm hn
    exact f.sumContract.add_mem hm hn
  · intro a M _ hm
    exact f.sumContract.smul_mem a hm

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
