/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Slice
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Recovery
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.FourierStage

/-!
# Physical clean reset and noisy confinement

These are different requirements. The range proof handles an
arbitrary incoming block on each clean branch. A marked branch
is only required to confine errors on a correctable input.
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

open NativeReset

theorem window_sector {s : Finset I} {n : ℕ} (hs : s.card ≤ n)
    {R : Matrix Wd κ ℂ} (h : R ∈ Window s f.encodeWord) : R ∈ f.sector n := by
  refine (show Window s f.encodeWord ≤ f.sector n from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hd, rfl⟩
  have hu := product_support (Q := fieldPorts p) (S := positionsOf I) (s := s) (R := D) hd
  exact f.site_sector (hu.mem_siteErrors hs)

variable [Nonempty I]

theorem physical_repair_reset {A} (ha : f.physicalRepair.act 0 A) : f.Resets A := by
  obtain ⟨B, D, hb, hd, rfl⟩ := LevelReduction.Program.seq_clean ha
  obtain ⟨T, R, ht, hr, rfl⟩ := LevelReduction.Program.seq_clean hb
  obtain ⟨P, F, hp, hf, rfl⟩ := LevelReduction.Program.seq_clean ht
  rw [spin_exact _ _ hf, spin_exact _ _ hd, negative_weight]
  apply f.resets_of_columns
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← QuantumCircuit.UnitaryCircuit.op_adjoint]
  have hv := f.forward_invariant _ (PolynomialMachine.dit_inside Low hp v)
  exact f.inverse_encoded _ (PolynomialMachine.dit_inside High hr _)
    (dit_preserves High hr (zeroLabelCode_le f.points f.nz _) hv)

theorem physical_repair_sector (hk : 0 < f.budget) {n A}
    (hn : n ≤ 1) (ha : f.physicalRepair.act n A) {R}
    (hr : R ∈ f.sector f.budget) : A * R ∈ f.sector n := by
  refine Submodule.span_induction (p := fun T _ => A * T ∈ f.sector n) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨s, e, z, hs, he, hz, rfl⟩
    obtain ⟨t, ht, hm⟩ := f.repair_moves hk (e := e) (z := z)
      ((card_le_card he).trans hs) ((card_le_card hz).trans hs) hn ha
    apply f.window_sector ht
    simpa only [union_empty] using hm _ (t := ∅) (by simpa using hn) (window_unit _ _)
  · simp
  · intro U V _ _ hu hv
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hu hv
  · intro c U _ hu
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ hu

theorem physical_repair_restores (hk : 0 < f.budget) {A} (ha : f.physicalRepair.act 0 A) :
    Reset f.nativeBoundary f.encodeWord A :=
  ⟨f.physical_repair_reset ha, fun _ hr =>
    f.sector_zero (f.physical_repair_sector hk (by decide) ha hr)⟩

theorem physical_repair_confines (hk : 0 < f.budget) {n A}
    (hn : n ≤ 1) (ha : f.physicalRepair.act n A) :
    ContainsErrors f.nativeBoundary A :=
  fun _ hr => f.sector_mono (hn.trans hk) (f.physical_repair_sector hk hn ha hr)

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
