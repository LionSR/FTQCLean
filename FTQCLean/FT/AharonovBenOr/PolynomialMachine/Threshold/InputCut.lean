/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Loader
import FTQCLean.FT.AharonovBenOr.Network.Read.Loader

/-!
# The noisy loader meets the native polynomial cut

The output column on each external basis value is the corresponding
column of a correctable writer. This assertion also covers arbitrary
changes on the input sites allocated to damaged previous levels.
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

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) (hb : f.budget = 1)

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp
local notation "Pc" => polynomialCoding f hp hk


omit [Nonempty I] in
theorem window_slice (a : κ) {s : Finset I} {M : Matrix Wd Unit ℂ}
    (h : M ∈ Window s (f.encodeWord * freshState a)) :
    ∃ E ∈ Window s f.encodeWord, M = E * freshState a := by
  induction h using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨D, hd, rfl⟩ := hm
    exact ⟨_, Submodule.subset_span ⟨D, hd, rfl⟩, (Matrix.mul_assoc _ _ _).symm⟩
  | zero => exact ⟨0, Submodule.zero_mem _, (Matrix.zero_mul _).symm⟩
  | add M N _ _ hm hn =>
    obtain ⟨E, he, rfl⟩ := hm
    obtain ⟨F, hf, rfl⟩ := hn
    exact ⟨_, Submodule.add_mem _ he hf, (Matrix.add_mul _ _ _).symm⟩
  | smul z M _ hm =>
    obtain ⟨E, he, rfl⟩ := hm
    exact ⟨_, Submodule.smul_mem _ z he, (Matrix.smul_mul _ _ _).symm⟩

theorem linear_sector : LinearWrites Pc :=
  ⟨Submodule.zero_mem (f.sector f.budget),
    fun _ _ => (f.sector f.budget).add_mem, fun z _ => (f.sector f.budget).smul_mem z⟩

theorem loader_supplies : LevelReduction.Reader.Supplies Pc 1 f.physicalLoader.net := by
  intro n s hs T ht x a hx
  have ht' : f.physicalLoader.act n T := ⟨_, ht, rfl⟩
  obtain ⟨t, hts, hm⟩ := f.physicalLoader_window (s := s) (x := x) (a := a) ht' hs hx
  obtain ⟨E, he, hE⟩ := f.window_slice a hm
  refine ⟨E, f.window_sector (hts.trans (hs.trans hk)) he, ?_⟩
  intro y
  exact (fresh_column x T y ()).symm.trans
    ((congrArg (fun M => M y ()) hE).trans (fresh_column a E y ()))

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
