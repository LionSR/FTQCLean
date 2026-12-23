/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gates.Names.Finite
import FTQCLean.FT.AharonovBenOr.Gates.CSS.Presentation

/-!
# Theorem 8 needs effective input data, even modulo phases

The obstruction uses a fixed swap on three Boolean wires and
an ordinary computable function of an integer precision. It
persists with no bound at all on the classical running time.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

open LevelReduction

abbrev wires := CSSGates.triple.ports
abbrev States := Wire wires CSSGates.bit
abbrev Gates := Matrix.unitaryGroup States ℂ

def high : States := CSSGates.triple.unpack.symm CSSGates.top
def low : States := CSSGates.triple.unpack.symm CSSGates.origin
def anchor : States := CSSGates.triple.unpack.symm CSSGates.below

def fixedSwap : Gates := permutation (Equiv.swap high low)

def library {m : ℕ} (H : Fin m → Gates) : Target.SetUp CSSGates.bit :=
  ⟨false, wires, Set.range H⟩

theorem theorem8_obstruction :
    ∃ (m : ℕ) (H : Fin m → Gates), (library H).Valid ∧
      ∀ w : ℕ → List (Fin m), Computable w → ¬Approximates H fixedSwap w := by
  have hl : low ≠ high := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.origin ≠ CSSGates.top)
  have hh : anchor ≠ high := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.below ≠ CSSGates.top)
  have hk : anchor ≠ low := CSSGates.triple.unpack.symm.injective.ne
    (by decide : CSSGates.below ≠ CSSGates.origin)
  have hv := CSSGates.presentation_valid
  obtain ⟨m, H, hu, h⟩ := no_finite_compiler hl hh hk hv.universal CSSGates.presentation_finite
  exact ⟨m, H, ⟨hv.alphabet_size, hv.fan_in, hu⟩, h⟩

end

end FTQCLean.AharonovBenOr.GateNames
