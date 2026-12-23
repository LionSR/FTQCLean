/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineEmpty
import FTQCLean.FT.AharonovBenOr.Hardware.Universal.PolynomialMachineSynthesize

/-!
# Routing a prescribed physical dilation workspace

A single active allocation tick installs an arbitrary input and
blanks the output and work registers. The initial register can be
empty.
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

attribute [local instance] prime17
local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "F₁" => fieldPorts 17

variable (L : Layout (fieldPorts 17) X) (M : Layout (fieldPorts 17) Y)

abbrev rightOccupied (E : Layout F₁ Z) [Occupied E] : Occupied (L.pair E) :=
  ⟨(Occupied.site (L := E)).map Sum.inr⟩

variable (E : Layout (fieldPorts 17) Z) [Occupied E]

def interchange : Wiring (M.pair (L.pair E)) (L.pair (M.pair E)) :=
  (Wiring.assoc M L E).symm.trans
    (((Wiring.flip M L).pair (Wiring.refl E)).trans (Wiring.assoc L M E))

def enter : Program G₁₇ L (M.pair (L.pair E)) :=
  letI := rightOccupied M E
  (reserve L (M.pair E)).route (Wiring.refl L) (interchange L M E)

def inset : X ↪ Y × (X × Z) :=
  (Function.Embedding.sectL X (origin (M.pair E))).trans
    (interchange L M E).basis.symm.toEmbedding

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

theorem enter_exact : (enter L M E).Exact (basisInclusion (inset L M E)) := by
  let := rightOccupied M E
  intro A ha
  unfold enter at ha
  rw [(reserve_exact L (M.pair E)).route _ _ _ ha]
  ext x y
  rw [Matrix.submatrix_apply, columnsOf, Matrix.of_apply, basisInclusion,
    Matrix.submatrix_apply, Matrix.one_apply]
  change (if (interchange L M E).basis x = (y, origin (M.pair E)) then (1 : ℂ) else 0) =
    if x = (interchange L M E).basis.symm (y, origin (M.pair E)) then 1 else 0
  simp only [Equiv.eq_symm_apply]

include L in
omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem environment_code (I : Type) :
    Nonempty (I ↪ X × (Option I → Q₁)) := by
  classical
  refine ⟨⟨fun i => (origin L, fun j => if j = some i then 1 else 0), ?_⟩⟩
  intro x y h
  have he := congrFun (Prod.mk.inj h).2 (some x)
  by_contra hn
  simp [hn] at he

end

end FTQCLean.AharonovBenOr.PolynomialMachine
