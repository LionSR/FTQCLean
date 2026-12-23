/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Input.UniversalHeadline
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.ControlSeparation
import FTQCLean.FT.AharonovBenOr.Gadget.Target.Examples

/-!
# An actual controlled addition and a change of logical labels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open PhysicalClock Entrance Target TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

namespace InputTest

attribute [local instance] Thirteen.prime

local notation "Σ₁₇" => fieldPorts 17
local notation "Δ" => PrimeInput.code Thirteen.frame Thirteen.positive
local notation "M" => PrimeInput.printedSum 17

-- One actual SUM, with units in the same fixed field as the recursive benchmark.
example : (M).circuit.ticks = 1 ∧ (M).circuit.events.length = 1 ∧
    (M).Acts Δ (0 : ZMod 17) :=
  ⟨rfl, rfl, PrimeInput.printed_acts _ _⟩

example : (PrimeInput.plane 17).Valid ∧ (PrimeInput.plane 17).letters.Finite ∧
    (PrimeInput.gate 17).Acts Δ (PrimeInput.plane 17).blank :=
  ⟨PrimeInput.valid (by decide), PrimeInput.finite _, PrimeInput.plane_acts _ _⟩

-- Fix the blank, exchange 1 and 2. This changes neither the code projector
-- nor the applicability of the original recovery. The printed SUM now fails.
example {H : Alphabet Σ₁₇} (v : Script H (positionsOf (Fin 13)) (positionsOf (Fin 13)))
    (q : ℕ) :
    let e := Equiv.swap (α := Σ₁₇) (1 : ZMod 17) (2 : ZMod 17)
    ((Δ).reindex e).column (0 : ZMod 17) = (Δ).column (0 : ZMod 17) ∧
    ((Δ).reindex e).embed * ((Δ).reindex e).embedᴴ = (Δ).embed * (Δ).embedᴴ ∧
    (Corrects Δ q v → Corrects ((Δ).reindex e) q v) ∧
    (RecoveryRange Δ v → RecoveryRange ((Δ).reindex e) v) ∧
    ¬(M).Acts ((Δ).reindex e) (0 : ZMod 17) :=
  Control.Acts.mismatch (D := M) (c := Δ) (v := v) (q := q)
    (o := (0 : ZMod 17)) (a := (1 : ZMod 17)) (b := (2 : ZMod 17))
    (PrimeInput.printed_acts Thirteen.frame Thirteen.positive)
    (show (0 : ZMod 17) ≠ 1 by decide) (show (0 : ZMod 17) ≠ 2 by decide)
    (show (2 : ZMod 17) ≠ 1 by decide)

end InputTest

variable {W : SetUp Q}

-- The protected execution has no input-value or output-function parameter.
example (h : Definition20 (alphabet W) W S q 1) (D : Control (alphabet W).clocked)
    (hf : W.letters.Finite) (hq : 2 ≤ q) [Nonempty A] [Nonempty B]
    (u : Net (alphabet W).clocked J A B) (ht : u.Timed)
    (hd : D.Acts h.code W.blank) {ε : ℝ} (hε : 0 < ε) :
    let Y := h.library D hf (show 2 * 1 ≤ q from hq)
    let z := h.encodeRun D hf Nat.one_pos hq u ht ε
    z.level = depth 1 (volume u) (precision ε) ∧
    z.Simulates u (Y.budget 0 0) (InputCompiler.copies W S 0 0) Y.rate ε :=
  ⟨h.encodeRun_level D hf Nat.one_pos hq u ht ε,
    h.encodeRun_spec D hf Nat.one_pos hq u ht hd hε⟩

#check Definition20.theorem12_13_repeated
#check Definition20.theorem14_repeated

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
