/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedCoupling
/-!
# Two independent rejection flags and one weighted target phase

The prime-five example enables one lane while rejecting the other. It
checks the actual native gate and tests a raw branch with a live reference.
-/

open Matrix QuantumCircuit
open FTQCLean.AharonovBenOr.FlaggedCoupling

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev W := FTQCLean.AharonovBenOr.DitWord (Fin 2) 5
private def gain : W := ![2, 2]
private def flags : W := ![0, 1]
private def dataWord : W := ![2, 2]
private def targetIn : W := ![1, 1]
private def targetOut : W := ![0, 1]

private theorem shift_eq : shift 5 gain (pack 5 flags dataWord targetIn) =
    pack 5 flags dataWord targetOut := by decide

-- The enabled port adds 2*2 modulo 5. The rejected port retains its old value.
example :
    (circuit 5 gain).op (pack 5 flags dataWord targetOut) (pack 5 flags dataWord targetIn) = 1 := by
  rw [coherent_entry, shift_eq, ite_eq_left rfl]

example :
    (circuit 5 gain).op (pack 5 flags dataWord 0) (pack 5 flags dataWord targetIn) = 0 := by
  rw [coherent_entry, shift_eq, ite_eq_right (by decide)]

example : (circuit 5 gain).gateCount = 2 := gateCount 5 gain

private def readWord : W := ![4, 0]
private def a : Joint Bool (Fin 2) 5 := ((false, flags), dataWord)
private def b : Joint Bool (Fin 2) 5 := ((true, 0), ![2, 0])
private def rejected : Joint Bool (Fin 2) 5 := ((true, 1), dataWord)

private def delta (x : W) : ℂ := if x = 0 then 1 else 0

private theorem offset_a : jointOffset 5 gain a = readWord := by decide
private theorem offset_b : jointOffset 5 gain b = readWord := by decide
private theorem offset_rejected : jointOffset 5 gain rejected = 0 := by decide

-- Different flag words and reference labels retain their joint coherence
-- whenever both controls address the same raw target word.
example (ρ : Matrix (Joint Bool (Fin 2) 5) (Joint Bool (Fin 2) 5) ℂ) :
    (KrausFamily.single (dualBranch 5 Bool gain delta readWord)).map ρ a b = ρ a b := by
  rw [dualBranch_map_apply, offset_a, offset_b, sub_self]
  simp [delta]

example (ρ : Matrix (Joint Bool (Fin 2) 5) (Joint Bool (Fin 2) 5) ℂ) :
    (KrausFamily.single (dualBranch 5 Bool gain delta readWord)).map ρ a rejected = 0 := by
  rw [dualBranch_map_apply, offset_a, offset_rejected, sub_self, sub_zero]
  simp [delta, show readWord ≠ 0 by decide]

-- A clock on the rejected target cannot feed a phase back onto the data.
example : backPhase 5 Bool gain 1 3 a a = 1 :=
  backPhase_rejected 5 gain 1 3 a (by decide)

-- On the enabled lane, the phase involves the gain as well as the data.
example : backPhase 5 Bool gain 0 1 a a = QuditPauli.phaseChar 5 1 := by
  rw [backPhase, Matrix.diagonal_apply_eq, offset_a]
  congr 1
