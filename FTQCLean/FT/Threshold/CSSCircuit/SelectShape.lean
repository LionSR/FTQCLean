/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectFixed
import FTQCLean.FT.Tower.BitCircuit.SelectWiring
import FTQCLean.FT.Threshold.CSSCircuit.CircuitEnds

/-!
# The shape of the circuits with selected attempts of the simulation

The circuits of every level of the simulation of P. Aliferis, D. Gottesman and J. Preskill
(arXiv:quant-ph/0504218, §8.3) are circuits with selected attempts
(`CSSTower.SelectCircuit`) of one shape, which this file names. Their choices are followed by
placeholders and switches (`CSSTower.SelectCircuit.IsSwitched`) and read records made before them
(`CSSTower.SelectCircuit.ChecksBefore`); in addition:

* a qubit of a choice is in no other choice until it is used again
  (`CSSTower.SelectCircuit.ChoiceGap`); a slot of one choice may be in an attempt of a later one,
  as the block prepared by an encoded preparation is in an encoded attempt, and a slot may carry
  an earlier wire, as the block of a qubit prepared again;
* the attempts are used before their choice (`CSSTower.SelectCircuit.AttemptsUsed`);
* every qubit begins with a preparation or is first a fresh slot
  (`CSSTower.SelectCircuit.PrepInitOrSlot`);
* every qubit ends with a measurement or a placeholder
  (`CSSTower.SelectCircuit.MeasFinalOrPlaceholder`), and a measured qubit is not used again
  (`CSSTower.SelectCircuit.MeasLast`);
* every choice has `M + 1` attempts (`CSSTower.SelectCircuit.ChoicesN`).

`CSSTower.SelectCircuit.IsShaped` is the conjunction.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2 (source lines 182
and 315), §8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3.
-/

namespace CSSTower

/-- Moving a location along an injective map of qubits keeps whether it is a measurement. -/
theorem Op.isMeas_map {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).isMeas = op.isMeas := by
  cases op <;> rfl

/-- Moving a location along an injective map of qubits keeps whether it is a preparation. -/
theorem Op.isPrep_map {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).isPrep = op.isPrep := by
  cases op <;> rfl

namespace SelectCircuit

open BitTower

variable {Out : Type} (C : SelectCircuit Out)

/-- **A qubit of a choice is in no other choice until it is used**: the choices made after one
location have disjoint qubits, and a qubit of a choice made after `x` is in no choice made after a
later location that comes before its next use after `x`. -/
def ChoiceGap : Prop :=
  ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
    C.prog = pre ++ x :: rest →
      (C.sel x.1).Pairwise (fun g g' => List.Disjoint g.qubits g'.qubits) ∧
      ∀ g ∈ C.sel x.1, ∀ t ∈ g.qubits, ∀ (mid : List (C.L × Op C.Q)) (y : C.L × Op C.Q)
        (post : List (C.L × Op C.Q)), rest = mid ++ y :: post →
          (∀ z ∈ mid ++ [y], t ∉ z.2.supp) → ∀ g' ∈ C.sel y.1, t ∉ g'.qubits

/-- **The attempts are used before their choice**: every qubit of an attempt of a choice is acted
on at or before the location after which the choice is made. -/
def AttemptsUsed : Prop :=
  ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
    C.prog = pre ++ x :: rest → ∀ g ∈ C.sel x.1, ∀ a ∈ g.blocks, ∃ y ∈ pre ++ [x], a ∈ y.2.supp

/-- **Every qubit begins with a preparation, unless it is first a fresh slot** (which begins
with its switch): AGP's circuit model (arXiv:quant-ph/0504218, §2, source line 315), for a
circuit with selected attempts. -/
def PrepInitOrSlot : Prop :=
  ∀ q j, firstUse (skel C.prog) q = some j → C.isPrepAt j = true ∨
    ∃ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
      C.prog = pre ++ x :: rest ∧ (∃ g ∈ C.sel x.1, q ∈ g.slot) ∧ ∀ y ∈ pre ++ [x], q ∉ y.2.supp

/-- **Every qubit ends with a measurement or a placeholder**: AGP's circuit model
(arXiv:quant-ph/0504218, §2, source line 315), for a circuit with selected attempts. -/
def MeasFinalOrPlaceholder : Prop :=
  ∀ j q, q ∈ outs (skel C.prog) j → nextUse (skel C.prog) j q = none →
    C.isMeasAt j = true ∨ C.isPlaceholder j = true

/-- **A measured qubit is not used again**: AGP's 0-measurement "destructively measures a qubit"
(arXiv:quant-ph/0504218, §2, source line 182), the qubits of the circuits of the simulation being
fresh where AGP's circuit would prepare a measured qubit again (§1, source line 131: qubits
"discarded and replaced by fresh qubits"). -/
def MeasLast : Prop :=
  ∀ j q, C.isMeasAt j = true → q ∈ outs (skel C.prog) j → nextUse (skel C.prog) j q = none

/-- **Every choice has `M + 1` attempts.** -/
def ChoicesN (M : ℕ) : Prop :=
  ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, g.N = M

/-- **The shape of the circuits of the simulation**, with `M + 1` attempts per choice. -/
def IsShaped (M : ℕ) : Prop :=
  C.IsSwitched ∧ C.ChecksBefore ∧ C.ChoiceGap ∧ C.AttemptsUsed ∧ C.PrepInitOrSlot ∧
    C.MeasFinalOrPlaceholder ∧ C.MeasLast ∧ C.ChoicesN M

end SelectCircuit

end CSSTower
