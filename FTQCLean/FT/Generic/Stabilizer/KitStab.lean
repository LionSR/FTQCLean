/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.OfMeas
import FTQCLean.FT.Generic.Kit.UnivDistill
import FTQCLean.FT.Generic.CoherentNoise.Tower
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold

/-!
# A gadget table for every stabilizer code with one logical qubit (Chapters 12 and 13)

Gottesman, Chapters 12 and 13, gives fault-tolerant gadgets for any stabilizer code: the repeated
measurement of the generators and of logical operators with verified cat states, rotations with
an ancilla block, and the injection of magic states. They form the kit `StabKit.stabKit` for a code
with one logical qubit and distance at least `2 t + 1`. This file reads this kit as a gadget table
over the qubit alphabet (`Kit.ofMeas`), so that the threshold theorems for gadget tables hold for
every such code: Theorem 14.7 for noise that acts on the blocks of the locations, and Lemma 15.7
for families of fault-path operators.

The outcomes of a circuit are those of its measurements, which are gadgets of the code. A
readout of the qubits of a block of a general stabilizer code shows nothing about the logical
qubit, so the readable part of a basis state is trivial (`rdL = fun _ => ()`).

## Main definitions

* `StabKit.stabTable`: the gadget table of a stabilizer code.

## Main statements

* `StabKit.stabTable_isFT`, `stabTable_isFTF`: it is fault tolerant (Definition 10.5), with the
  magic state as fragile shape or without it.
* `StabKit.stabTable_inTimeSteps`: its gadgets run in time steps with a wait location on every idle
  qubit (Definition 10.1).
* `StabKit.toleratesRate_stabCode`: **Theorem 14.7 for every stabilizer code**.
* `StabKit.isSpanFamily_tower_stabCode`: **Lemma 15.7 for every stabilizer code**, for all levels
  of the concatenation.

The code has one logical qubit in each block, so the table encodes the qubit alphabet in itself and
can be iterated. For a code with several logical qubits, `StabKit.stabRegTable` is the table of the
highest level, and `StabKit.towK` has a table for every level with all logical qubits. Without the
magic state the alphabet has the Clifford gates, the Pauli operators, and the preparations and
measurements in the bases of `X` and `Z`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.2.3, 12.4, 13.3, Theorem 14.7, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open HilbertStrip Compile QHam KitMeas SteaneKit CoherentTower NonMarkovianLevel

/-! ### The gadget table -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- A block of a stabilizer code with a logical qubit has a qubit. -/
instance (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) : Nonempty (stabKit hk hd).A :=
  ⟨.inl (0, (exists_frame_unit hk).choose_spec.2.2.some)⟩

/-- **The gadget table of a stabilizer code** with one logical qubit and distance at least
`2 t + 1` (Gottesman, Definition 10.5, Chapters 12 and 13) over the qubit alphabet, which contains
the preparation of the magic state when `u` holds. The gadgets run in time steps, with a wait
location on every idle qubit (Definition 10.1). -/
noncomputable def stabTable (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    Kit (alph u fun _ => ()) (alph u fun _ => ()) (stabKit hk hd).A
      (Fin (2 * waitLen (2 * (stabKit hk hd).L) (Fintype.card (stabKit hk hd).A)) → F2)
      (stabKit hk hd).Rq :=
  Kit.ofMeas (stabKit hk hd) u (fun _ => ()) (fun _ => ()) fun _ _ _ _ => rfl

/-- **The gadget table of a stabilizer code is fault tolerant** (Gottesman, Definition 10.5), the
gadget of the magic state being correct without faults. -/
theorem stabTable_isFTF (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    (stabTable hk hd u).IsFTF t isInj := Kit.ofMeas_isFTF _ _ _ _ _

/-- The magic state is prepared at most once in a gadget. -/
theorem stabTable_fragLocal (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    (stabTable hk hd u).FragLocal isInj isInj := Kit.ofMeas_fragLocal _ _ _ _ _

/-- **The gadgets run in time steps with every qubit in a location** (Gottesman,
Definition 10.1). -/
theorem stabTable_inTimeSteps (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    (stabTable hk hd u).InTimeSteps id := Kit.ofMeas_inTimeSteps _ _ _ _ _

/-- **Without the magic state the gadget table of a stabilizer code is fault tolerant**
(Gottesman, Definition 10.5). -/
theorem stabTable_isFT (hk : S.numLogical = 1) (hd : S.DistGE (2 * t + 1)) {u : Prop}
    (hu : ¬u) : (stabTable hk hd u).IsFT t := Kit.ofMeas_isFT _ _ _ _ _ hu

/-! ### The threshold theorems -/

variable {Out : Type} [DecidableEq Out]

/-- **Theorem 14.7 for every stabilizer code** with one logical qubit and distance at least
`2 t + 1`, `t ≥ 1` (Gottesman, Section 14.5): the tower of circuits compiled from a circuit of
Clifford gates, preparations and measurements tolerates noise that acts on the blocks of the
faulty locations and an environment, of every rate below the threshold of the table. -/
theorem toleratesRate_stabCode [Fintype Out] (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {u : Prop} (hu : ¬u) (s : Kit.KSpec (alph u fun _ => ()) Out)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < (stabTable hk hd u).fragThreshold t) (I : Type)
    [Fintype I] : ToleratesRate I (fun k => ((stabTable hk hd u).towerF s k).noisy) p :=
  Kit.toleratesRate_towerF _ (stabTable_isFT hk hd hu) ht s hp0 hp I

/-- The threshold of the table is positive. -/
theorem stabTable_fragThreshold_pos (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) (u : Prop) : 0 < (stabTable hk hd u).fragThreshold t :=
  (stabTable hk hd u).fragThreshold_pos ht

/-- **Lemma 15.7 for every stabilizer code** with one logical qubit and distance at least
`2 t + 1`, `t ≥ 1`, and every level of the concatenation (Gottesman, Section 15.8.3,
eqs. (15.91)-(15.96)): there is a decoder of the level `k`, which depends on the circuit alone,
such that the decoded family of every family of fault-path operators of the level `k` with the rate
`p ≤ p_T` is a family of fault-path operators of the circuit with the rate
`p_th (p / p_th) ^ ((t + 1) ^ k)`. -/
theorem isSpanFamily_tower_stabCode (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {u : Prop} (hu : ¬u) (s : Kit.KSpec (alph u fun _ => ()) Out)
    (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J)
      (Dec : (((stabTable hk hd u).lev s k).circ.Rec ×
        (((stabTable hk hd u).lev s k).B → F2) → ℂ) →ₗ[ℂ] ((s.circ.Rec × (s.B → F2)) × J → ℂ))
      (hDec : IsSpanDecoder ((stabTable hk hd u).lev s k).circ.runSpan s.circ.runSpan
        ((stabTable hk hd u).badTow t s k) ((stabTable hk hd u).lev s k).circ.readR s.circ.readR
          J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        {Wt : Finset (Fin (((stabTable hk hd u).lev s k).n + 2)) → H₀ →L[ℂ]
          StateSp (((stabTable hk hd u).lev s k).circ.Rec ×
            (((stabTable hk hd u).lev s k).B → F2)) H} {p : ℝ}, 0 ≤ p →
        p ≤ (stabTable hk hd u).cohThreshold t →
        IsSpanFamily ((stabTable hk hd u).lev s k).circ.runSpan Wt p →
          IsSpanFamily s.circ.runSpan (spanFam hDec Wt)
            (towerRate (truncConst ((stabTable hk hd u).recSize t) t) t p k) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := Kit.exists_towDec (stabTable_isFT hk hd hu) s k
  exact ⟨J, hJ, Dec, hDec, fun hp hle hW => Kit.isSpanFamily_tower ht hDec hp hle hW⟩

end StabKit

end HilbertMB
