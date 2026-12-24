/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.FragReal
/-!
# One level reduction with two codes for circuits with classical wires (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–290): the classical processing of a measurement-free
fault-tolerant protocol is itself made fault tolerant, the classical data being encoded in a
classical code, which does not correct phase errors; phase errors on classical data do not
matter. This file states it as one level of the threshold theorem: for a circuit with classical
wires `Ws` (qubits and bits; gates, resets, copies of a qubit onto a bit, Pauli gates
controlled by bits), gadgets `G` correct for a code of the qubits and a code of the bits
(`WGad.Correct`: ECRP and ECCP of the EC gadgets, GPP of the gadgets, and GCP up to operators
diagonal in the data read), block-local noise of rate `q` on the compiled circuit `Ws.ft G`,
with locations outside the fault path ideal up to operators diagonal in the bits they read, is
simulated by such noise of rate `C(2 m N + M + 1, t + 1) q ^ (t + 1)` on `Ws`.

## Main definitions

* `WSpec.cohLevelD`: the compiled circuit and the circuit as one level of a tower, for gadgets
  correct with the EC gadgets of the bits up to phases (`WGad.CorrectD`); `WSpec.cohLevel`: for
  gadgets correct in the sense of `WGad.Correct`.

## Main statements

* `WSpec.card_exRec_ft_le`.
* `WSpec.levelReduces_ftD`, `WSpec.statDist_le_ftD`; `WSpec.levelReduces_ft`,
  `WSpec.statDist_le_ft`.

## Restrictions

* The gadgets are a hypothesis (`WGad.WF`, `WGad.CorrectD`, `WGad.Correct`); none is
  constructed here.
* All wires of the block of a bit are bits; a copy inside a gadget writes onto a bit reset in
  the same gadget.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.2, 10.3, 10.5,
10.6, Theorems 10.4, 14.1, 14.6, eq. (14.49), Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WSpec

variable {W X Rb : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] [Fintype Rb]
  [DecidableEq Rb] {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (Ws : WSpec W n Out)
  (G : WGad W X) (Wc : WCode X Rb) {dom : Set (WLoc W)} (hG : G.WF Ws.bit dom)
  (hdom : ∀ j, Ws.kind j ∈ dom) {t : ℕ}

/-- **The compiled circuit with two codes and the circuit form one level of a tower of
circuits with coherently ideal locations** (Gottesman, Section 15.3.1, Lemma 14.5): every
realization of the compiled circuit with block-local faults confined to `F'`, the other
locations ideal up to operators diagonal in the data they read, has the outcome distribution
of such a realization of the circuit with faults confined to the bad locations of `F'`
(Procedure 14.1, at most `t` faults per exRec), if the gadgets are correct. -/
noncomputable def cohLevelD (hC : G.CorrectD Wc Ws.bit dom t) :
    CohLevel (Ws.ft G Wc hG hdom).circuit (Ws.ft G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  (Ws.cohLevelDF G Wc hG hdom (hC.correctDF ∅)).toCohLevel
    (funext fun _ => fragOf_of_notMem (Set.notMem_empty _))

omit [Fintype X] [DecidableEq X] [Fintype Out] [DecidableEq Out] in
/-- **The exRecs of the compiled circuit**: at most `2 m N + M + 1` locations if every location
acts on at most `m` wires (two EC gadgets of `N` locations per wire, and a gadget of `M + 1`
locations). -/
theorem card_exRec_ft_le {m : ℕ} (hm : ∀ j, (Ws.supp j).card ≤ m) (j : Fin (n + 2)) :
    #(Ws.lay.W.exRec (Le := Fin G.N) (Lg := fun _ => Fin (G.M + 1)) j fun _ => false) ≤
      2 * m * G.N + (G.M + 1) :=
  (Ws.lay.card_exRec_le_of_card_blk (Le := Fin G.N) (Lg := Fin (G.M + 1)) hm j _).trans
    (by simp)

/-- **One level reduction with two codes** (Gottesman, Section 15.3.1 with Theorems 10.4, 14.6,
eq. (14.49)): for gadgets correct for a code of the qubits and a code of the bits with at most
`t` faults, block-local noise of rate `q` on the compiled circuit, with locations outside the
fault path ideal up to operators diagonal in the data they read, is simulated by such noise of
rate `C(2 m N + M + 1, t + 1) q ^ (t + 1)` on the circuit. -/
theorem levelReduces_ftD (hC : G.CorrectD Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (Ws.ft G Wc hG hdom).noisy Ws.noisy q
      ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) :=
  (Ws.cohLevelD G Wc hG hdom hC).levelReduces (Ws.ft G Wc hG hdom).isClassical Ws.isClassical
    (Ws.card_exRec_ft_le G hm) I hq

/-- **The accuracy of the compiled circuit with two codes** (Gottesman, Section 15.3.1 with
Theorem 10.4, one level): for every circuit with classical wires acting on at most `m` wires
at a time, gadgets correct with at most `t` faults, and every adversarial noise of rate at
most `q` on the compiled circuit (block-local faults, the other locations ideal up to
operators diagonal in the data they read), the outcome distribution is within
`(n + 2) C(2 m N + M + 1, t + 1) q ^ (t + 1)` of the ideal one. -/
theorem statDist_le_ftD (hC : G.CorrectD Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) {I : Type*} [Fintype I]
    (ν : AdvNoise (Ws.ft G Wc hG hdom).noisy I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out Ws.circuit.ideal ≤
      (n + 2) * ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := Ws.levelReduces_ftD G Wc hG hdom hC hm I hq ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- **The compiled circuit with two codes and the circuit form one level of a tower of
circuits with coherently ideal locations** (Gottesman, Section 15.3.1, Lemma 14.5): every
realization of the compiled circuit with block-local faults confined to `F'`, the other
locations ideal up to operators diagonal in the data they read, has the outcome distribution
of such a realization of the circuit with faults confined to the bad locations of `F'`
(Procedure 14.1, at most `t` faults per exRec), if the gadgets are correct. -/
noncomputable def cohLevel (hC : G.Correct Wc Ws.bit dom t) :
    CohLevel (Ws.ft G Wc hG hdom).circuit (Ws.ft G Wc hG hdom).supp Ws.circuit Ws.lay t
      (Fin G.N) (Fin (G.M + 1)) :=
  Ws.cohLevelD G Wc hG hdom hC.correctD

/-- **One level reduction with two codes** (Gottesman, Section 15.3.1 with Theorems 10.4, 14.6,
eq. (14.49)): for gadgets correct for a code of the qubits and a code of the bits with at most
`t` faults, block-local noise of rate `q` on the compiled circuit, with locations outside the
fault path ideal up to operators diagonal in the data they read, is simulated by such noise of
rate `C(2 m N + M + 1, t + 1) q ^ (t + 1)` on the circuit. -/
theorem levelReduces_ft (hC : G.Correct Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (Ws.ft G Wc hG hdom).noisy Ws.noisy q
      ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) :=
  Ws.levelReduces_ftD G Wc hG hdom hC.correctD hm I hq

/-- **The accuracy of the compiled circuit with two codes** (Gottesman, Section 15.3.1 with
Theorem 10.4, one level): for every circuit with classical wires acting on at most `m` wires
at a time, gadgets correct with at most `t` faults, and every adversarial noise of rate at
most `q` on the compiled circuit (block-local faults, the other locations ideal up to
operators diagonal in the data they read), the outcome distribution is within
`(n + 2) C(2 m N + M + 1, t + 1) q ^ (t + 1)` of the ideal one. -/
theorem statDist_le_ft (hC : G.Correct Wc Ws.bit dom t) {m : ℕ}
    (hm : ∀ j, (Ws.supp j).card ≤ m) {I : Type*} [Fintype I]
    (ν : AdvNoise (Ws.ft G Wc hG hdom).noisy I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ L, ν.rate L ≤ q) :
    statDist ν.out Ws.circuit.ideal ≤
      (n + 2) * ((2 * m * G.N + (G.M + 1)).choose (t + 1) * q ^ (t + 1)) :=
  Ws.statDist_le_ftD G Wc hG hdom hC.correctD hm ν hq hν

end WSpec

end HilbertMB
