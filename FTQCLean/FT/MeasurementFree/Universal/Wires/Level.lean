/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Wires.Sound

/-!
# Noisy circuits with coherently ideal locations, and one level of a tower of them

The noise class of the measurement-free tower (Gottesman, Section 15.3.1): block-local faults,
every location outside the fault path coherently ideal (`KFam.CohIdealOn`), for a channel
circuit with a classical record. One level of a tower (`HilbertMB.CohLevel`) is
`HilbertMB.SimLevel` for this class; the level reduction and the threshold are those of any level
of simulations.

## Main definitions

* `ChCircuit.noisyCoh`: the noisy circuit.
* `HilbertMB.CohLevel`: one level of a tower.

## Main statements

* `ChCircuit.noisyViewAny_realizedIn_noisyCoh`: block-local noise is in the class.
* `HilbertMB.toleratesRate_cohTower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1, Definitions 10.2, 10.3, 10.5, Theorems 10.4, 14.6, 14.7,
Lemma 14.5, Procedure 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace ChCircuit

variable {n : ℕ} {Out : Type} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb]
  [DecidableEq Lb] (C : ChCircuit n (B → Lb) Out) (blk : Fin (n + 2) → Finset B)

/-- **The noisy channel circuit `C` with block-local faults and coherently ideal locations**,
environments of any type, for a circuit with a classical record: the class of
`CMCircuit.cohCond` outside the fault path and `CMCircuit.blockCond` everywhere. -/
noncomputable def noisyCoh [Fintype Out] [DecidableEq Out] {S : Type} {cfg : (B → Lb) → S}
    {inv : ℕ → S → Prop} (hC : C.IsClassical cfg inv) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  __ := C.toCM.noisyMeets (fun i => B → i.1) (fun _ => C.toCM.cohCond _)
    (fun i => C.toCM.blockCond blk i.1) fun _ r h => out_eq_ideal_of_meets_cohCond hC r h
  ideal := C.ideal
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := (out_eq_ideal_of_meets_cohCond hC r.2.val r.2.property).trans C.toCM_ideal

/-- **The block-local noise of the circuit with memory is realized in the class**: an ideal
location is coherently ideal. -/
theorem noisyViewAny_realizedIn_noisyCoh [Fintype Out] [DecidableEq Out] {S : Type}
    {cfg : (B → Lb) → S} {inv : ℕ → S → Prop} (hC : C.IsClassical cfg inv) :
    (C.toCM.noisyViewAny blk).RealizedIn (C.noisyCoh blk hC) :=
  fun _ r => (C.toCM.noisyViewAny_realizedIn blk).trans (CMCircuit.noisyMeets_mono
    (h' := fun _ r h => out_eq_ideal_of_meets_cohCond hC r h)
    (fun _ _ _ _ _ h => CMCircuit.cohCond_of_idealCond h) fun _ _ _ _ _ h => h) r

end ChCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip

section Level

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] {n' : ℕ} {B' Lb' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb']
  [DecidableEq Lb'] {C' : ChCircuit n' (B' → Lb') Out} {C : ChCircuit n (B → Lb) Out}
  {S' S : Type} {cfg' : (B' → Lb') → S'} {inv' : ℕ → S' → Prop} {cfg : (B → Lb) → S}
  {inv : ℕ → S → Prop}

/-- **One level of a tower of channel circuits with coherently ideal locations** (Gottesman,
Sections 14.3 and 15.3.1), for circuits `C'` and `C` with classical records (`hC'`, `hC`): the
locations of `C'` are locations of an `FT(C)` laid out by `Λ`, and every realization of `C'` with
block-local faults confined to `F'` and coherently ideal locations elsewhere has the outcome
distribution of such a realization of `C` with faults confined to the bad locations of `F'`
(Procedure 14.1 for at most `t` faults per exRec). This is `SimLevel` for the noise `noisyCoh`. -/
abbrev CohLevel (hC' : C'.IsClassical cfg' inv') (blk' : Fin (n' + 2) → Finset B')
    (hC : C.IsClassical cfg inv) (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type) [Fintype Le]
    [Fintype Lg] : Type :=
  SimLevel (C'.noisyCoh blk' hC') (C.noisyCoh Λ.blk hC) (BadRule.count Λ.W t Le Lg)

end Level

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ} {B Lb Lk Le Lg S : ℕ → Type}
  [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, Fintype (Lg k)]

/-- **Theorem 10.4 for towers of channel circuits with classical records, block-local CP faults
and coherently ideal locations, from one-level compilation data** (Gottesman, Theorems 10.4,
14.7, eq. (14.50), with Section 15.3.1): if every level simulates the level below (`CohLevel`)
for at most `t ≥ 1` faults per exRec, with exRecs of at most `A ≥ t + 1` locations, the tower
tolerates every rate below `A.choose (t + 1) ^ (-1 / t)`. -/
theorem toleratesRate_cohTower (C : ∀ k, ChCircuit (n k) (B k → Lb k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {cfg : ∀ k, (B k → Lb k) → S k}
    {inv : ∀ k, ℕ → S k → Prop} (hC : ∀ k, (C k).IsClassical (cfg k) (inv k)) {t : ℕ}
    (H : ∀ k, CohLevel (hC (k + 1)) (Λ (k + 1)).blk (hC k) (Λ k) t (Le k) (Lg k))
    (ht : t ≠ 0) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < thresholdRate (A.choose (t + 1)) t) :
    ToleratesRate I (fun k => (C k).noisyCoh (Λ k).blk (hC k)) p :=
  SimLevel.toleratesRate H ht hAt hA I hp0 hp

end Tower

end HilbertMB
