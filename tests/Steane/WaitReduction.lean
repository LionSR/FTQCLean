/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.WaitHistory.Instrument
import FTQCLean.FT.Threshold.Steane.WaitHistory.Reduction
/-! # Data-changing waits across two resident CNOT rectangles -/

open Matrix Finset ExRecWiring Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.Wiring Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory

namespace WaitReductionRegression

private def circuit : Schedule (Fin 6) 2 where
  wire := ![.initial 0, .initial 0, .shared 0 1 (by decide), .shared 0 1 (by decide),
    .terminal 1, .terminal 1]
  ports := ![.cnot 0 1 2 3 (by decide) (by decide), .cnot 2 3 4 5 (by decide) (by decide)]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private def resident : Resident circuit where
  bank := ![false,true,false,true,false,true]
  exclusive := by decide +kernel
  placement i := by fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl⟩

private def bit (i : Wire) : Label := (Pi.single i 1,0)
private abbrev Site := Wiring.Site (Fin 6) 2

private def earlyWait : Site := waitSite 2 .first .bit (.factory 0) 0
private def lateWait : Site := waitSite 2 .last .phase .read 0
private def pPath : Finset Site := {.inr (0,1),earlyWait}
private def cPath : Finset Site := {lateWait,.inr (1,1)}

private def producer : History (Fin 6) 2 where
  gates i b := if i = 0 ∧ b = false then bit 1 else 0
  ec e := if e = 2 then entrance 0 (bit 0) else silent 0

private def consumer : History (Fin 6) 2 where
  gates i b := if i = 1 ∧ b = false then bit 1 else 0
  ec e := if e = 2 then exitPulse 0 (bit 0) else silent 0

theorem opposite_owners : bad circuit.wire pPath = {0} ∧ bad circuit.wire cPath = {1} ∧
    owner circuit.wire (bad circuit.wire pPath) earlyWait = 0 ∧
    owner circuit.wire (bad circuit.wire cPath) lateWait = 1 := by decide +kernel

private theorem early_confined : producer.Confined pPath := by
  constructor <;> decide +kernel

private theorem late_confined : consumer.Confined cPath := by
  constructor <;> decide +kernel

/-- The incoming weight-one sector and the first wait make a genuine logical X.
At pristine input the same addressed wait is removed. -/
theorem entrance_boundary : (entrance 0 (bit 0)).out (pauli (bit 1)) =
      Pauli.ofX DecoderBoundary.triple ∧ (entrance 0 (bit 0)).out 1 = 1 := by
  rw [entrance_out, entrance_out]
  decide +kernel

/-- A last data wait flips final raw parity, and physical Hamming correction
restores the encoded record. This would fail with the old bare parity readout. -/
theorem terminal_read : (exitPulse 0 (bit 0)).out 1 = Pauli.X 0 ∧
    parity (Pi.single 0 1) = 1 ∧ correctWord (Pi.single 0 1) = 0 := by
  rw [exit_out]
  decide +kernel

/-- The retained shared EC attaches its logical X to the flagged producer. The other
ownership pattern transports the late fault to the consumer before its CNOT. -/
theorem charged_logicals :
    (normals circuit resident pPath producer 0 false).val = Pauli.ofX DecoderBoundary.triple ∧
    (normals circuit resident cPath consumer 1 false).val = Pauli.ofX DecoderBoundary.triple := by
  decide +kernel

private def clean : History (Fin 6) 2 := ⟨0,fun _ => silent 0⟩

private theorem clean_confined : clean.Confined ∅ := by
  have value : (0 : Extraction.Labels).value = 0 := rfl
  have phase : (0 : Extraction.Labels).phase = 0 := rfl
  constructor <;> intros <;>
    simp_all [clean, silent, Check.ofHalf, Check.labels, GenPauli.support, pauli, xz, Symp.support]

private def path (hit : Finset Site) (b : Bool) : Finset Site := if b then hit else ∅
private noncomputable def w (b : Bool) : ℝ := if b then 1 / 4 else 3 / 4

private noncomputable def correlated {R : Type*} [Fintype R] (d : Input R) (hit : Finset Site)
    (size : hit.card = 2) (history : History (Fin 6) 2) (conf : history.Confined hit) :
    AdvNoise (WaitHistory.physicalModel circuit resident decodeZ d) Bool where
  w := w
  w_nonneg b := by cases b <;> norm_num [w]
  w_sum := by norm_num [Fintype.sum_bool, w]
  path := path hit
  real b := by cases b <;> first | exact ⟨clean,clean_confined⟩ | exact ⟨history,conf⟩
  rate _ := 1 / 2
  sum_superset_le A := by
    classical
    rw [sum_filter, Fintype.sum_bool, prod_const]
    by_cases emp : A = ∅
    · subst A; norm_num [path, w]
    have pos := card_pos.mpr (nonempty_of_ne_empty emp)
    by_cases inc : A ⊆ hit
    · have cap := card_le_card inc
      rw [size] at cap
      have cases : A.card = 1 ∨ A.card = 2 := by omega
      rcases cases with h | h <;> norm_num [path, w, inc, emp, h]
    · simp [path, inc, emp]

theorem correlated_readout {R : Type*} [Fintype R] (d : Input R) :
    let ν := correlated d pPath (by decide) producer early_confined
    let reduced := (WaitHistory.reduction circuit resident decodeZ d).reduce ν
    reduced.w true = 1 / 4 ∧ reduced.path true = {0} ∧ reduced.out = ν.out := by
  have eq := WaitHistory.reduce_history circuit resident decodeZ d
    (correlated d pPath (by decide) producer early_confined)
    (q := 1 / 2) (fun _ => le_rfl)
  exact ⟨rfl, (eq.2.1 true).trans opposite_owners.1, eq.2.2.1⟩

example {R : Type*} [Fintype R] (d : Input R) :
    distribution (assembly circuit resident consumer) decodeZ d =
      logicalOut decodeZ d (coarse circuit resident (normals circuit resident cPath consumer)) :=
  WaitHistory.output_eq circuit resident decodeZ d late_confined

private def jointEdge : Site := .inl (2,.last,.phase,.enabled 0)
private def dualPath : Finset Site := {jointEdge,.inr (1,1)}

private def jointEC : EC
  | .last, .phase => ⟨⟨0,0⟩, some (Extraction.joint 0 (0,1) (1,0) 1)⟩
  | _, _ => .ofHalf ⟨0,0⟩

private def dual : History (Fin 6) 2 where
  gates := consumer.gates
  ec e := if e = 2 then jointEC else silent 0

private theorem dual_confined : dual.Confined dualPath := by
  constructor <;> decide +kernel

/-- The two factors of the faulty EC CNOT share one address. Together with a
fault at the consuming transversal CNOT, the original two-hit law flags just
the consumer. The equality is after summing all physical records and histories. -/
theorem joint_correlated_readout {R : Type*} [Fintype R] (d : Input R) :
    let ν := correlated d dualPath (by decide) dual dual_confined
    let reduced := (WaitHistory.reduction circuit resident decodeZ d).reduce ν
    reduced.w true = 1 / 4 ∧ reduced.path true = {1} ∧ reduced.out = ν.out := by
  have eq := WaitHistory.reduce_history circuit resident decodeZ d
    (correlated d dualPath (by decide) dual dual_confined) (q := 1 / 2) (fun _ => le_rfl)
  have flag : bad circuit.wire dualPath = {1} := by decide +kernel
  exact ⟨rfl, (eq.2.1 true).trans flag, eq.2.2.1⟩

end WaitReductionRegression
