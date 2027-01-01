/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.EchoProgram
import FTQCLean.Machine.Transport.Cat.Schedule
import FTQCLean.Machine.Transport.Cat.Instrument

/-!
# Echoed array syndrome extraction

Compile a complete simultaneous X and Z syndrome instrument with one
global refocusing pair per routed matching and one for the trip to
readout. This keeps the linear area and the power-law time guarantee.
The pulse budget is independent of travel time and includes readout.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Echo

noncomputable section

set_option synthInstance.maxSize 1024

open Cat
open Cat.Cells (gates gates_eq)
open Cat.Contacts (Register Tips)
open Cat.Schedule (allowance total count_steps)

variable {J K Q V : Type} [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {params : Params} {u t : ℕ} {F clock : ℕ → ℕ} {Z : Finset Point}
  {C : CSSCode Q} {s nx nz : ℕ} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

/-- The pulse program for each stage and the final trip to readout. -/
structure Compiled (params : Params) (u : ℕ) (F : ℕ → ℕ) (Z : Finset Point)
    (pos : Register J K Q V s → Point) where
  piece : Fin (s + 3) → Program params u F Z pos
  plain : ∀ i, (piece i).gates = gates D τ cx cz i
  readout : Visit params u F Z pos (readoutLayer (auxiliary Q (W (Tips J K V) s)))

namespace Compiled

variable {D τ cx cz} {pos : Register J K Q V s → Point}
  (R : Compiled D τ cx cz params u F Z pos)

def body : Program params u F Z pos := (List.ofFn R.piece).flatten

def ops := R.body.ops ++ (implement R.readout).ops

def time := R.body.time + (implement R.readout).trace.totalDur

def pulses := R.body.beats.length + 3

def emits : FlatCircuit (Register J K Q V s) :=
  circuit (R.body.emits ++ readoutLayer (auxiliary Q (W (Tips J K V) s)))

theorem plain_body : R.body.gates = Cat.Array.unitaryPart D.p τ D.a D.b cx cz := by
  rw [← gates_eq D τ cx cz, layers, ← funext R.plain]
  simp [Program.gates, body, List.flatMap_def, List.map_flatten, List.map_ofFn,
    Function.comp_def, List.flatten_flatten]

theorem steps_eq : R.body.ops.length = ∑ i, (R.piece i).ops.length := by
  rw [← count_steps]
  simp [Program.ops, body, List.flatMap_def, List.map_flatten, List.map_ofFn,
    Function.comp_def, List.flatten_flatten]

theorem beats_eq : R.body.beats.length = ∑ i, (R.piece i).beats.length := by
  rw [← count_steps]
  simp [Program.beats, body, List.flatMap_def, List.map_flatten, List.map_ofFn,
    Function.comp_def, List.flatten_flatten]

theorem time_eq : R.body.time = ∑ i, (R.piece i).time := by
  rw [Program.time, body, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_ofFn, List.sum_ofFn]
  rfl

/-- A checked implementation of precisely the emitted circuit. -/
theorem checked (hp : ∀ i, pos i ∈ Z) :
    ∃ x : Implementation params u F Z pos pos R.emits,
      x.ops = R.ops ∧ x.trace.totalDur = R.time := by
  obtain ⟨x,hx,ht⟩ := R.body.checked hp
  rw [emits, circuit, List.append_assoc, List.append_assoc R.body.emits,
    ← List.append_assoc (readoutLayer _)]
  exact ⟨x.append (implement R.readout),congrArg₂ List.append hx rfl,congrArg₂ Nat.add ht rfl⟩

open Cat.Instrument (Raw update syndrome sector)

def outcomes : Raw J K V s ≃ (Fin R.emits.numMeas → F2) :=
  (record _ R.body.no_measure).trans (Echo.outcomes _)

/-- Equality holds separately for every raw flags-and-tips string. -/
theorem branch (x : Raw J K V s) :
    R.emits.branchOp (R.outcomes x) =
    (Cat.Array.program D.p τ D.a D.b cx cz).branchOp
      (Cat.Array.outcomes D.p τ D.a D.b cx cz x) := by
  let r := readoutLayer (auxiliary Q (W (Tips J K V) s))
  let b := bits (auxiliary Q (W (Tips J K V) s)) (Sum.elim 0 x)
  let m := Cat.Array.unitaryPart D.p τ D.a D.b cx cz
  change (circuit (R.body.emits ++ r)).branchOp
    (Echo.outcomes _ ((FlatCircuit.splitRecord R.body.emits r).symm (0,b))) =
    (m ++ r).branchOp ((FlatCircuit.splitRecord m r).symm (0,b))
  rw [Echo.branch, FlatCircuit.branchOp_splitRecord_symm, FlatCircuit.branchOp_splitRecord_symm]
  exact congrArg (r.branchOp b * ·) (R.body.matrix.trans (congrArg zeroOp R.plain_body))

/-- Arbitrary redundant CSS checks, every selective outcome and
arbitrary input matrices. The frame update uses the measured bits. -/
theorem projective (hτ : ∀ j, τ j ≠ j) (σ : J ⊕ K → F2) (ρ : QubitOp Q) :
    ∑ x ∈ univ.filter (fun x => syndrome D.p D.a D.B x = σ),
      update D.p D.a D.b x * (dataFamily R.emits .inl .inl 0
        {R.outcomes x}).map ρ * (update D.p D.a D.b x)ᴴ =
        sector D.A D.B σ * ρ * sector D.A D.B σ := by
  have hAB : D.A * D.Bᵀ = 0 := by
    ext j k
    exact congrFun (D.z_safe k).1 j
  rw [← Cat.Instrument.projective D.p τ D.a D.b cx cz D.hp hτ hAB σ ρ]
  refine sum_congr rfl fun x _ => ?_
  rw [dataFamily_map, dataFamily_map, sum_singleton, sum_singleton, R.branch]

end Compiled

/-- Includes the three pulses at readout, the latter two after
recording the auxiliary bits. -/
def pulseCount (s nx nz : ℕ) := (s + 2 + nx) * 5 + nz * 3 + 5

def gateAllowance (s nx nz : ℕ) : Fin (s + 3) → ℕ :=
  Fin.snoc (Fin.cons 6 (fun _ => 5)) (nx * 5 + nz * 3 + 1)

theorem pulseCount_eq (s nx nz : ℕ) :
    (∑ i, gateAllowance s nx nz i) + 3 = pulseCount s nx nz := by
  rw [Fin.sum_univ_castSucc]
  simp only [gateAllowance, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, pulseCount]
  ring

section Build

variable (h : ArraySpec params t u F clock) (layout : Register J K Q V s ↪ Slot (t + 1))
  (hN : Fintype.card (Register J K Q V s) ≤ 4 ^ t) (hτ : ∀ j, τ j ≠ j)

include h hN hτ in
theorem phase (i : Fin (s + 3)) :
    Fits params u F (footprint t) (centre layout) (gates D τ cx cz i)
      (allowance s (nx + nz) (stepLimit t) 1 i)
      (allowance s (nx + nz) (timeLimit params t clock) params.tRaman i)
      (gateAllowance s nx nz i) := by
  let U := Tips J K V
  let p := Batch.parallel (J ⊕ K) D.p
  cases i using Fin.lastCases with
  | cast i =>
    rw [gates, Fin.snoc_castSucc, allowance, Fin.snoc_castSucc, allowance, Fin.snoc_castSucc,
      gateAllowance, Fin.snoc_castSucc]
    cases i using Fin.cases with
    | zero =>
      have hb := cnot h.toGridSpec (square_subset_footprint t) layout hN
        (Cat.Array.liftPairs_matching (Q := Q) (bell_matching (V := U) (s := s)))
      exact (Fits.h
        ((xSites_nodup (Q := U) (X := U) (Z := Fin s × U)).map Sum.inr_injective)).append hb
    | succ j =>
      exact cnot h.toGridSpec (square_subset_footprint t) layout hN
        (Cat.Array.liftPairs_matching (Cat.Array.disjoint p τ hτ j))
  | last =>
    rw [gates, Fin.snoc_last, allowance, Fin.snoc_last, allowance, Fin.snoc_last,
      gateAllowance, Fin.snoc_last]
    exact (contacts D.a D.b cx cz h.toGridSpec layout hN).append
      (Fits.h (xSites_nodup (Q := Q) (X := U) (Z := Record U s)))

include h hN hτ in
/-- The time increase is at most two Raman pulses per round trip. -/
theorem compile :
    ∃ R : Compiled D τ cx cz params u F (footprint t) (centre layout),
      R.ops.length ≤ 2 * ((s + 2 + nx + nz) * (48 * (t + 1) + 5) + 7) ∧
      R.time ≤ roundTime params t (s + 2 + nx + nz) clock +
        (s + 2 + nx + nz + 1) * (2 * params.tRaman) ∧
      R.pulses ≤ pulseCount s nx nz := by
  choose P he hd ht hb using phase D τ cx cz h layout hN hτ
  obtain ⟨M,hm,ht'⟩ := (h.pulsed_readout layout
    (auxiliary_nodup (Q := Q) (B := W (Tips J K V) s))).visit
  refine ⟨⟨P,he,M⟩, ?_, ?_, ?_⟩
  · rw [Compiled.ops, List.length_append, Compiled.steps_eq, steps]
    have hD := sum_le_sum (fun i (_ : i ∈ univ) => hd i)
    rw [total, ← Nat.add_assoc] at hD
    exact (Nat.add_le_add hD (Nat.add_le_add_right hm 2)).trans_eq
      (by unfold stepLimit; ring)
  · rw [Compiled.time, Compiled.time_eq, time]
    have hT := sum_le_sum (fun i (_ : i ∈ univ) => ht i)
    rw [total, ← Nat.add_assoc] at hT
    exact (Nat.add_le_add hT (Nat.add_le_add_right ht' _)).trans_eq
      (by unfold timeLimit roundTime; ring)
  · rw [Compiled.pulses, Compiled.beats_eq, ← pulseCount_eq]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => hb i) _

end Build

theorem double_time (params : Params) (t S : ℕ) (clock : ℕ → ℕ) :
    roundTime params t S clock + (S + 1) * (2 * params.tRaman) ≤
      2 * roundTime params t S clock := by
  have h : 2 * params.tRaman ≤ layerTime params t clock := by unfold layerTime; omega
  have h' := Nat.mul_le_mul_left S h
  rw [Nat.succ_mul]
  unfold roundTime
  omega

/-- The same linear footprint, at most twice the previous step and
duration envelopes and a pulse count independent of array size. -/
theorem realize {v e h : ℕ} (hz : Zoned params) (he : 0 < e)
    (hs : params.tMove ≤ h) (hr : 6 * u * 2 ^ (e - 1) ≤ v * h ^ e)
    (hN : 0 < Fintype.card (Register J K Q V s)) (hτ : ∀ j, τ j ≠ j) :
    let N := Fintype.card (Register J K Q V s)
    let t := bitsPerSide e N
    let S := s + 2 + nx + nz
    ∃ (pos : Register J K Q V s → Point) (Z : Finset Point)
        (R : Compiled D τ cx cz params u (fun x => v * x ^ e) Z pos),
      Function.Injective pos ∧ (∀ i, pos i ∈ Z) ∧ Z.card ≤ 72 * (4 ^ e * N) ∧
      R.ops.length ≤ 2 * (S * (48 * (t + 1) + 5) + 7) ∧
      R.time ^ (2 * e) ≤ (2 * roundScale params e h S) ^ (2 * e) * (4 ^ e * N) ∧
      R.pulses ≤ pulseCount s nx nz := by
  let t := bitsPerSide e (Fintype.card (Register J K Q V s))
  obtain ⟨hn,hc⟩ := cells_bound he hN
  have hslot : Fintype.card (Register J K Q V s) ≤ Fintype.card (Slot (t + 1)) := by
    rw [show Fintype.card (Slot (t + 1)) = 4 ^ (t + 1) by simp [Slot, ← mul_pow]]
    exact hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  obtain ⟨layout⟩ := Function.Embedding.nonempty_of_card_le hslot
  obtain ⟨R,hsteps,ht,hb⟩ := compile D τ cx cz (hz.array he hs hr t) layout hn hτ
  refine ⟨centre layout, footprint t, R, centre_injective layout,
    fun i => square_subset_footprint t (centre_mem layout i),
    (card_footprint t).trans (Nat.mul_le_mul_left _ hc), hsteps, ?_, hb⟩
  refine (Nat.pow_le_pow_left (ht.trans (double_time _ _ _ _)) _).trans ?_
  rw [mul_pow, mul_pow, mul_assoc]
  exact Nat.mul_le_mul_left _ (roundTime_pow_le he hN _ _ _)

end

end AtomArray.Transport.Echo
