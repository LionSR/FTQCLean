/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cat.Clock

/-!
# A checked machine schedule as an input to the noise theorem

Charge one location period per issued operation and one per elapsed
unit of time. The ideal gate list is emitted at the start of the
operation. Empty movement intervals remain explicit. The final readout
is ideal at the end of its allotted noise periods. Its allowance includes
the movement into and out of the measurement zone.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Schedule

noncomputable section

section Expansion

variable {M : _root_.Machine} {c : M.Conf} {tr : Trace M} {σ : _root_.Schedule M}

/-- Eager ideal actions followed by empty time slots. Each entry is one
opportunity to perturb all cells. -/
def expand (M : _root_.Machine) (c : M.Conf) : _root_.Schedule M → List (FlatCircuit M.Q)
  | [] => []
  | op :: ops => M.emit c op ::
    (List.replicate (M.dur c op) [] ++ expand M (M.next c op) ops)

theorem replicate_nil {I : Type} (n : ℕ) :
    (List.replicate n ([] : List I)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.nil_append, ih]

theorem length_expand (hr : _root_.Schedule.run M c σ = some tr) :
    (expand M c σ).length = σ.length + tr.totalDur := by
  induction σ generalizing c tr with
  | nil =>
    simp only [_root_.Schedule.run, Option.some.injEq] at hr
    subst tr
    rfl
  | cons op ops ih =>
    obtain ⟨_, r, h, rfl⟩ := _root_.Schedule.run_cons_eq_some hr
    simp only [expand, List.length_cons, List.length_append, List.length_replicate, ih h]
    omega

theorem flatten_expand (hr : _root_.Schedule.run M c σ = some tr) :
    (expand M c σ).flatten = tr.moments.flatten := by
  induction σ generalizing c tr with
  | nil =>
    simp only [_root_.Schedule.run, Option.some.injEq] at hr
    subst tr
    rfl
  | cons op ops ih =>
    obtain ⟨_, r, h, rfl⟩ := _root_.Schedule.run_cons_eq_some hr
    rw [expand, List.flatten_cons, List.flatten_append, replicate_nil, List.nil_append, ih h]
    cases M.emit c op <;> simp

private theorem erase_waits {I : Type} (n : ℕ) :
    MomentCircuit.eraseEmpty (List.replicate n ([] : FlatCircuit I)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, MomentCircuit.eraseEmpty_cons]; exact ih

theorem erase_expand (hr : _root_.Schedule.run M c σ = some tr) :
    MomentCircuit.eraseEmpty (expand M c σ) = tr.moments := by
  induction σ generalizing c tr with
  | nil =>
    simp only [_root_.Schedule.run, Option.some.injEq] at hr
    subst tr
    rfl
  | cons op ops ih =>
    obtain ⟨_, r, h, rfl⟩ := _root_.Schedule.run_cons_eq_some hr
    have he : MomentCircuit.eraseEmpty (List.replicate (M.dur c op) [] ++
        expand M (M.next c op) ops) = r.moments := by
      unfold MomentCircuit.eraseEmpty
      rw [List.filter_append]
      exact (congrArg₂ List.append (erase_waits _) (ih h)).trans (List.nil_append _)
    rw [expand, MomentCircuit.eraseEmpty_cons, he]

end Expansion

variable {I : Type} [Fintype I] [DecidableEq I] {params : Params} {A : Finset Point}
  {u t n : ℕ} {F clock : ℕ → ℕ} {p : I → Point} {m : FlatCircuit I}

section Compose

/-- The very list of operations selected in a compiled schedule. -/
def timed (x : Implementation params u F A p p m) : List (FlatCircuit I) :=
  expand (Machine params I) (layout params p) x.ops

theorem timed_flatten (x : Implementation params u F A p p m) :
    (timed x).flatten = m := (flatten_expand x.run).trans x.emits

theorem timed_length (x : Implementation params u F A p p m) :
    (timed x).length = x.ops.length + x.trace.totalDur := length_expand x.run

/-- Keep the real schedules when sequencing the matching intervals. -/
theorem concatenate (hp : ∀ i, p i ∈ A) (L : Fin n → FlatCircuit I)
    (R : ∀ i, Implementation params u F A p p (L i)) :
    ∃ x : Implementation params u F A p p ((List.ofFn L).flatten),
      x.ops = (List.ofFn fun i => (R i).ops).flatten ∧
      x.trace.totalDur = ∑ i, (R i).trace.totalDur := by
  induction n with
  | zero =>
    refine ⟨⟨[], ⟨[], 0, layout params p⟩, rfl, rfl, rfl, fun i => Fin.elim0 i,
      fun _ => hp, fun i => Fin.elim0 i⟩, rfl, ?_⟩
    simp
  | succ n ih =>
    obtain ⟨x, hx, ht⟩ := ih (fun i => L i.succ) (fun i => R i.succ)
    rw [List.ofFn_succ, List.flatten_cons]
    refine ⟨(R 0).append x, ?_, ?_⟩
    · rw [List.ofFn_succ, List.flatten_cons, ← hx]
      rfl
    · rw [Fin.sum_univ_succ, ← ht]
      rfl

omit [Fintype I] [DecidableEq I] in
theorem count_steps (f : Fin n → List I) :
    (List.ofFn f).flatten.length = ∑ i, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, ih, Fin.sum_univ_succ]

end Compose

-- The register for a matching contains both banks and all their flags.
set_option synthInstance.maxSize 1024

open Cat.Cells (gates gates_eq)
open Contacts (Register Tips)

variable {J K Q V : Type} [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} {s nx nz : ℕ} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))

/-- Retain the machine witnesses for each successive subroutine. All
pieces have exactly the same initial and final physical placement. -/
structure Compiled (params : Params) (u : ℕ) (F : ℕ → ℕ) (A : Finset Point)
    (pos : Register J K Q V s → Point) where
  piece : ∀ t, Implementation params u F A pos pos (gates D τ cx cz t)
  readout : Implementation params u F A pos pos
    (readoutLayer (auxiliary Q (W (Tips J K V) s)))

namespace Compiled

variable {D τ cx cz} {pos : Register J K Q V s → Point}
  (R : Compiled D τ cx cz params u F A pos)

/-- The full list of operations, including the moves that return the
measured atoms to their starting layout. -/
def ops := (List.ofFn fun i => (R.piece i).ops).flatten ++ R.readout.ops

def time := (∑ i, (R.piece i).trace.totalDur) + R.readout.trace.totalDur

/-- The actual operations constitute a single checked implementation
of the flat measurement program. -/
theorem checked (hp : ∀ i, pos i ∈ A) :
    ∃ x : Implementation params u F A pos pos (Cat.Array.program D.p τ D.a D.b cx cz),
      x.ops = R.ops ∧ x.trace.totalDur = R.time := by
  obtain ⟨x,hx,ht⟩ := concatenate hp _ R.piece
  rw [Cat.Array.program, ← gates_eq D τ cx cz]
  refine ⟨x.append R.readout, ?_, ?_⟩
  · rw [ops, ← hx]; rfl
  · rw [time, ← ht]; rfl

/-- Allocate time for each operation before the terminal measurement.
All slots of the dedicated readout subroutine are charged before an
ideal destructive readout. -/
def plan : Timeline.Plan D τ cx cz where
  step i := timed (R.piece i) ++ List.replicate
    (if i = Fin.last (s + 2) then (timed R.readout).length else 0) []
  emits i := by rw [List.flatten_append, timed_flatten, replicate_nil, List.append_nil]

theorem count : R.plan.ticks = R.ops.length + R.time := by
  simp only [Timeline.Plan.ticks, plan, List.length_append, List.length_replicate, timed_length,
    Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true, ops, time, count_steps]
  omega

/-- Independent accounting of the nonempty moments before measurement.
In particular, moving the atoms does not expend any gate allowance. -/
theorem pulses :
    R.plan.pulses = ∑ i, (R.piece i).trace.moments.length := by
  rw [Timeline.Plan.pulses_eq]
  refine sum_congr rfl fun i _ => ?_
  change (MomentCircuit.eraseEmpty (timed (R.piece i) ++ List.replicate _ [])).length = _
  unfold MomentCircuit.eraseEmpty
  rw [List.filter_append]
  exact congrArg List.length ((congrArg₂ List.append
    (erase_expand (R.piece i).run) (erase_waits _)).trans (List.append_nil _))

end Compiled

/-- One allowance `a` per routed matching and two extra Raman
allowances `b`, at the start of preparation and just before readout. -/
def allowance (s n a b : ℕ) : Fin (s + 3) → ℕ :=
  Fin.snoc (Fin.cons (b + a) (fun _ => a)) (n * a + b)

theorem total (s n a b : ℕ) :
    ∑ i, allowance s n a b i = (s + 2 + n) * a + 2 * b := by
  rw [Fin.sum_univ_castSucc]
  simp only [allowance, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Nonempty moments during the unmeasured part of the circuit. -/
def gateCount (s nx nz : ℕ) := (s + 2 + nx) * 3 + nz + 2

def gateAllowance (s nx nz : ℕ) : Fin (s + 3) → ℕ :=
  Fin.snoc (Fin.cons 4 (fun _ => 3)) (nx * 3 + nz + 1)

theorem gateCount_eq (s nx nz : ℕ) :
    ∑ i, gateAllowance s nx nz i = gateCount s nx nz := by
  rw [Fin.sum_univ_castSucc]
  simp only [gateAllowance, Fin.snoc_last, Fin.snoc_castSucc]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, gateCount]
  ring

section Build

variable (h : ArraySpec params t u F clock) (layout : Register J K Q V s ↪ Slot (t + 1))
  (hN : Fintype.card (Register J K Q V s) ≤ 4 ^ t) (hτ : ∀ j, τ j ≠ j)

include h hN hτ in
theorem phase (i : Fin (s + 3)) :
    Pulsed params u F (footprint t) (centre layout) (centre layout) (gates D τ cx cz i)
      (allowance s (nx + nz) (48 * (t + 1) + 5) 1 i)
      (allowance s (nx + nz) (layerTime params t clock) params.tRaman i)
      (gateAllowance s nx nz i) := by
  let U := Tips J K V
  let p := Batch.parallel (J ⊕ K) D.p
  have hc := fun i => square_subset_footprint t (centre_mem layout i)
  cases i using Fin.lastCases with
  | cast i =>
    rw [gates, Fin.snoc_castSucc, allowance, Fin.snoc_castSucc, allowance, Fin.snoc_castSucc,
      gateAllowance, Fin.snoc_castSucc]
    cases i using Fin.cases with
    | zero =>
      have hh := Implements.hadamards (params := params) (u := u) (F := F) hc
        ((xSites_nodup (Q := U) (X := U) (Z := Fin s × U)).map Sum.inr_injective)
      have hb := h.toGridSpec.pulsed_controlled (square_subset_footprint t) layout hN
        (Cat.Array.liftPairs_matching (Q := Q) (bell_matching (V := U) (s := s)))
      exact hh.pulsed.append hb
    | succ j =>
      exact h.toGridSpec.pulsed_controlled (square_subset_footprint t) layout hN
        (Cat.Array.liftPairs_matching (Cat.Array.disjoint p τ hτ j))
  | last =>
    rw [gates, Fin.snoc_last, allowance, Fin.snoc_last, allowance, Fin.snoc_last,
      gateAllowance, Fin.snoc_last]
    exact (Contacts.pulsed_circuit D.a D.b cx cz h.toGridSpec layout hN).append
      (Implements.hadamards hc (xSites_nodup (Q := Q) (X := U) (Z := Record U s))).pulsed

include h hN hτ in
/-- Compile the entire program into actual machine operations, with
separate step and duration bounds for the same program. -/
theorem compile :
    ∃ R : Compiled D τ cx cz params u F (footprint t) (centre layout),
      R.ops.length ≤ (s + 2 + nx + nz) * (48 * (t + 1) + 5) + 7 ∧
      R.time ≤ roundTime params t (s + 2 + nx + nz) clock ∧
      R.plan.pulses ≤ gateCount s nx nz ∧ R.readout.trace.moments.length ≤ 1 := by
  choose P hd ht hb using phase D τ cx cz h layout hN hτ
  obtain ⟨M,hm,ht',hb'⟩ := h.pulsed_readout layout
    (auxiliary_nodup (Q := Q) (B := W (Tips J K V) s))
  refine ⟨⟨P,M⟩, ?_, ?_, ?_, hb'⟩
  · rw [Compiled.ops, List.length_append, count_steps]
    have he := sum_le_sum (fun i (_ : i ∈ univ) => hd i)
    rw [total, ← Nat.add_assoc] at he
    exact (Nat.add_le_add he hm).trans_eq (by ring)
  · have he := sum_le_sum (fun i (_ : i ∈ univ) => ht i)
    rw [total, ← Nat.add_assoc] at he
    exact (Nat.add_le_add he ht').trans_eq (by unfold roundTime; ring)
  · rw [Compiled.pulses, ← gateCount_eq]
    exact sum_le_sum fun i _ => hb i

end Build

/-- A simultaneous footprint, steps and duration guarantee for the same
compiled object used to define the noisy process. -/
theorem realize {v e h : ℕ} (hz : Zoned params) (he : 0 < e)
    (hs : params.tMove ≤ h) (hr : 6 * u * 2 ^ (e - 1) ≤ v * h ^ e)
    (hN : 0 < Fintype.card (Register J K Q V s)) (hτ : ∀ j, τ j ≠ j) :
    let N := Fintype.card (Register J K Q V s)
    let t := bitsPerSide e N
    let S := s + 2 + nx + nz
    ∃ (pos : Register J K Q V s → Point) (Z : Finset Point)
        (R : Compiled D τ cx cz params u (fun x => v * x ^ e) Z pos),
      Function.Injective pos ∧ (∀ i, pos i ∈ Z) ∧ Z.card ≤ 72 * (4 ^ e * N) ∧
      R.ops.length ≤ S * (48 * (t + 1) + 5) + 7 ∧
      R.time ^ (2 * e) ≤ roundScale params e h S ^ (2 * e) * (4 ^ e * N) ∧
      R.plan.pulses ≤ gateCount s nx nz ∧ R.readout.trace.moments.length ≤ 1 := by
  let t := bitsPerSide e (Fintype.card (Register J K Q V s))
  obtain ⟨hn,hc⟩ := cells_bound he hN
  have hslot : Fintype.card (Register J K Q V s) ≤ Fintype.card (Slot (t + 1)) := by
    rw [show Fintype.card (Slot (t + 1)) = 4 ^ (t + 1) by simp [Slot, ← mul_pow]]
    exact hn.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ t))
  obtain ⟨layout⟩ := Function.Embedding.nonempty_of_card_le hslot
  obtain ⟨R,hsteps,ht,hb⟩ := compile D τ cx cz (hz.array he hs hr t) layout hn hτ
  exact ⟨centre layout, footprint t, R, centre_injective layout,
    fun i => square_subset_footprint t (centre_mem layout i),
    (card_footprint t).trans (Nat.mul_le_mul_left _ hc), hsteps,
    (Nat.pow_le_pow_left ht _).trans (roundTime_pow_le he hN _ _ _), hb⟩

end

end AtomArray.Transport.Cat.Schedule
