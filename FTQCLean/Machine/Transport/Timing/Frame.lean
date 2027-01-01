/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameRecords
import FTQCLean.Codes.Quantum.ExtractionLimits.FrameScore
import FTQCLean.Machine.Transport.Array.PauliPull
import FTQCLean.Machine.Transport.Timing.Exponential

/-!
# Readout versus time with a software Pauli frame

The schedule is fixed. A classical algorithm processes every measured bit
and reports the syndrome and a Pauli byproduct. All other ancillas are
discarded. Causality forces readout in excess of the stabilizer rank if the
array is operated below the propagation scale.
-/

open Finset LocalCode

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {m : FlatCircuit A} {p q : A → Point} {L d : ℕ}
  {g f : δ ↪ A} {a : A → F2} {M : B → Pauli δ} {C : StabCode δ}

/-- Probability of passing the syndrome test after a Pauli correction
computed from the actual measured bits. -/
noncomputable def readoutScore (M : B → Pauli δ) (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2)
    (report : (Fin m.numMeas → F2) → B → F2) (frame : (Fin m.numMeas → F2) → Pauli δ) : ℝ :=
  (dataFamily m g f a univ).frameScore M (fun i => report i.1.val) (fun i => frame i.1.val)

/-- Actual unconditioned array circuits have sharp Pauli transfer. -/
theorem Causal.sharp (h : Causal m p q L) (g f : δ ↪ A) (a : A → F2) :
    (dataFamily m g f a univ).SharpOnPaulis := by
  intro P hn
  obtain ⟨E, he⟩ := (dataFamily_pauli h.hermitian g f a P).resolve_left hn
  rw [he]
  exact Pauli.toMatrix_mem_unitaryGroup _

/-- With a success threshold of `2^(-(t+1))`, at most `2t` of the bits
required by the exact converse may be missing. -/
theorem Causal.readout_bits (h : Causal m p q L) (hM : C.IsGeneratedBy M)
    {report : (Fin m.numMeas → F2) → B → F2} {frame : (Fin m.numMeas → F2) → Pauli δ}
    {t : ℕ} (hx : 1 < 2 ^ (t + 1) * readoutScore M m g f a report frame) {U V : Finset δ}
    (hd : Disjoint U V) (he : IsSeparated (spacing (q ∘ f)) (2 * L + 1) U V) :
    C.rank + shiftRank C M U V ≤ m.numMeas + 2 * t := by
  refine (h.sharp g f a).record_bits (dataFamily_isTP h.hermitian g f a) hM
    (h.factors g f a) hd he (fun i => i.1.val) report frame ?_ hx
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

variable [DecidableEq (B → F2)]

/-- The two outputs of the classical algorithm depend only on the measured bits. -/
def Framed (M : B → Pauli δ) (m : FlatCircuit A) (g f : δ ↪ A) (a : A → F2) : Prop :=
  ∃ (report : (Fin m.numMeas → F2) → B → F2) (frame : (Fin m.numMeas → F2) → Pauli δ),
    (dataFamily m g f a univ).IsFramed M (fun i => report i.1.val) (fun i => frame i.1.val)

/-- Each separated shared syndrome costs one additional measured bit. -/
theorem Causal.frame_bits (h : Causal m p q L) (hM : C.IsGeneratedBy M)
    (hx : Framed M m g f a) {U V : Finset δ}
    (hd : Disjoint U V) (he : IsSeparated (spacing (q ∘ f)) (2 * L + 1) U V) :
    C.rank + shiftRank C M U V ≤ m.numMeas := by
  obtain ⟨report, frame, hx⟩ := hx
  have hc := hx.record_card hM (h.factors g f a) hd he (fun i => i.1.val)
    (fun _ _ _ _ hr => ⟨congrArg report hr, congrArg (fun i => (frame i).toSymp) hr⟩)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

variable {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {u v R e : ℕ}

omit [DecidableEq (B → F2)] in
theorem time_of_bits {b : ℕ} (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hx : ∀ U V, Disjoint U V →
      IsSeparated (spacing ((Conf.pos tr.finalConf) ∘ f)) (2 * radius params c σ + 1) U V →
      C.rank + shiftRank C M U V ≤ b) :
    C.rank ≤ b ∧ ShiftTime C d u v e tr.totalDur (b - C.rank) := by
  constructor
  · exact (Nat.le_add_right _ _).trans (hx ∅ ∅ (by simp) (fun i hi => (notMem_empty i hi).elim))
  exact time_of_rank (f := f) hp hs hr hM hd hd' he hm hR hg fun U V hd he =>
    Nat.le_sub_of_add_le' (hx U V hd he)

omit [DecidableEq (B → F2)] in
/-- **Readout and time at arbitrary success thresholds.** More than one
half suffices for the exact readout constraints. For smaller probabilities
the budget of measured bits increases by just two per factor of two. -/
theorem readout_time_bound {t : ℕ} (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    {report : (Fin tr.moments.flatten.numMeas → F2) → B → F2}
    {frame : (Fin tr.moments.flatten.numMeas → F2) → Pauli δ}
    (hx : 1 < 2 ^ (t + 1) * readoutScore M tr.moments.flatten g f a report frame) :
    let b := tr.moments.flatten.numMeas + 2 * t
    C.rank ≤ b ∧ ShiftTime C d u v e tr.totalDur (b - C.rank) :=
  time_of_bits (f := f) hp hs hr hM hd hd' he hm hR hg fun _ _ =>
    (run_causal hr).readout_bits hM hx

/-- **Readout and time tradeoff for exact extraction up to a Pauli frame.**
With `m` measured bits, use `m - rank` in all three propagation constraints.
This holds for redundant checks as well as arbitrary classical decoders. -/
theorem framed_time_bound (hp : Function.Injective c.pos) (hs : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr) (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (he : 0 < e)
    (hm : MovesWithin params c σ u (fun τ => v * τ ^ e))
    (hR : params.rGate2 ≤ (R : ℤ) ^ 2) (hg : u * R ≤ v * params.tRydberg ^ e)
    (hx : Framed M tr.moments.flatten g f a) :
    C.rank ≤ tr.moments.flatten.numMeas ∧
      ShiftTime C d u v e tr.totalDur (tr.moments.flatten.numMeas - C.rank) :=
  time_of_bits (f := f) hp hs hr hM hd hd' he hm hR hg fun _ _ =>
    (run_causal hr).frame_bits hM hx

end AtomArray.Transport
