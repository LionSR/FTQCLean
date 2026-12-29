/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.FrameRecords
import FTQCLean.Machine.Transport.Exponential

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
  [DecidableEq (B → F2)] {m : FlatCircuit A} {p q : A → Point} {L d : ℕ}
  {g f : δ ↪ A} {a : A → F2} {M : B → Pauli δ} {C : StabCode δ}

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
      ShiftTime C d u v e tr.totalDur (tr.moments.flatten.numMeas - C.rank) := by
  have h := run_causal hr
  constructor
  · exact (Nat.le_add_right _ _).trans (h.frame_bits hM hx (U := ∅) (V := ∅)
      (by simp) (fun i hi => (notMem_empty i hi).elim))
  exact time_of_rank (f := f) hp hs hr hM hd hd' he hm hR hg fun _ _ hd he =>
    Nat.le_sub_of_add_le' (h.frame_bits hM hx hd he)

end AtomArray.Transport
