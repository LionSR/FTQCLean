/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: the waits of the filled program

The filled program of one level of the Steane simulation adds waiting locations to `FT(E)`.
A Pauli fault at a wait acts on one qubit between the last location before it on that qubit
and the next one, so it may be moved after that last location (the attribution of the waits
of Lemma 15.7). A pattern of Pauli faults of the filled program supported on `Φ` gives a
pattern of `FT(E)` supported on the attributed locations with the same frame on the cells of
`FT(E)` and on the qubits, hence with the same readings by the \*-decoder.

## Main statements

* `QHam.waitMerge`: the pattern of `FT(E)` with the faults of the waits moved.
* `QHam.gSupp_waitMerge`: it is supported on the attributed locations.
* `QHam.gfr_waitMerge`: its frame is that of the filled program on the cells of `FT(E)` and on
  the qubits.
* `QHam.read_toB_congr`: the readings of a frame depend only on these bits.
* `QHam.exists_sft_fault`: the readings of a pattern of the filled program are those of a
  pattern of `FT(E)` supported on the attributed locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), the attribution of the waits; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The faults of the waits moved to the locations they are attributed to**: at a location
of `FT(E)`, its own fault, with the operators before and after every wait attributed to it
added after it. -/
noncomputable def waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : (sft E.fixC).L → GFault (sft E.fixC).Q :=
  fun s =>
    ⟨(G (.inl s)).xb, (G (.inl s)).zb,
      (G (.inl s)).xa + ∑ w : WCell (sft E.fixC).prog (sftTime E.fixC σ),
        if wprev (sft E.fixC).prog (sftTime E.fixC σ) w = s then
          (G (.inr w)).xb + (G (.inr w)).xa else 0,
      (G (.inl s)).za + ∑ w : WCell (sft E.fixC).prog (sftTime E.fixC σ),
        if wprev (sft E.fixC).prog (sftTime E.fixC σ) w = s then
          (G (.inr w)).zb + (G (.inr w)).za else 0,
      (G (.inl s)).flip⟩

-- SKEL unit=g15.ld_wait size=S route=GSupp at inl and inr cells; isPrev_wattr puts q in opSupp
/-- **The moved faults are supported on the attributed locations.** -/
theorem gSupp_waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    {Φ : Finset (ftW E σ).L} {G : (ftW E σ).L → GFault (ftW E σ).Q}
    (hG : GSupp (ftW E σ) Φ G) :
    GSupp (sft E.fixC) (Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ)))
      (waitMerge E σ G) := by
  sorry

-- SKEL unit=g15.ld_wait size=M route=commute gRun steps on disjoint qubits along wprog (IsSched)
/-- **The frame of the moved faults** is that of the filled program on the cells of `FT(E)` and
on the qubits: between a wait and the last location before it on its qubit no location acts
on that qubit. -/
theorem gfr_waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) :
    (∀ s, (gfr (ftW E σ) G).c (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).c s) ∧
    (∀ s, (gfr (ftW E σ) G).a (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).a s) ∧
    (gfr (ftW E σ) G).x = (gfr (sft E.fixC) (waitMerge E σ G)).x ∧
    (gfr (ftW E σ) G).z = (gfr (sft E.fixC) (waitMerge E σ G)).z := by
  sorry

-- SKEL unit=g15.ld_wait size=S route=unfold toB, mPh, mCopy, mZ, starFam; regRec reads meas cells
/-- **The readings of a frame in the basis of the decoder depend only on the bits of the cells
of `FT(E)` and of the qubits.** -/
theorem read_toB_congr (E : STower.Circuit Out) (σ : E.L → ℕ)
    {W W' : BFr (ftW E σ).L (ftW E σ).Q} (hc : ∀ s, W.c (.inl s) = W'.c (.inl s))
    (ha : ∀ s, W.a (.inl s) = W'.a (.inl s)) (hx : W.x = W'.x) (hz : W.z = W'.z) :
    Dread E σ (W.toB E σ) = Dread E σ (W'.toB E σ) ∧
      Sread E σ (W.toB E σ) = Sread E σ (W'.toB E σ) := by
  sorry

/-- **The readings of a pattern of the filled program are those of a pattern of `FT(E)`**
supported on the attributed locations. -/
theorem exists_sft_fault (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    {Φ : Finset (ftW E σ).L} {G : (ftW E σ).L → GFault (ftW E σ).Q}
    (hG : GSupp (ftW E σ) Φ G) :
    ∃ G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q,
      GSupp (sft E.fixC) (Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ))) G₁ ∧
      Dread E σ (bfr E σ G) = Dread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) ∧
      Sread E σ (bfr E σ G) = Sread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) := by
  obtain ⟨hc, ha, hx, hz⟩ := gfr_waitMerge E σ hσ G
  exact ⟨waitMerge E σ G, gSupp_waitMerge E σ hσ hG,
    read_toB_congr E σ (W' := liftSft E σ (gfr (sft E.fixC) (waitMerge E σ G))) hc ha hx hz⟩

end QHam
