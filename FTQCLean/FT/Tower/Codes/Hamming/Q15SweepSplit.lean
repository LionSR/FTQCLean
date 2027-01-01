/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Certificates.SigSweep

/-!
# Splitting the backward sweep of the signatures of single faults

The signatures of the single faults of an instruction list `L` (`Reflect.sweepSigs`) are
produced by one backward sweep. The sweep of a concatenation `L₁ ++ L₂` is the sweep of `L₂`
followed by the sweep of `L₁` from the operators that the sweep of `L₂` produces at its start
(`Q15.sweep_append`). A test of all signatures therefore splits into tests of the segments
`L[a, b)` of `L`, each started from the operators at its end and producing the operators at its
start (`Q15.segOK`); these are the pieces decided by the kernel for the preparations and the
error correction of the `[[15, 7, 3]]` quantum Hamming code.

## Main statements

* `FTQCLean.Tower.Hamming.Q15.sweep_append`: the sweep of a concatenation.
* `FTQCLean.Tower.Hamming.Q15.tailOK_of_segOK`: the step from one segment to the next.
* `FTQCLean.Tower.Hamming.Q15.all_sweepSigs_of_tailOK`: the test of all signatures.
-/

namespace FTQCLean.Tower.Hamming.Q15

open Reflect

/-- **The backward sweep of a concatenation** is the sweep of the first part from the operators
that the sweep of the second part produces at its start. -/
theorem sweep_append (rec : ℕ → ℕ) (Ps : List (ℕ × ℕ)) (L₂ : List RawOp) :
    ∀ (L₁ : List RawOp) (k : ℕ), sweep rec Ps (L₁ ++ L₂) k =
      ((sweep rec (sweep rec Ps L₂ (k + L₁.length)).1 L₁ k).1,
        (sweep rec (sweep rec Ps L₂ (k + L₁.length)).1 L₁ k).2 ++
          (sweep rec Ps L₂ (k + L₁.length)).2)
  | [], k => by simp [sweep]
  | o :: L₁, k => by
    rw [List.cons_append, sweep_cons, sweep_append rec Ps L₂ L₁ (k + 1), sweep_cons,
      List.length_cons, show k + 1 + L₁.length = k + (L₁.length + 1) by omega, List.cons_append]

/-- The signatures of the single faults of the instructions `L` placed from position `k` on,
swept back from the operators `Ps`. -/
def sigsFrom (Fs : List Fn) (Ps : List (ℕ × ℕ)) (L : List RawOp) (k : ℕ) : List ℕ :=
  (L.zip (sweep (recOf Fs) Ps L k).2).flatMap fun p => locSigs p.1 p.2

theorem sigsFrom_append (Fs : List Fn) (Ps : List (ℕ × ℕ)) (L₁ L₂ : List RawOp) (k : ℕ) :
    sigsFrom Fs Ps (L₁ ++ L₂) k =
      sigsFrom Fs (sweep (recOf Fs) Ps L₂ (k + L₁.length)).1 L₁ k ++
        sigsFrom Fs Ps L₂ (k + L₁.length) := by
  rw [sigsFrom, sweep_append, List.zip_append (length_sweep_snd _ _ _ _).symm,
    List.flatMap_append, sigsFrom, sigsFrom]

/-- **The test of a segment** `L[a, b)`: swept back from the operators `Gb` at its end, it
produces the operators `Ga` at its start, and all signatures of its single faults pass `good`. -/
def segOK (Fs : List Fn) (good : ℕ → Bool) (L : List RawOp) (a b : ℕ)
    (Ga Gb : List (ℕ × ℕ)) : Bool :=
  (sweep (recOf Fs) Gb ((L.drop a).take (b - a)) a).1 == Ga &&
    (sigsFrom Fs Gb ((L.drop a).take (b - a)) a).all good

/-- The test of the tail `L[a, |L|)`: swept back from the operators of `Fs`, it produces the
operators `Ga` at its start, and all signatures of its single faults pass `good`. -/
def TailOK (Fs : List Fn) (good : ℕ → Bool) (L : List RawOp) (a : ℕ) (Ga : List (ℕ × ℕ)) :
    Prop :=
  (sweep (recOf Fs) (Fs.map Prod.fst) (L.drop a) a).1 = Ga ∧
    (sigsFrom Fs (Fs.map Prod.fst) (L.drop a) a).all good = true

theorem tailOK_length (Fs : List Fn) (good : ℕ → Bool) (L : List RawOp) :
    TailOK Fs good L L.length (Fs.map Prod.fst) := by
  simp [TailOK, sigsFrom, sweep]

/-- **The step from one segment to the next.** -/
theorem tailOK_of_segOK {Fs : List Fn} {good : ℕ → Bool} {L : List RawOp} {a b : ℕ}
    {Ga Gb : List (ℕ × ℕ)} (hab : a ≤ b) (hb : b ≤ L.length)
    (hs : segOK Fs good L a b Ga Gb = true) (ht : TailOK Fs good L b Gb) :
    TailOK Fs good L a Ga := by
  have hsplit : L.drop a = (L.drop a).take (b - a) ++ L.drop b := by
    conv_lhs => rw [← List.take_append_drop (b - a) (L.drop a)]
    rw [List.drop_drop, Nat.add_sub_cancel' hab]
  have hlen : a + ((L.drop a).take (b - a)).length = b := by
    rw [List.length_take, List.length_drop]
    omega
  simp only [segOK, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨ht1, ht2⟩ := ht
  refine ⟨?_, ?_⟩
  · rw [hsplit, sweep_append, hlen, ht1, hs.1]
  · rw [hsplit, sigsFrom_append, hlen, ht1, List.all_append, hs.2, ht2, Bool.and_self]

/-- **The test of all signatures of single faults** from the test of the whole list as a
tail. -/
theorem all_sweepSigs_of_tailOK {Fs : List Fn} {good : ℕ → Bool} {L : List RawOp}
    {G : List (ℕ × ℕ)} (h : TailOK Fs good L 0 G) : (sweepSigs Fs L).all good = true := by
  have h2 := h.2
  rw [List.drop_zero] at h2
  exact h2

end FTQCLean.Tower.Hamming.Q15
