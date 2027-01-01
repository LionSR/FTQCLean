/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.Run

/-!
# The decisions of an AGP exRec read on the shared CSS circuit

In the Pauli-frame model of `AGP.OneBlock.Spec`, whether the ancillas of an exRec are accepted
(`AGP.OneBlock.Spec.Accepts`) and whether its rectangle is incorrect (`AGP.OneBlock.Spec.Fails`)
are decided on the final state of its frame circuit. This file reads that state off the runs of
the shared CSS circuit (`AGP.OneBlock.Spec.circuit`): its bit `b` is the qubit `b` of the run
of the circuit for `b < Q`, the data qubit `b - Q` of the run of the locations before the input
boundary for `Q ≤ b < Q + w`, and `0` above (`AGP.OneBlock.Spec.cssBit`). So the decisions of the
frame model are those of the decoder applied to the CSS runs; at a qubit measured in the picture,
the bit is the record of the measurement
(`AGP.OneBlock.Spec.testBit_final_eq_record` in `FTQCLean.FT.Threshold.AGP.Compiled.FrameFaults`).

## Main statements

* `AGP.OneBlock.Spec.testBit_final_eq_cssBit`: the bits of the final frame state are read from
  the CSS runs.
* `AGP.OneBlock.Spec.final_eq_of_cssBit`, `AGP.OneBlock.Spec.accepts_final_iff`,
  `AGP.OneBlock.Spec.fails_final_iff`: the final frame state, and hence acceptance and
  incorrectness, are those of any state with the bits read from the CSS runs.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3, Definition 14.1, Definition 14.7.
-/

namespace AGP

open FrameCircuit

namespace OneBlock.Spec

variable (D : Spec)

/-- **The bit `b` of the frame state read from the CSS runs** in the picture `p`, with the CSS
faults of the components `φ`, the zero tape and the initial state `s`: the qubit `b` of the run of
the circuit for `b < Q`, the data qubit `b - Q` of the run of the locations before the input
boundary for `Q ≤ b < Q + w`, and `false` otherwise. -/
def cssBit [NeZero D.n] [NeZero D.Q] (p : Pic) (φ : ℕ → ℕ)
    (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) (b : ℕ) : Bool :=
  if h : b < D.Q then
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) 0 s).v
      ⟨b, h⟩
  else if h' : b - D.Q < D.w ∧ b - D.Q < D.Q then
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
      (D.pfault p φ) 0 s).v ⟨b - D.Q, h'.2⟩
  else false

variable {D}

/-- **The final frame state is read from the CSS runs**: its bit `b` is `D.cssBit p φ s b`, when
the qubits of `s` are the bits of the input error `u`. -/
theorem testBit_final_eq_cssBit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) (b : ℕ) :
    (D.final p φ u).testBit b = D.cssBit p φ s b := by
  unfold cssBit
  split_ifs with h h'
  · exact testBit_final hD hw p φ hs ⟨b, h⟩
  · have hb : D.Q + (b - D.Q) = b := Nat.add_sub_cancel' (Nat.le_of_not_lt h)
    have := testBit_final_snap hD hw p φ hs hu ⟨b - D.Q, h'.2⟩ h'.1
    rwa [hb] at this
  · have hb : D.Q + D.w ≤ b := by omega
    rw [final, steps, run_append, run_append, testBit_run_stepsFrom_of_notMem,
      testBit_run_snap _ hw, testBit_run_stepsFrom_of_notMem,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    · simp only [Bool.false_xor]
      rw [decide_eq_false (by omega), Bool.false_and]
    · intro o ho hmem
      exact absurd ((hD o (List.mem_append_left _ ho)).1 _ hmem) (by omega)
    · intro o ho hmem
      exact absurd ((hD o (List.mem_append_right _ ho)).1 _ hmem) (by omega)

/-- The final frame state is any number whose bits are read from the CSS runs. -/
theorem final_eq_of_cssBit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) {x : ℕ}
    (hx : ∀ b, x.testBit b = D.cssBit p φ s b) :
    D.final p φ u = x :=
  Nat.eq_of_testBit_eq fun b => (testBit_final_eq_cssBit hD hw p φ hs hu b).trans (hx b).symm

/-- **Acceptance read on the CSS runs**: the ancillas of the picture `p` are accepted in the frame
model exactly when they are on any state whose bits are read from the CSS runs. -/
theorem accepts_final_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) {x : ℕ}
    (hx : ∀ b, x.testBit b = D.cssBit p φ s b) :
    D.Accepts p (D.final p φ u) ↔ D.Accepts p x := by
  rw [final_eq_of_cssBit hD hw p φ hs hu hx]

/-- **Incorrectness read on the CSS runs**: the rectangle is incorrect in the picture `p` of the
frame model exactly when it is on any state whose bits are read from the CSS runs. -/
theorem fails_final_iff [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) {x : ℕ}
    (hx : ∀ b, x.testBit b = D.cssBit p φ s b) :
    D.Fails p (D.final p φ u) ↔ D.Fails p x := by
  rw [final_eq_of_cssBit hD hw p φ hs hu hx]

end OneBlock.Spec

end AGP
