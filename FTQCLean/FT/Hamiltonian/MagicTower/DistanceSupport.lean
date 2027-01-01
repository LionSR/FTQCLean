/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Tower.Coherent.Clifford.Frames

/-!
# Fault runs on a larger fault path

A fault run on a fault path `Φ` is the circuit with the ideal instrument outside `Φ` and arbitrary
operators on the qubits of the location at `Φ` (`QCoh.Frames`). The ideal instrument acts on the
qubits of its location, so a fault run on `Φ` is a fault run on every larger fault path.

## Main statements

* `QCoh.frames_mono`, `QCoh.runSpan_mono`: fault runs on a fault path are fault runs on a larger
  one.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Fault runs on a fault path are fault runs on a larger one: the ideal instrument acts on the
qubits of its location. -/
theorem frames_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ') :
    Frames D Φ ⊆ Frames D Φ' := fun M hM x hx =>
  ⟨fun hx' => (hM x hx).1 fun h' => hx' (h h'), fun _ b => by
    by_cases hxΦ : x.1 ∈ Φ
    · exact (hM x hx).2 hxΦ b
    · rw [(hM x hx).1 hxΦ]
      exact isLocalMat_skraus _ _ _ _ _ _⟩

/-- The span of the fault runs grows with the fault path. -/
theorem runSpan_mono (D : STower.Circuit Out) {Φ Φ' : Finset D.L} (h : Φ ⊆ Φ')
    (P : List (D.L × CSSTower.Op D.Q)) : runSpanP (H := H) D Φ P ≤ runSpanP D Φ' P :=
  Submodule.span_mono fun _ ⟨ξ, ⟨M, hM, hξ⟩, h₀, hw⟩ =>
    ⟨ξ, ⟨M, frames_mono D h hM, hξ⟩, h₀, hw⟩

end QCoh
