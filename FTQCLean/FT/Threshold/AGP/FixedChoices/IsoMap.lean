/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.SteaneGadgets

/-!
# The record of a relabelled circuit

Let the program of a CSS circuit `C₂` be that of a circuit `C₁` with its labels moved along a
bijection `λ` and its qubits along an injective map, and let corresponding locations have the same
basis. Then a run of `C₂` with the faults `F` and the tape `ω` records at `λ l` what a run of `C₁`
with the faults `F ∘ λ` and the tape `ω ∘ λ` records at `l`: the two pictures of `C₂`, seen
through the map of the qubits and the labels, are those of `C₁` (P. Aliferis, D. Gottesman and
J. Preskill, §8.3).

## Main statements

* `CSSTower.Circuit.record_map`: **the record of a relabelled circuit**.
* `CSSTower.Circuit.record_map_symm`: the same, with the faults and the tape moved the other way.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6.
-/

namespace CSSTower

namespace Circuit

variable {Out Out' : Type} {C₁ : Circuit Out} {C₂ : Circuit Out'} (lab : C₁.L ≃ C₂.L)
  {σ : C₁.Q → C₂.Q} (hσ : Function.Injective σ)
  (hP : C₂.prog = C₁.prog.map fun y => (lab y.1, y.2.map σ hσ))
  (hb : ∀ l, C₂.basis (lab l) = C₁.basis l)

include hP in
/-- **One picture of a relabelled circuit** records at `λ l` what the same picture of the
original circuit records at `l`. -/
theorem run_r_map (β : C₂.L → Bool) (G : C₂.L → PF) (ω : C₂.L → Bool) (l : C₁.L) :
    (run β C₂.prog G ω 0).r (lab l) = (run (β ∘ lab) C₁.prog (G ∘ lab) (ω ∘ lab) 0).r l := by
  have e : C₂.prog =
      (C₁.prog.map fun y => (y.1, y.2.map σ hσ)).map fun y => (lab y.1, y.2) := by
    simp only [hP, List.map_map, Function.comp_def]
  have h1 := congrArg (fun s => s.r l)
    (run_relab lab lab.injective β (C₁.prog.map fun y => (y.1, y.2.map σ hσ)) G ω 0)
  have h2 := congrArg (fun s => s.r l)
    (run_map σ hσ (β ∘ lab) C₁.prog (G ∘ lab) (ω ∘ lab) 0)
  rw [e]
  exact h1.trans h2

include hP hb in
/-- **The record of a relabelled circuit** at `λ l` is the record of the original circuit at
`l`, for the faults and the tape moved along `λ`. -/
theorem record_map (F : C₂.L → Fault) (ω : C₂.L → Bool) (l : C₁.L) :
    C₂.record F ω (lab l) = C₁.record (F ∘ lab) (ω ∘ lab) l := by
  have hb' : C₂.basis ∘ lab = C₁.basis := funext hb
  have hb'' : (fun l => !C₂.basis l) ∘ lab = fun l => !C₁.basis l :=
    funext fun l => by simp [hb]
  have hX : (run C₂.basis C₂.prog (fun l => (F l).1) ω 0).r (lab l) =
      (run C₁.basis C₁.prog (fun l => ((F ∘ lab) l).1) (ω ∘ lab) 0).r l :=
    (run_r_map lab hσ hP _ _ ω l).trans (congrArg (fun β =>
      (run β C₁.prog (fun l => ((F ∘ lab) l).1) (ω ∘ lab) 0).r l) hb')
  have hZ : (run (fun l => !C₂.basis l) C₂.prog (fun l => (F l).2) ω 0).r (lab l) =
      (run (fun l => !C₁.basis l) C₁.prog (fun l => ((F ∘ lab) l).2) (ω ∘ lab) 0).r l :=
    (run_r_map lab hσ hP _ _ ω l).trans (congrArg (fun β =>
      (run β C₁.prog (fun l => ((F ∘ lab) l).2) (ω ∘ lab) 0).r l) hb'')
  unfold record xRun zRun
  rw [hb l, hX, hZ]

include hP hb in
/-- **The record of a circuit is that of the relabelled circuit**, at the moved label, for the
faults and the tape moved back. -/
theorem record_map_symm (F : C₁.L → Fault) (ω : C₁.L → Bool) (l : C₁.L) :
    C₁.record F ω l = C₂.record (F ∘ lab.symm) (ω ∘ lab.symm) (lab l) := by
  rw [record_map lab hσ hP hb]
  simp [Function.comp_def]

end Circuit

end CSSTower
