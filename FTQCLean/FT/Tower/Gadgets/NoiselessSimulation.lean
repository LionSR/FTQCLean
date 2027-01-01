/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.GadgetTower
import FTQCLean.FT.Tower.Gadgets.Noiseless.Decode
import FTQCLean.FT.Tower.Gadgets.Noiseless.Factor
import FTQCLean.FT.Tower.Gadgets.Noiseless.Construct
import FTQCLean.FT.Tower.Gadgets.Noiseless.Rect

/-!
# Noiseless simulation by fixed gadgets

The threshold theorem for iterated encoding by well-formed gadgets
(`Gadgets.IsWellFormed.toleratesRate_iterate_of_frame`) has the hypothesis `hlaw`: the ideal law
of the records of `G.compile C` decoded to `s₀` is the ideal law of `s₀` in `C`. This file
derives it from a simulation relation between the tracked frames, the encoded state and the
simulated state, preserved by every rectangle (`Gadgets.SimRel`, the correctness of rectangles of
Aliferis–Gottesman–Preskill), and states the threshold theorem with that hypothesis. Logical
gadgets (`Gadgets.IsLogical`: identities of matrices on the qubits of each fixed fragment) give
a simulation relation for every well-formed circuit (`Gadgets.IsLogical.simRel`), so the threshold
theorem holds with noiseless simulation replaced by logical gadgets.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218, §3 (correctness of rectangles) and §5;
Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 10 and Section 14.3.

## Main statements

* `FTQCLean.Tower.Gadgets.levelReduces_compile_of_simRel`: level reduction of one level of
  encoding from a simulation relation and frame covariance.
* `FTQCLean.Tower.Gadgets.IsWellFormed.toleratesRate_iterate_of_simRel`: the threshold theorem
  for iterated encoding by well-formed gadgets, with noiseless simulation replaced by a
  simulation relation for every well-formed circuit.
* `FTQCLean.Tower.Gadgets.IsWellFormed.toleratesRate_iterate_of_isLogical`: the threshold
  theorem for iterated encoding by well-formed logical gadgets.
-/

namespace FTQCLean.Tower.Gadgets

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **Level reduction of one level of encoding from a simulation relation** (Gottesman,
Theorem 14.6 with eq. (14.49); Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3 and §9):
noiseless simulation (`hlaw` of `Gadgets.levelReduces_compile_of_frame`) is supplied by
`Gadgets.SimRel`. -/
theorem levelReduces_compile_of_simRel (t : ℕ) (G : Gadgets) (C : Circ Out) (R : G.SimRel C)
    (hframe : ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (pauliModel (G.compile C)) (pauliModel C) q
      (G.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  G.levelReduces_compile_of_frame C t R.sum_decode_recLaw hframe hq

/-- **The threshold theorem for iterated encoding by well-formed gadgets, from simulation
relations** (Gottesman, Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §5
and §9). If the gadgets are well formed, one level of encoding of every well-formed circuit has
a simulation relation (`Gadgets.SimRel`) and frame covariance for the bad truncated exRecs
(`hframe`), then for every well-formed circuit `C₀` the tower
`k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`exRecBound.choose (t + 1) * p ^ t < 1`. -/
theorem IsWellFormed.toleratesRate_iterate_of_simRel (t : ℕ) {G : Gadgets}
    (hG : G.IsWellFormed)
    (hsim : ∀ C : Circ Out, C.frag.WellFormed → Nonempty (G.SimRel C))
    (hframe : ∀ C : Circ Out, C.frag.WellFormed → ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  hG.toleratesRate_iterate_of_frame t
    (fun C hC s₀ => (hsim C hC).some.sum_decode_recLaw s₀) hframe C₀ hC₀ hp hθ

/-- **The threshold theorem for iterated encoding by well-formed logical gadgets** (Gottesman,
Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §3, §5 and §9). If the gadgets
are well formed and logical (`Gadgets.IsLogical`: properties of the fixed fragments, each an
identity of matrices on the qubits of one fragment) and frame covariance holds for the bad
truncated exRecs (`hframe`), then for every well-formed circuit `C₀` the tower
`k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`exRecBound.choose (t + 1) * p ^ t < 1`. -/
theorem IsWellFormed.toleratesRate_iterate_of_isLogical (t : ℕ) {G : Gadgets}
    (hG : G.IsWellFormed)
    (H : G.IsLogical)
    (hframe : ∀ C : Circ Out, C.frag.WellFormed → ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) t C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose (t + 1) : ℝ) * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  hG.toleratesRate_iterate_of_simRel t (fun _ hC => ⟨H.simRel hC⟩) hframe C₀ hC₀ hp hθ

end FTQCLean.Tower.Gadgets
