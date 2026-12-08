/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompileWellFormed
import FTQCLean.FT.Tower.Tower

/-!
# The threshold theorem for iterated encoding by fixed gadgets

Iterating `Gadgets.compile` on a circuit `C₀` gives the tower `k ↦ compile^[k] C₀`. If one level
of encoding has the two properties of `Gadgets.levelReduces_compile_of_frame` (noiseless
simulation and frame covariance of the decoder for the bad truncated exRecs) on a class of
circuits closed under encoding, the tower tolerates every physical rate below
`1 / exRecBound.choose 2`, the threshold of Gottesman, eq. (14.54), for `t = 1`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and
Section 14.3.2 (eq. (14.54)); Aliferis–Gottesman–Preskill, quant-ph/0504218, §5.

## Main statements

* `FTQCLean.Tower.Gadgets.toleratesRate_iterate_of_frame`: the threshold theorem for
  `k ↦ pauliModel (compile^[k] C₀)` from noiseless simulation and frame covariance.
* `FTQCLean.Tower.Gadgets.IsWellFormed.toleratesRate_iterate_of_frame`: the same for well-formed
  gadgets and circuits, with noiseless simulation and frame covariance required on well-formed
  circuits only.
-/

open Finset

namespace FTQCLean.Tower.Gadgets

variable (G : Gadgets) {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for iterated encoding** (Gottesman, Theorem 10.4, for `t = 1`). Let
`W` be a class of circuits closed under `G.compile` (such as the circuits whose fragment is
`Frag.WellFormed`, when the gadget fragments are) on which one level of encoding has noiseless
simulation (`hlaw`) and frame covariance for the bad truncated exRecs (`hframe`). Then for every
circuit `C₀` of `W` the tower `k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate
`0 ≤ p` with `exRecBound.choose 2 * p < 1`. -/
theorem toleratesRate_iterate_of_frame (W : Circ Out → Prop) (hW : ∀ C, W C → W (G.compile C))
    (hlaw : ∀ C, W C → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀, (G.compile C).frag.recLaw s₁ =
      C.frag.recLaw s₀)
    (hframe : ∀ C, W C → ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) 1 C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    (C₀ : Circ Out) (hC₀ : W C₀) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  toleratesRate_of_levelReduces_tower_of_mem G.compile W hW (Nat.cast_nonneg _)
    (fun C hC _ hq => G.levelReduces_compile_of_frame C (hlaw C hC) (hframe C hC) hq)
    (fun k => G.compile^[k] C₀) (fun k => Function.iterate_succ_apply' G.compile k C₀) hC₀ hp hθ

/-- **The threshold theorem for iterated encoding by well-formed gadgets** (Gottesman,
Theorem 10.4, for `t = 1`). If the gadgets are well formed (`Gadgets.IsWellFormed`) and one level
of encoding of every well-formed circuit has noiseless simulation (`hlaw`) and frame covariance
for the bad truncated exRecs (`hframe`), then for every well-formed circuit `C₀` the tower
`k ↦ pauliModel (G.compile^[k] C₀)` tolerates every rate `0 ≤ p` with
`exRecBound.choose 2 * p < 1`. -/
theorem IsWellFormed.toleratesRate_iterate_of_frame {G : Gadgets} (hG : G.IsWellFormed)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hframe : ∀ C : Circ Out, C.frag.WellFormed → ∀ Φ F₁, (G.compile C).frag.Adm Φ F₁ →
      ∃ F₀ v, C.frag.Adm (FT.truncBad (G.exRec C) 1 C.frag.order Φ) F₀ ∧ Symp.x v = 0 ∧
        ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
          G.decode C (s₁ + (G.compile C).frag.flip F₁) = G.decode C s₁ + C.frag.flipIn v F₀)
    (C₀ : Circ Out) (hC₀ : C₀.frag.WellFormed) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (G.exRecBound.choose 2 : ℝ) * p < 1) :
    ToleratesRate I (fun k => pauliModel (G.compile^[k] C₀)) p :=
  G.toleratesRate_iterate_of_frame (fun C => C.frag.WellFormed)
    (fun _ hC => hG.wellFormed_compile hC) hlaw hframe C₀ hC₀ hp hθ

end FTQCLean.Tower.Gadgets
