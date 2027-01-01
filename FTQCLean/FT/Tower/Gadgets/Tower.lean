/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.GadgetCircuit
import FTQCLean.FT.Threshold.AccuracyTheorem

/-!
# The tower of encodings

An encoding `compile : Circ Out → Circ Out` that maps circuits to circuits with the same classical
output can be iterated: `compile^[k] C₀` is the circuit `C₀` encoded `k` times. If one level of
encoding reduces noise of rate `q` to noise of rate `c * q ^ (t + 1)`, uniformly in the circuit,
the threshold theorem applies to the tower `k ↦ pauliModel (compile^[k] C₀)`: below the threshold
`c * p ^ t < 1`, the outcome distribution of a high enough level under adversarial Pauli noise of
rate `p` is arbitrarily close to the ideal outcome distribution of `C₀`. For a code correcting
`t = 1` error the rate is `c * q ^ 2` and the threshold `c * p < 1` (the `_one` forms).

The hypothesis is one statement about `compile`, quantified over all circuits; no assumption is
made level by level. It is the conclusion of `levelReduces_of_frame` for an encoding whose
gadgets are fault tolerant.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its
proof in Section 14.3.2; Aliferis–Gottesman–Preskill, quant-ph/0504218 (v3), §5 (`t = 1`) and
§9 (general `t`).

## Main statements

* `FTQCLean.Tower.toleratesRate_of_levelReduces_tower_of_mem`: the same on a class of circuits
  closed under the encoding.
* `FTQCLean.Tower.toleratesRate_of_levelReduces_tower`: the threshold theorem for any tower with
  `T (k + 1) = compile (T k)`.
* `FTQCLean.Tower.toleratesRate_iterate`: the threshold theorem for `k ↦ compile^[k] C₀`.
* `FTQCLean.Tower.toleratesRate_of_levelReduces_tower_of_mem_one`,
  `FTQCLean.Tower.toleratesRate_of_levelReduces_tower_one`,
  `FTQCLean.Tower.toleratesRate_iterate_one`: the case `t = 1`.
-/

namespace FTQCLean.Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold theorem for a tower of encodings, on a class of circuits.** If the class
`W` of circuits is closed under `compile`, contains the circuit `T 0`, and every circuit `C` of
`W` and every rate `0 ≤ q` satisfy
`LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ (t + 1))`, every tower `T`
with `T (k + 1) = compile (T k)` tolerates every rate `0 ≤ p` with `c * p ^ t < 1` (Gottesman,
Theorem 10.4; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §9). The class is, for example,
that of the circuits in which every qubit is prepared before it is used. -/
theorem toleratesRate_of_levelReduces_tower_of_mem (t : ℕ) (compile : Circ Out → Circ Out)
    (W : Circ Out → Prop) (hW : ∀ C, W C → W (compile C)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out), W C → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ (t + 1)))
    (T : ℕ → Circ Out) (hT : ∀ k, T (k + 1) = compile (T k)) (hT0 : W (T 0)) {p : ℝ}
    (hp : 0 ≤ p) (hθ : c * p ^ t < 1) : ToleratesRate I (fun k => pauliModel (T k)) p := by
  have hTW : ∀ k, W (T k) := fun k => by
    induction k with
    | zero => exact hT0
    | succ k ih => rw [hT k]; exact hW _ ih
  have key : ∀ (C' C : Circ Out), C' = compile C → W C → ∀ q, 0 ≤ q →
      LevelReduces I (pauliModel C') (pauliModel C) q (c * q ^ (t + 1)) := by
    rintro _ C rfl hC q hq
    exact h C hC q hq
  refine toleratesRate_of_levelReduces (Loc := fun k => (T k).Loc) (fun k => pauliModel (T k))
    (t := t) hc hp hθ fun k q hq _ => ?_
  exact key _ _ (hT k) (hTW k) q hq

/-- **The threshold theorem for a tower of encodings.** If every circuit `C` and every rate
`0 ≤ q` satisfy `LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ (t + 1))`,
every tower `T` with `T (k + 1) = compile (T k)` tolerates every rate `0 ≤ p` with
`c * p ^ t < 1` (Gottesman, Theorem 10.4). -/
theorem toleratesRate_of_levelReduces_tower (t : ℕ) (compile : Circ Out → Circ Out) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out) (q : ℝ), 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ (t + 1)))
    (T : ℕ → Circ Out) (hT : ∀ k, T (k + 1) = compile (T k)) {p : ℝ} (hp : 0 ≤ p)
    (hθ : c * p ^ t < 1) : ToleratesRate I (fun k => pauliModel (T k)) p :=
  toleratesRate_of_levelReduces_tower_of_mem t compile (fun _ => True) (fun _ _ => trivial) hc
    (fun C _ => h C) T hT trivial hp hθ

/-- **The threshold theorem for iterated encoding.** Under the uniform level reduction
`q ↦ c * q ^ (t + 1)` of `compile`, the tower `k ↦ pauliModel (compile^[k] C₀)` tolerates every
rate `0 ≤ p` with `c * p ^ t < 1`: for every `ε > 0` there is a level beyond which adversarial
Pauli noise of rate at most `p` leaves the outcome distribution within `ε` of the ideal outcome
distribution of `C₀` (Gottesman, Theorem 10.4). -/
theorem toleratesRate_iterate (t : ℕ) (compile : Circ Out → Circ Out) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out) (q : ℝ), 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ (t + 1)))
    (C₀ : Circ Out) {p : ℝ} (hp : 0 ≤ p) (hθ : c * p ^ t < 1) :
    ToleratesRate I (fun k => pauliModel (compile^[k] C₀)) p :=
  toleratesRate_of_levelReduces_tower t compile hc h (fun k => compile^[k] C₀)
    (fun k => Function.iterate_succ_apply' compile k C₀) hp hθ

/-! ### The case `t = 1` -/

/-- `Tower.toleratesRate_of_levelReduces_tower_of_mem` for `t = 1`: the level reduction
`q ↦ c * q ^ 2` and the threshold `c * p < 1` (Gottesman, Theorem 10.4). -/
theorem toleratesRate_of_levelReduces_tower_of_mem_one (compile : Circ Out → Circ Out)
    (W : Circ Out → Prop) (hW : ∀ C, W C → W (compile C)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out), W C → ∀ q : ℝ, 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ 2))
    (T : ℕ → Circ Out) (hT : ∀ k, T (k + 1) = compile (T k)) (hT0 : W (T 0)) {p : ℝ}
    (hp : 0 ≤ p) (hθ : c * p < 1) : ToleratesRate I (fun k => pauliModel (T k)) p :=
  toleratesRate_of_levelReduces_tower_of_mem 1 compile W hW hc h T hT hT0 hp (by rwa [pow_one])

/-- `Tower.toleratesRate_of_levelReduces_tower` for `t = 1` (Gottesman, Theorem 10.4). -/
theorem toleratesRate_of_levelReduces_tower_one (compile : Circ Out → Circ Out) {c : ℝ}
    (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out) (q : ℝ), 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ 2))
    (T : ℕ → Circ Out) (hT : ∀ k, T (k + 1) = compile (T k)) {p : ℝ} (hp : 0 ≤ p)
    (hθ : c * p < 1) : ToleratesRate I (fun k => pauliModel (T k)) p :=
  toleratesRate_of_levelReduces_tower 1 compile hc h T hT hp (by rwa [pow_one])

/-- `Tower.toleratesRate_iterate` for `t = 1` (Gottesman, Theorem 10.4). -/
theorem toleratesRate_iterate_one (compile : Circ Out → Circ Out) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ (C : Circ Out) (q : ℝ), 0 ≤ q →
      LevelReduces I (pauliModel (compile C)) (pauliModel C) q (c * q ^ 2))
    (C₀ : Circ Out) {p : ℝ} (hp : 0 ≤ p) (hθ : c * p < 1) :
    ToleratesRate I (fun k => pauliModel (compile^[k] C₀)) p :=
  toleratesRate_iterate 1 compile hc h C₀ hp (by rwa [pow_one])

end FTQCLean.Tower
