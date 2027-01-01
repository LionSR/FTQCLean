/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AccuracyFamily
import FTQCLean.FT.Threshold.Fibonacci.EncodedLevel
import FTQCLean.FT.Tower.CSS.Circuits.QuantumThreshold

/-!
# The threshold of the Fibonacci scheme

A CSS circuit is simulated by the Fibonacci scheme on top of the concatenated `[[7, 1, 3]]` code:
the circuit is encoded `k` times with the `[[7, 1, 3]]` code (`CSSTower.tower`), and the result is
encoded with the Bell pairs of level `14` of the Fibonacci scheme
(`FibonacciScheme.fibEncode`). Physical noise of rate `67 / 100000` becomes noise of rate
`24 / 10 ^ 8` on the circuit below, under the threshold `1 / 327645` of the concatenated code. So
the family of these simulations tolerates the rate `6.7 × 10⁻⁴`
(`FibonacciScheme.fibFamily_tolerates`) for adversarial local stochastic noise, and its threshold is
at least this value (`FibonacciScheme.threshold_ge`), as claimed by P. Aliferis and J. Preskill for
CSS operations.

## Main definitions

* `FibonacciScheme.sevenFamily`: the family of the towers of the `[[7, 1, 3]]` code.
* `FibonacciScheme.fibFamily`: the family of the simulations by the Fibonacci scheme.

## Main statements

* `FibonacciScheme.statDist_fibEncode_le`: the accuracy of the simulations.
* `FibonacciScheme.fibFamily_tolerates`, `FibonacciScheme.threshold_ge`: **the threshold is at
  least `6.7 × 10⁻⁴`.**

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Sections III and IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (draft of 31 March 2026), Section 13.1 and Definition 14.10.
-/

open Finset CSSTower

namespace FibonacciScheme

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **Accuracy of the Fibonacci scheme**: under every adversarial local stochastic noise of rate at
most `67 / 100000`, the simulation of a CSS circuit `C` with `T` locations by the Fibonacci scheme
on `l` levels of the `[[7, 1, 3]]` code is within `T (1 / 327645) (327645 · 24 / 10 ^ 8) ^ (2 ^ l)`
of the ideal outcome distribution of `C`. -/
theorem statDist_fibEncode_le (C : Circuit Out) (l : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (fibEncode (tower C l)).noisy I) (hν : ∀ L, ν.rate L ≤ 67 / 100000) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * (24 / 10 ^ 8)) ^ (2 ^ l)) := by
  obtain ⟨ν', h1, h2⟩ := levelReduces_fibEncode (tower C l) I ν hν
  rw [← h1]
  exact tower_statDist_le' C (by norm_num) (by norm_num) l ν' h2

variable (Out) in
/-- **The family of the towers of the `[[7, 1, 3]]` code** (Gottesman, Definition 14.10), for all
CSS circuits. -/
noncomputable def sevenFamily : ProtocolFamily.{0, 0, 0, 1} where
  Circ := Circuit Out
  Out _ := Out
  Loc C k := (tower C k).L
  tower C k := noisy (tower C k)
  nonempty_real _ _ := ⟨⟨0, fun _ _ => rfl⟩⟩

/-- **The towers of the `[[7, 1, 3]]` code tolerate every rate below `1 / 327645`.** -/
theorem sevenFamily_tolerates {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 327645) :
    (sevenFamily Out).Tolerates p :=
  ProtocolFamily.tolerates_of_levelReduces (c := 327645) (by norm_num) hp0 hp
    (fun I _ C k q hq _ => by
      have h := (levelReduction false (tower C k)).levelReduces_choose (I := I) (t := 1) (A := 810)
        (fun j => (wir (tower C k).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
          fun _ => false) (fun _ => subset_rfl) (fun j => card_exRec_le (tower C k) j _) hq
      rwa [show ((810 : ℕ).choose (1 + 1) : ℝ) = 327645 by norm_num [Nat.choose_two_right]] at h)
    (B := 450) (by norm_num) fun C k => card_ft_le false (tower C k)

variable (Out) in
/-- **The family of the simulations by the Fibonacci scheme** (Gottesman, Definition 14.10): the
circuits are the CSS circuits, and the level `k + 1` is the Fibonacci scheme on `k` levels of the
`[[7, 1, 3]]` code. -/
noncomputable abbrev fibFamily : ProtocolFamily.{0, 0, 0, 1} :=
  ProtocolFamily.ofAccurate (fun C : Circuit Out => noisy C)
    (fun C k => (fibEncode (tower C k)).noisy)
    (fun _ => ⟨⟨0, fun _ _ => rfl⟩⟩)
    (fun _ _ => ⟨⟨0, fun _ _ => rfl⟩⟩)

/-- **The Fibonacci scheme tolerates adversarial local stochastic noise of rate `6.7 × 10⁻⁴`** in
CSS circuits (P. Aliferis and J. Preskill, arXiv:0809.5063), with polylogarithmic overhead and with
no hypothesis on the scheme. -/
theorem fibFamily_tolerates : (fibFamily Out).Tolerates (67 / 100000) := by
  obtain ⟨K, d, h⟩ := sevenFamily_tolerates (Out := Out) (p := 24 / 10 ^ 8) (by norm_num)
    (by norm_num)
  refine ⟨encFactor (pairCirc 13).1 3 * K, d, fun C ε hε => ?_⟩
  obtain ⟨l, hcard, hacc⟩ := h C ε hε
  refine ⟨l + 1, ?_, fun I _ ν hν => ?_⟩
  · change (Fintype.card (fibEncode (tower C l)).L : ℝ) ≤ _
    rw [card_encode, Nat.cast_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hcard.trans_eq ?_) (Nat.cast_nonneg _)
    rw [mul_assoc]
    rfl
  · obtain ⟨ν', h1, h2⟩ := levelReduces_fibEncode (tower C l) I ν hν
    rw [← h1]
    exact hacc I ν' h2

/-- **The threshold of the Fibonacci scheme for CSS circuits is at least `6.7 × 10⁻⁴`** (P. Aliferis
and J. Preskill, arXiv:0809.5063, `0.67 × 10⁻³`), for adversarial local stochastic noise. -/
theorem threshold_ge : 67 / 100000 ≤ (fibFamily Out).threshold :=
  ProtocolFamily.le_threshold (by norm_num) (by norm_num) fibFamily_tolerates

end FibonacciScheme
