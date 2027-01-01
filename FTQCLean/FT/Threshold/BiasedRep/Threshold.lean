/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Rate
import FTQCLean.FT.Threshold.Fibonacci.FixedWires
import FTQCLean.FT.Threshold.Fibonacci.Threshold
import FTQCLean.FT.Threshold.ThresholdEstimates

/-!
# A threshold for CSS circuits under biased noise

Let the physical operations be preparations of `|+⟩`, measurements of `X` and `CPHASE` gates, with
adversarial local stochastic noise of rate `ε` for dephasing faults and `ε'` for the other faults.
The locations of the Fibonacci scheme for a CSS circuit are encoded in the repetition code with
blocks of eleven qubits and eleven repetitions of every parity. For `ε ≤ 2.53 × 10⁻³` and `ε' ≤ 10⁻⁴
ε` the simulated locations have rate at most `6.7 × 10⁻⁴` (`BiasedRep.encRate_five_le`), which the
Fibonacci scheme tolerates. So a CSS circuit is simulated with any accuracy and polylogarithmic
overhead at these rates (`BiasedRep.biasedFamily_toleratesOn`), without any hypothesis on the
scheme. The published value for the bias `10⁴` is `2.50 × 10⁻³`.

A noise on the encoded circuit has two locations for every physical location, one for dephasing
faults and one for other faults (`CSSTower.SelectCircuit.biased`). The class `BiasedRep.biasClass η`
consists of the noises whose rates of the second kind are at most the `η`-th part of the largest
rate.

## Main definitions

* `BiasedRep.schemeFamily`, `BiasedRep.schemeClass`: the family of the simulations by a scheme, and
  noise of bias `η`.
* `BiasedRep.biasedFamily`, `BiasedRep.biasClass`: the scheme above.

## Main statements

* `BiasedRep.exists_reduce_scheme`, `BiasedRep.statDist_scheme_le`: the accuracy of the simulation.
* `BiasedRep.schemeFamily_toleratesOn`: a criterion for a scheme.
* `BiasedRep.biasedFamily_toleratesOn`, `BiasedRep.thresholdOn_ge`: the threshold.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Sections IV and V; D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (draft of 31 March 2026), Section 15.5, which quotes the rates `2.5 × 10⁻³` and
`2.5 × 10⁻⁷`.
-/

open Finset

namespace BiasedRep

open CSSTower (Circuit SelectCircuit noisy tower)
open FibonacciScheme (fibEncode encode encFactor pairCirc Frame Addr)

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The Fibonacci scheme for the circuit `D` in the repetition code** with blocks of eleven qubits
and eleven repetitions of every parity. -/
noncomputable abbrev scheme (D : Circuit Out) : SelectCircuit Out :=
  enc (fibEncode D) 5 5

/-- **Biased noise on the scheme is simulated by noise of rate `24 / 10 ^ 8` on `D`**, if the
dephasing faults have rate at most `2.53 × 10⁻³` and the other faults at most `2.53 × 10⁻⁷`. -/
theorem exists_reduce_scheme (D : Circuit Out) {I : Type} [Fintype I]
    (ν : AdvNoise ((scheme D).biased frame) I) (hν : ∀ y, ν.rate (.inl y) ≤ 253 / 10 ^ 5)
    (hν' : ∀ y, ν.rate (.inr y) ≤ 253 / 10 ^ 9) :
    ∃ ν' : AdvNoise (noisy D) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ 24 / 10 ^ 8 := by
  obtain ⟨ν₁, h1, h2⟩ := exists_reduce_enc (FibonacciScheme.checksBefore_fibEncode D)
    (FibonacciScheme.tapeFree_fibEncode D) (FibonacciScheme.onceUsed_fibEncode D) ν hν hν'
  obtain ⟨ν₂, h3, h4⟩ := FibonacciScheme.levelReduces_fibEncode D I ν₁ fun l =>
    (h2 l).trans encRate_five_le
  exact ⟨ν₂, h3.trans h1, h4⟩

/-- **Accuracy of the scheme**: under biased noise with rates at most `2.53 × 10⁻³` and
`2.53 × 10⁻⁷`, the simulation of a CSS circuit `C` with `T` locations on `l` levels of the
`[[7, 1, 3]]` code is within `T (1 / 327645) (327645 · 24 / 10 ^ 8) ^ (2 ^ l)` of the ideal outcome
distribution of `C`. -/
theorem statDist_scheme_le (C : Circuit Out) (l : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise ((scheme (tower C l)).biased frame) I)
    (hν : ∀ y, ν.rate (.inl y) ≤ 253 / 10 ^ 5) (hν' : ∀ y, ν.rate (.inr y) ≤ 253 / 10 ^ 9) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * (24 / 10 ^ 8)) ^ (2 ^ l)) := by
  obtain ⟨ν', h1, h2⟩ := exists_reduce_scheme (tower C l) ν hν hν'
  rw [← h1]
  exact CSSTower.tower_statDist_le' C (by norm_num) (by norm_num) l ν' h2

/-! ### Families of simulations against biased noise -/

section Family

variable (S : Circuit Out → SelectCircuit Out) (σ : ∀ D, (S D).Q → Bool)

/-- **The family of the simulations by a scheme `S` against biased noise** (Gottesman, Definition
14.10): the circuits are the CSS circuits, and the level `k + 1` is the scheme for the circuit on
`k` levels of the `[[7, 1, 3]]` code, with two kinds of faults at every location, in the frames
`σ`. -/
noncomputable abbrev schemeFamily : ProtocolFamily.{0, 0, 0, 1} :=
  ProtocolFamily.ofAccurate (fun C : Circuit Out => noisy C)
    (fun C k => (S (tower C k)).biased (σ _))
    (fun _ => ⟨⟨0, fun _ _ => rfl⟩⟩)
    (fun _ _ => ⟨⟨0, fun _ => ⟨fun _ => CSSTower.Op.dephasing_zero _ _, fun _ _ => rfl⟩⟩⟩)

/-- **Noise of bias `η`**: the faults that are not dephasing have at most the `η`-th part of every
bound of the rates. -/
def schemeClass (η : ℝ) : (schemeFamily S σ).NoiseClass
  | _, 0, _, _, _ => True
  | _, _ + 1, _, _, ν => ∀ ε, (∀ L, ν.rate L ≤ ε) → ∀ y, ν.rate (.inr y) ≤ ε / η

variable {S σ}

/-- **A scheme that simulates biased noise by noise of rate `24 / 10 ^ 8`** tolerates it, with
polylogarithmic overhead, if it has a constant number of locations for every location. -/
theorem schemeFamily_toleratesOn {ε₀ η : ℝ}
    (hcard : ∃ m : ℕ, ∀ D, Fintype.card ((S D).L ⊕ (S D).L) = m * Fintype.card D.L)
    (hred : ∀ (D : Circuit Out) (I : Type) [Fintype I] (ν : AdvNoise ((S D).biased (σ D)) I),
      (∀ y, ν.rate (.inl y) ≤ ε₀) → (∀ y, ν.rate (.inr y) ≤ ε₀ / η) →
        ∃ ν' : AdvNoise (noisy D) I, ν'.out = ν.out ∧ ∀ l, ν'.rate l ≤ 24 / 10 ^ 8) :
    (schemeFamily S σ).ToleratesOn (schemeClass S σ η) ε₀ := by
  obtain ⟨m, hm⟩ := hcard
  obtain ⟨K, d, h⟩ := FibonacciScheme.sevenFamily_tolerates (Out := Out) (p := 24 / 10 ^ 8)
    (by norm_num) (by norm_num)
  refine ⟨m * K, d, fun C ε hε => ?_⟩
  obtain ⟨l, hcard, hacc⟩ := h C ε hε
  refine ⟨l + 1, ?_, fun I _ ν hb hν => ?_⟩
  · change (Fintype.card ((S (tower C l)).L ⊕ (S (tower C l)).L) : ℝ) ≤ _
    rw [hm, Nat.cast_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hcard.trans_eq ?_) (Nat.cast_nonneg _)
    rw [mul_assoc]
    rfl
  · obtain ⟨ν', h1, h2⟩ := hred (tower C l) I ν (fun y => hν (.inl y)) (hb _ hν)
    rw [← h1]
    exact hacc I ν' h2

end Family

/-! ### The threshold -/

variable (Out) in
/-- **The family of the simulations by the Fibonacci scheme in the repetition code** against biased
noise (`BiasedRep.schemeFamily`). -/
noncomputable abbrev biasedFamily : ProtocolFamily.{0, 0, 0, 1} :=
  schemeFamily (Out := Out) scheme fun _ => frame

variable (Out) in
/-- **Noise of bias `η`** on the scheme (`BiasedRep.schemeClass`). -/
abbrev biasClass (η : ℝ) : (biasedFamily Out).NoiseClass := schemeClass scheme (fun _ => frame) η

omit [Fintype Out] [DecidableEq Out] in
/-- The number of locations of the scheme, with two kinds of faults. -/
theorem card_enc_encode (D : Circuit Out) {j : ℕ} (B : SelectCircuit (Bool × Frame j))
    (out : Bool × Addr j → B.Q) (M t u : ℕ) :
    Fintype.card ((enc (encode D B out M) t u).L ⊕ (enc (encode D B out M) t u).L) =
      2 * Fintype.card (Lab t u) * encFactor B M * Fintype.card D.L := by
  rw [Fintype.card_sum]
  change Fintype.card ((encode D B out M).L × Lab t u) +
    Fintype.card ((encode D B out M).L × Lab t u) = _
  rw [Fintype.card_prod, FibonacciScheme.card_encode]
  ring

omit [Fintype Out] [DecidableEq Out] in
/-- **The overhead of the scheme**: a constant number of locations for every location. -/
theorem exists_card_scheme : ∃ m : ℕ, ∀ D : Circuit Out,
    Fintype.card ((scheme D).L ⊕ (scheme D).L) = m * Fintype.card D.L :=
  ⟨_, fun D => card_enc_encode D _ _ 3 5 5⟩

/-- **CSS circuits are simulated under noise of bias `10⁴` and rate `2.53 × 10⁻³`** with
polylogarithmic overhead (P. Aliferis and J. Preskill, arXiv:0710.1301, `2.50 × 10⁻³`). -/
theorem biasedFamily_toleratesOn :
    (biasedFamily Out).ToleratesOn (biasClass Out (10 ^ 4)) (253 / 10 ^ 5) :=
  schemeFamily_toleratesOn exists_card_scheme fun D _ _ ν h h' =>
    exists_reduce_scheme D ν h fun y => (h' y).trans (by norm_num)

/-- **The threshold for CSS circuits under noise of bias `10⁴` is at least `2.53 × 10⁻³`**, so at
least the published `2.50 × 10⁻³`. -/
theorem thresholdOn_ge :
    253 / 10 ^ 5 ≤ (biasedFamily Out).thresholdOn (biasClass Out (10 ^ 4)) :=
  le_csSup ⟨1, fun _ h => h.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, biasedFamily_toleratesOn⟩

end BiasedRep
