/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MeasurementFree.FanIn

/-!
# The tower with two rates behind the level reduction with bounded fan-in

Gottesman, Section 15.3.1 (p. 286-289). The level reduction `MFU.FanInReduction` of the
measurement-free tower with gates of bounded fan-in is a composition of one-level reductions in
which the locations are of two kinds, as in Section 13.3: an ordinary location of rate `q` is
simulated with rate `c q ^ 2`, and a location at which a raw magic state is injected keeps a
rate of first order, `w + b q`.

This file states the iteration over the levels for arbitrary noisy circuits, and reduces
`FanInReduction` to the data of the levels (`MFU.FanInLevels`): the circuits of the levels, a
noise class on each of them that contains the Pauli noise of the top level, the one-level
reductions, and the comparison of the lowest level with the composite with measurements.

## Main statements

* `MFU.TwoRateReduces`: a one-level reduction with two rates.
* `MFU.exists_advNoise_zero_of_twoRateReduces`: `n` levels; the rates at the level `0` are
  `(1 + 2 b) p` on the injection locations and `c⁻¹ (c p) ^ 2 ^ n` elsewhere.
* `MFU.FanInLevels`, `MFU.fanInReduction_of_levels`: the level reduction from the levels.
-/

open Finset

namespace MFU

open CSSTower HTower STower ATower MTower MInj DistillTower

section TwoRate

variable {Out : Type} [Fintype Out]

/-- **A one-level reduction with two rates** (Gottesman, Sections 10.2 and 13.3): noise on `N₁`
of rate `q`, `c q ≤ 1 / 2`, outside `W₁` and `w` on `W₁` has the outcome distribution of a noise
on `N₀` of rate `c q ^ 2` outside `W₀` and `w + b q` on `W₀`. The hidden variable may change. -/
def TwoRateReduces {L₁ L₀ : Type} [DecidableEq L₁] [DecidableEq L₀] (N₁ : NoisyCircuit L₁ Out)
    (N₀ : NoisyCircuit L₀ Out) (W₁ : Finset L₁) (W₀ : Finset L₀) (c b : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (ν : AdvNoise N₁ I) {q w : ℝ}, 0 ≤ q → c * q ≤ 1 / 2 → 0 ≤ w →
    (∀ l, l ∉ W₁ → ν.rate l ≤ q) → (∀ l, l ∈ W₁ → ν.rate l ≤ w) →
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise N₀ I'), ν₀.out = ν.out ∧
      (∀ l, l ∉ W₀ → ν₀.rate l ≤ c * q ^ 2) ∧ ∀ l, l ∈ W₀ → ν₀.rate l ≤ w + b * q

/-- The rates of the ordinary locations of all levels add up to at most twice the first:
`∑ j < n, x ^ 2 ^ j ≤ 2 x` for `0 ≤ x ≤ 1 / 2`. -/
theorem sum_pow_two_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ 2 ^ j ≤ 2 * x := by
  -- SKEL unit=g15.mfu_fanin_tower size=S route=x ^ 2 ^ j ≤ x (1/2) ^ j, geometric sum
  sorry

/-- **The tower with two rates**: if every level below `n` has a one-level reduction with two
rates, noise of rate `p`, `c p ≤ 1 / 2`, on the level `n` has the outcome distribution of a
noise on the level `0` of rate `(1 + 2 b) p` on `W 0` and `c⁻¹ (c p) ^ 2 ^ n` elsewhere. -/
theorem exists_advNoise_zero_of_twoRateReduces {L : ℕ → Type} [∀ k, DecidableEq (L k)]
    (N : ∀ k, NoisyCircuit (L k) Out) (W : ∀ k, Finset (L k)) {c b : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) (n : ℕ)
    (H : ∀ k, k < n → TwoRateReduces (N (k + 1)) (N k) (W (k + 1)) (W k) c b)
    {I : Type} [Fintype I] (ν : AdvNoise (N n) I) {p : ℝ} (hp0 : 0 ≤ p) (hp : c * p ≤ 1 / 2)
    (hν : ∀ l, ν.rate l ≤ p) :
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (N 0) I'), ν₀.out = ν.out ∧
      ∀ l, ν₀.rate l ≤ if l ∈ W 0 then (1 + 2 * b) * p else c⁻¹ * (c * p) ^ 2 ^ n := by
  -- SKEL unit=g15.mfu_fanin_tower size=M route=induction on n with q, w general; sum_pow_two_pow_le
  sorry

end TwoRate

section Levels

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]

/-- **The levels of the measurement-free tower with bounded fan-in** over the composite of the
consumer `A` and the factories `F` (Gottesman, Section 15.3.1): the circuits `C k` of the levels
`k ≤ n`, a noise class `N k` on each with its injection locations `W k`, such that
* the top circuit has distinct labels and at most two control qubits per gate, and its Pauli
  noise on all qubits of the gates is noise of the class `N n` with the same rates;
* every level below `n` has a one-level reduction with two rates;
* noise of the class `N 0` is noise on the completed composite with measurements (`level0`),
  with the same rate on the input waits and `m` times the rate elsewhere (`m` bounds the number
  of gates of `C 0` that replace one location of the composite). -/
structure FanInLevels (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (n : ℕ) (c b : ℝ)
    (m : ℕ) where
  /-- The circuits of the levels. -/
  C : ℕ → Circuit Out
  /-- The labels of the top circuit are distinct. -/
  nodup : (C n).Nodup
  /-- Every gate of the top circuit has at most two control qubits. -/
  fanIn : (C n).FanIn 2
  /-- The noise classes of the levels. -/
  N : ∀ k, NoisyCircuit (C k).L Out
  /-- The injection locations of the levels. -/
  W : ∀ k, Finset (C k).L
  /-- Pauli noise on the top circuit is noise of the class of the top level. -/
  top : ∀ {I : Type} [Fintype I] (ν : AdvNoise ((C n).noisy true) I),
    ∃ (I' : Type) (_ : Fintype I') (ν' : AdvNoise (N n) I'), ν'.out = ν.out ∧
      ∀ p : ℝ, (∀ l, ν.rate l ≤ p) → ∀ l, ν'.rate l ≤ p
  /-- The one-level reductions. -/
  step : ∀ k, k < n → TwoRateReduces (N (k + 1)) (N k) (W (k + 1)) (W k) c b
  /-- Noise of the class of the level `0` is noise on the completed composite. -/
  bottom : ∀ {I : Type} [Fintype I] (ν : AdvNoise (N 0) I),
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (level0 A M F) I'), ν₀.out = ν.out ∧
      ∀ q w : ℝ, (∀ l, l ∉ W 0 → ν.rate l ≤ q) → (∀ l, l ∈ W 0 → ν.rate l ≤ w) →
        ∀ l, ν₀.rate l ≤ if l ∈ inWaits A M F then w else m * q

/-- **The level reduction from the levels**: if for every consumer and factory the levels exist
for all `n`, with constants `c`, `b` and a bound `m` that does not depend on `n`, the tower has
the level reduction `FanInReduction c (1 + 2 b)`. The circuit for `k` levels of accuracy is the
top circuit of `n = k + m` levels. -/
theorem fanInReduction_of_levels {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (H : ∀ (Out Rm : Type) [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac),
      ∃ m : ℕ, ∀ n : ℕ, Nonempty (FanInLevels A M F n c b m)) :
    FanInReduction c (1 + 2 * b) := by
  -- SKEL unit=g15.mfu_fanin_tower size=M route=n = k + m; top, tower with two rates, bottom
  sorry

end Levels

end MFU
