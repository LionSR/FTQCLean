/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LeakageThreshold

/-!
# Solution: a memory threshold for the toric extraction circuit with leakage

Aliferis and Terhal, *Fault-tolerant quantum computation for local leakage faults*,
quant-ph/0511065, Section 4, prove a threshold with leakage for concatenated codes only, and
Fowler, arXiv:1308.6642, Section I, notes that the threshold proofs for topological codes assume
that leakage does not occur. The statements below give a memory threshold with leakage for the
toric code, measured by the library's syndrome-extraction circuit over `T` rounds on an `L × L`
torus.

The model (`FTQCLean.FT.Counting.LeakageThresholdDefs`):

* A mechanism of `Toric.Extraction.Leakage.Mech L T` is an ordinary fault at one hardware
  location (`Sum.inl`) or a leakage event `(w, t)` of the wire `w` in round `t` (`Sum.inr`). Its
  footprint `Leakage.footprint ℓ` is that location, or every location that acts on `w` in the
  rounds `t, …, t + ℓ - 1`; `ℓ` is the leakage lifetime, the number of rounds until a
  leakage-reduction unit returns the qubit to the computational space.
* **The Pauli-mixture leakage assumption.** A history `A` (a `FaultAssignment`: a Pauli or
  readout label, or none, at every location) is explained by the set `M` of mechanisms
  (`Mechanism.Explains`) when every occupied location of `A` lies in the footprint of a
  mechanism of `M`. The labels on the footprint are arbitrary, adversarial, and may depend on the
  whole random history. So a leaked qubit is modelled as acting on its neighbours by an arbitrary
  mixture of Pauli faults (as after Pauli twirling); coherent non-Pauli action is not covered.
* The random set of mechanisms is local stochastic (`IsLocalStochastic`, from
  `FTQCLean.FT.Noise.LocalStochastic`): it contains a given set `S` with probability at most
  `∏_{x ∈ S} rate p pL x`, with rate `p` for ordinary faults and `pL` for leakage events.
* The decoder `Mechanism.estimate` knows the footprints and returns, for the observed syndrome
  record, an explained history with the fewest mechanisms (exhaustive search).
  `Mechanism.failureMass` is the probability that the final data differs from the estimate by a
  logical operator (`CircuitLogicalFailure`).
* `Leakage.degreeBound ℓ = 7 ℓ * 115201 * (2 ℓ + 1)`.

The circuit model (`records`, `assignedRounds`, `CircuitLogicalFailure`, `emptyAssignment`) is
imported from older library modules through `FTQCLean.FT.Counting.ToricCircuitThreshold`, which
also holds the proof of the threshold without leakage. Each statement is copied from
`Challenge.lean` and proved by the theorem of the library in
`FTQCLean.FT.Counting.LeakageThreshold`.
-/

open Filter Toric.Extraction

namespace FTQCComparator

/-- **Memory threshold with leakage, finite size.** For leakage lifetime `ℓ ≥ 1`, histories
`A ω` explained by mechanisms `M ω` whose law is local stochastic with rates `p` (ordinary faults)
and `pL` (leakage events), and `2 e Δℓ √(max p pL) < 1`, the minimum-mechanism decoder fails
with probability at most
`|Mech| / (e Δℓ) * (2 e Δℓ √(max p pL)) ^ ⌈L / 7ℓ⌉ / (1 - 2 e Δℓ √(max p pL))`.
Pauli-mixture leakage assumption: a leaked wire puts arbitrary, adversarially correlated Pauli and
readout labels on its footprint (`hexp`); coherent non-Pauli action of a leaked qubit is not
covered. -/
theorem leakage_failureMass_le {L T : ℕ} (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Ω : Type*} [Fintype Ω] (A : Ω → FaultAssignment L T) (M : Ω → Finset (Leakage.Mech L T))
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (hexp : ∀ ω, Mechanism.Explains (Leakage.footprint ℓ) (A ω) (M ω))
    {p pL : ℝ} (noise : IsLocalStochastic (Mechanism.mechanismLaw M w) (Leakage.rate p pL))
    (hr : 2 * Real.exp 1 * Leakage.degreeBound ℓ * Real.sqrt (max p pL) < 1) :
    Mechanism.failureMass hL (Leakage.footprint ℓ) A w ≤
      (Fintype.card (Leakage.Mech L T) : ℝ) / (Real.exp 1 * Leakage.degreeBound ℓ) *
      (2 * Real.exp 1 * Leakage.degreeBound ℓ * Real.sqrt (max p pL)) ^
        ((L + 7 * ℓ - 1) / (7 * ℓ)) /
      (1 - 2 * Real.exp 1 * Leakage.degreeBound ℓ * Real.sqrt (max p pL)) :=
  Leakage.failureMass_le hL hℓ A M w hw hexp noise hr

/-- **Threshold with leakage.** For a fixed lifetime `ℓ ≥ 1`, a number of rounds `T n` at most
polynomial in the side length `n + 2`, and rates with `max p pL < (2 e Δℓ) ^ (-2)`, the
minimum-mechanism decoder fails with probability tending to zero as the side length grows. The
sample space and the law of the labels may vary with the size. Pauli-mixture leakage assumption:
a leaked wire puts arbitrary, adversarially correlated Pauli and readout labels on its footprint
(`hexp`); coherent non-Pauli action of a leaked qubit is not covered. -/
theorem leakage_failureMass_tendsto_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {T : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ n, Fintype (Ω n)] (A : ∀ n, Ω n → FaultAssignment (n + 2) (T n))
    (M : ∀ n, Ω n → Finset (Leakage.Mech (n + 2) (T n))) (w : ∀ n, Ω n → ℝ)
    (hw : ∀ n ω, 0 ≤ w n ω)
    (hexp : ∀ n ω, Mechanism.Explains (Leakage.footprint ℓ) (A n ω) (M n ω)) {p pL : ℝ}
    (hp : 0 ≤ p)
    (noise : ∀ n, IsLocalStochastic (Mechanism.mechanismLaw (M n) (w n)) (Leakage.rate p pL))
    (small : max p pL < ((2 * Real.exp 1 * Leakage.degreeBound ℓ) ^ 2)⁻¹) {c : ℝ} {d : ℕ}
    (time : ∀ n, (T n : ℝ) ≤ c * ((n + 2 : ℕ) : ℝ) ^ d) :
    Tendsto (fun n => Mechanism.failureMass (L := n + 2) (by omega) (Leakage.footprint ℓ)
      (A n) (w n)) atTop (nhds 0) :=
  Leakage.failureMass_tendsto_zero hℓ A M w hw hexp hp noise small time

/-- **Effective distance with leakage.** A history explained by ordinary faults and leakage
events of lifetime `ℓ ≥ 1`, with the syndrome record of the empty history and differing from it
by a logical operator, uses at least `L / (7 ℓ)` mechanisms: `L ≤ 7 ℓ |M|`. -/
theorem leakage_le_mul_card_of_logical {L T : ℕ} (hL : 2 ≤ L) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (F : FaultAssignment L T) (M : Finset (Leakage.Mech L T))
    (hF : Mechanism.Explains (Leakage.footprint ℓ) F M)
    (silent : records hL (assignedRounds F) 1 = records hL (assignedRounds (emptyAssignment L T)) 1)
    (fail : CircuitLogicalFailure hL F (emptyAssignment L T)) : L ≤ 7 * ℓ * M.card :=
  Leakage.le_mul_card_of_logical hL hℓ F M hF silent fail

end FTQCComparator
