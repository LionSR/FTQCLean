/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.TwirledHamiltonian
import FTQCLean.FT.Assumptions.PhaseCodeThreshold
import FTQCLean.FT.Tower.PhaseThreshold
import FTQCLean.FT.Tower.AGP.Threshold

/-!
# Thresholds for Pauli-twirled non-Markovian noise: amplitude `η` against rate `η²`

`FTQCLean.FT.Assumptions.TwirledHamiltonian` shows that ideal Pauli twirls at the boundaries of
the time steps turn a joint system–bath evolution whose fault-path expansion is local with
amplitudes `ε_κ` (`IsLocalExpansion`, `IsLocallyBounded`) into adversarial local stochastic
Pauli noise of rates `ε_κ ^ 2` (`TwirledHamiltonian.advNoise`). This file plugs that noise into
the threshold theorems of the library.

## Main statements

* `TwirledHamiltonian.steane_statDist_le`: the Steane Clifford tower (`STower.towerS`, Born rule,
  `p_th = 1 / 327645`) under twirled noise of amplitude `ε_κ` with `ε_κ ^ 2 ≤ p ≤ p_th`.
* `TwirledHamiltonian.steane_statDist_le_of_amp`: the same with `|ε_κ| ≤ η ≤ 1 / 573`.
* `TwirledHamiltonian.agp_statDist_le`, `TwirledHamiltonian.agp_statDist_le_of_amp`: the tower
  of Aliferis, Gottesman and Preskill for CSS circuits (`p_th = 1 / 38923`), amplitudes
  `|ε_κ| ≤ η ≤ 1 / 198`.
* `TwirledHamiltonian.phaseCode_sum_isBad_le`,
  `TwirledHamiltonian.phaseCode_sum_isBad_lt_of_inDerivedRegion`: biased twirled noise (phase
  amplitude `a_Z`, other amplitude `a_X`) in the phase-code protocol of Gottesman's Section
  15.7.2: an extended rectangle with `A` locations tolerating `t` phase faults is bad with
  probability at most `C(A, t + 1) a_Z ^ (2 (t + 1)) + A a_X ^ 2`.
* `TwirledHamiltonian.amp_threshold_gain`: `1 / 573` exceeds `18000` times the amplitude
  threshold `1 / 10484640` of the coherent Steane tower
  (`CoherentCliffordFrames.exists_level_statDist_le_of_gramDecodes`).

## What these theorems assume

The outcome distribution of the twirled physical run is *not* derived here from the Born rule of
the system–bath evolution. The theorems bound the mixture `∑_σ w(σ) · law(fault σ)` of the
outcome distributions of the circuit with the Pauli fault `fault σ` attached to the Pauli path
`σ`, weighted by the path weights `w = pathWeight` of the twirled run. That the twirled run has
this outcome distribution (Pauli-frame tracking of the twirls, whose average is the sum over
paths, `TwirledHamiltonian.sum_twirl_sandwich`) is proved for one step in the parent file and
for the whole run only on paper (`docs/new-results/twirled-hamiltonian.tex`). The faults of
`fault σ` must lie in the fault set of `σ` (`hfault`); the tests `T κ` say what a fault at `κ` is.

Source: the threshold theorems are Gottesman, *Surviving as a Quantum Computer in a Classical
World* (draft of 2026), Theorem 14.7 and Section 15.7.2, and Aliferis, Gottesman and Preskill,
quant-ph/0504218, Theorem 3; the squaring of the amplitude is
`TwirledHamiltonian.sum_pathWeight_le` (new; see the module docstring of the parent file).
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace TwirledHamiltonian

variable {V n B : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Nonempty n]
  [Fintype B] [DecidableEq B] (F : HermitianErrorBasis V n)

/-- Squared amplitudes below `p`: `|ε| ≤ η` gives `ε ^ 2 ≤ η ^ 2`. -/
theorem sq_le_of_abs_le {e η : ℝ} (h : |e| ≤ η) : e ^ 2 ≤ η ^ 2 :=
  sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)

/-! ### The Steane Clifford tower -/

section Steane

open STower CSSTower HTower

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold of the Steane Clifford tower under twirled non-Markovian noise.** Let `C` be a
Clifford circuit as in `STower.towerS_born_statDist_le` (Gottesman, Theorem 14.7) and `l` a level.
Run the level-`l` circuit with a joint system–bath evolution in `D` steps whose fault-path
expansions `W i` are local (`IsLocalExpansion`) with amplitudes `ε` (`IsLocallyBounded`),
isometric steps (`hU`) and a unit bath state `ψ`, with ideal Pauli twirls at the step boundaries;
attach to each Pauli path `σ` a Pauli fault `fault σ` of the circuit confined to the fault set of
`σ`. If `ε_κ ^ 2 ≤ p ≤ p_th = 1 / 327645` for every location, the mixture of the Born-rule
outcome distributions of the faulty circuits, weighted by the path weights, is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome distribution of `C`, for `T` locations.

The amplitude enters squared: the coherent tower needs amplitudes below `1 / 10484640`, this one
`√p_th ≈ 1 / 572.4`. That the twirled run has this outcome distribution is not proved here (see
the module docstring). -/
theorem steane_statDist_le (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (l : ℕ)
    (T : (towerS C l).L → Finset V) {D : ℕ} (step : (towerS C l).L → Fin D)
    (W : Fin D → Finset (towerS C l).L → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (towerS C l).L → Fault)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (towerS C l).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : sumSq ψ = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (hεp : ∀ κ, ε κ ^ 2 ≤ p) :
    statDist (fun x => ∑ σ, pathWeight F W ψ σ * (towerS C l).bornLaw (fault σ) x)
        (C.bornLaw 0) ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  towerS_born_statDist_le C hC hp0 hp l
    (advNoise F T step W ψ (snoisy (towerS C l))
      (fun σ => ⟨fault σ, fun L hL => by_contra fun h => hL (hfault σ L h)⟩) hloc hε hU hψ) hεp

/-- `steane_statDist_le` with an amplitude threshold: `|ε_κ| ≤ η ≤ 1 / 573`, since
`573 ^ 2 = 328329 > 327645`. -/
theorem steane_statDist_le_of_amp (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (l : ℕ)
    (T : (towerS C l).L → Finset V) {D : ℕ} (step : (towerS C l).L → Fin D)
    (W : Fin D → Finset (towerS C l).L → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (towerS C l).L → Fault)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (towerS C l).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : sumSq ψ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 573) (hεη : ∀ κ, |ε κ| ≤ η) :
    statDist (fun x => ∑ σ, pathWeight F W ψ σ * (towerS C l).bornLaw (fault σ) x)
        (C.bornLaw 0) ≤
      Fintype.card C.L * (towerThreshold * (η ^ 2 / towerThreshold) ^ (2 ^ l)) := by
  have hp : η ^ 2 ≤ towerThreshold := by
    rw [towerThreshold_eq]
    calc η ^ 2 ≤ (1 / 573) ^ 2 := pow_le_pow_left₀ hη0 hη 2
      _ ≤ 1 / 327645 := by norm_num
  exact steane_statDist_le F C hC l T step W ψ fault hfault hloc hε hU hψ (sq_nonneg η) hp
    fun κ => sq_le_of_abs_le (hεη κ)

end Steane

/-! ### The tower of Aliferis, Gottesman and Preskill -/

section AGPSec

open CSSTower AGP

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The threshold of the tower of Aliferis, Gottesman and Preskill under twirled non-Markovian
noise** (`AGP.statDist_le`, quant-ph/0504218 Theorem 3 with `1 / 38923`). For a CSS circuit `C`
with destructive measurements, a level `k`, a twirled run of the level-`k` circuit as in
`steane_statDist_le` and amplitudes with `ε_κ ^ 2 ≤ p ≤ 1 / 38923`, the mixture of the outcome
distributions of the circuits with the Pauli faults `fault σ`, weighted by the path weights, is
within `T (38923 p) ^ (2 ^ k) / 38923` of the ideal one. That the twirled run has this outcome
distribution is not proved here (see the module docstring). -/
theorem agp_statDist_le (C : CSSTower.Circuit Out) (hC : Reset ∅ C.prog) (k : ℕ)
    (T : (tower (ofCircuit C) k).L → Finset V) {D : ℕ} (step : (tower (ofCircuit C) k).L → Fin D)
    (W : Fin D → Finset (tower (ofCircuit C) k).L → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (tower (ofCircuit C) k).L → Fault)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (tower (ofCircuit C) k).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : sumSq ψ = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 38923) (hεp : ∀ κ, ε κ ^ 2 ≤ p) :
    statDist
        (fun x => ∑ σ, pathWeight F W ψ σ * lawOf ((tower (ofCircuit C) k).outcome (fault σ)) x)
        (noisy C).ideal ≤
      Fintype.card C.L * ((38923 * p) ^ (2 ^ k) / 38923) :=
  AGP.statDist_le C hC hp0 hp k
    (advNoise F T step W ψ (noisyA (tower (ofCircuit C) k))
      (fun σ => ⟨fault σ, fun L hL => by_contra fun h => hL (hfault σ L h)⟩) hloc hε hU hψ) hεp

/-- `agp_statDist_le` with an amplitude threshold: `|ε_κ| ≤ η ≤ 1 / 198`, since
`198 ^ 2 = 39204 > 38923`. -/
theorem agp_statDist_le_of_amp (C : CSSTower.Circuit Out) (hC : Reset ∅ C.prog) (k : ℕ)
    (T : (tower (ofCircuit C) k).L → Finset V) {D : ℕ} (step : (tower (ofCircuit C) k).L → Fin D)
    (W : Fin D → Finset (tower (ofCircuit C) k).L → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (fault : (Fin D → V) → (tower (ofCircuit C) k).L → Fault)
    (hfault : ∀ σ L, fault σ L ≠ 0 → L ∈ faultSet F T step σ)
    (hloc : IsLocalExpansion F T step W) {ε : (tower (ofCircuit C) k).L → ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) ε) (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1)
    (hψ : sumSq ψ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 198) (hεη : ∀ κ, |ε κ| ≤ η) :
    statDist
        (fun x => ∑ σ, pathWeight F W ψ σ * lawOf ((tower (ofCircuit C) k).outcome (fault σ)) x)
        (noisy C).ideal ≤
      Fintype.card C.L * ((38923 * η ^ 2) ^ (2 ^ k) / 38923) := by
  have hp : η ^ 2 ≤ 1 / 38923 :=
    calc η ^ 2 ≤ (1 / 198) ^ 2 := pow_le_pow_left₀ hη0 hη 2
      _ ≤ 1 / 38923 := by norm_num
  exact agp_statDist_le F C hC k T step W ψ fault hfault hloc hε hU hψ (sq_nonneg η) hp
    fun κ => sq_le_of_abs_le (hεη κ)

end AGPSec

/-! ### Biased twirled noise and the phase code -/

section Biased

open PhaseCodeThreshold

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Amplitudes of two kinds: `a_Z` for the phase-fault locations `inl l`, `a_X` for the
other-fault locations `inr l`. Their squares are the rates `biasedRate (a_Z ^ 2) (a_X ^ 2)`. -/
def biasedAmp (aZ aX : ℝ) : L ⊕ L → ℝ := Sum.elim (fun _ => aZ) fun _ => aX

omit [Fintype L] [DecidableEq L] in
theorem biasedAmp_sq (aZ aX : ℝ) :
    (fun κ => biasedAmp (L := L) aZ aX κ ^ 2) = biasedRate (aZ ^ 2) (aX ^ 2) := by
  funext κ
  cases κ <;> rfl

open scoped Classical in
/-- **Biased twirled noise in the phase-code protocol** (Gottesman, Section 15.7.2, with
`PhaseCodeThreshold.sum_isBad_le`). The fault locations of an extended rectangle with locations
`L` are of two kinds, `inl l` (a phase fault at `l`) and `inr l` (any other fault at `l`), with
their tests `T`: for the intended reading `T (inl l)` are the `X`-type Paulis on the qubits of
`l`, which detect a `Z` or `Y` component, and `T (inr l)` the `Z`-type Paulis, which detect an
`X` or `Y` component. If the twirled run has a local fault-path expansion with amplitude `a_Z` at
the phase locations and `a_X` at the others, and the extended rectangle tolerates `t` phase
faults, then the twirled path weights put probability at most
`C(A, t + 1) a_Z ^ (2 (t + 1)) + A a_X ^ 2` on bad fault sets, `A` the number of locations.
A `Y` fault counts as both kinds, so in a Hamiltonian model `a_Z` is the sum of the amplitudes of
the `Z` and the `X`/`Y` couplings and `a_X` that of the `X`/`Y` couplings alone (bias-preserving
interaction picture; see `docs/new-results/twirled-hamiltonian.tex`). -/
theorem phaseCode_sum_isBad_le (T : L ⊕ L → Finset V) {D : ℕ} (step : L ⊕ L → Fin D)
    (W : Fin D → Finset (L ⊕ L) → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ)
    (hloc : IsLocalExpansion F T step W) {aZ aX : ℝ}
    (hε : ∀ i, IsLocallyBounded (W i) (biasedAmp aZ aX))
    (hU : ∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) (hψ : sumSq ψ = 1)
    {Good : (L → Pat) → Prop} {t : ℕ} (hG : ∀ ρ, count ρ ≤ t → Good ρ) :
    ∑ Φ with IsBad Good Φ, faultLaw F T step W ψ Φ ≤
      ((Fintype.card L).choose (t + 1) : ℝ) * (aZ ^ 2) ^ (t + 1) +
        Fintype.card L * aX ^ 2 := by
  have hw := isLocalStochastic_faultLaw F T step W ψ hloc hε hU hψ
  rw [biasedAmp_sq] at hw
  exact sum_isBad_le hw (sq_nonneg aZ) (sq_nonneg aX) hG

open scoped Classical in
/-- **Biased twirled noise below the derived threshold surface** (`PhaseCodeThreshold`,
`sum_isBad_lt_of_inDerivedRegion`): if the squared amplitudes `(a_Z ^ 2, a_X ^ 2)` lie in the
derived region for an outer threshold `p_T`, there is a length `2 t + 1` of the phase code such
that every extended rectangle of the protocol is bad with probability below `p_T` under every
twirled run with a local fault-path expansion of amplitudes `a_Z`, `a_X`. -/
theorem phaseCode_sum_isBad_lt_of_inDerivedRegion {bp : Bool} {pT aZ aX : ℝ}
    (h : InDerivedRegion bp pT (aZ ^ 2) (aX ^ 2)) :
    ∃ t, ∀ E ∈ ExRec.gateSet bp t, E.IsFT t ∧
      ∀ (T : E.Loc ⊕ E.Loc → Finset V) {D : ℕ} (step : E.Loc ⊕ E.Loc → Fin D)
        (W : Fin D → Finset (E.Loc ⊕ E.Loc) → Matrix (n × B) (n × B) ℂ) (ψ : B → ℂ),
        IsLocalExpansion F T step W → (∀ i, IsLocallyBounded (W i) (biasedAmp aZ aX)) →
        (∀ i, (∑ Ω, W i Ω)ᴴ * (∑ Ω, W i Ω) = 1) → sumSq ψ = 1 →
        ∑ Φ with IsBad E.Good Φ, faultLaw F T step W ψ Φ < pT := by
  obtain ⟨t, ht⟩ := sum_isBad_lt_of_inDerivedRegion h (sq_nonneg aZ) (sq_nonneg aX)
  refine ⟨t, fun E hE => ⟨(ht E hE).1, fun T D step W ψ hloc hε hU hψ => ?_⟩⟩
  have hw := isLocalStochastic_faultLaw F T step W ψ hloc hε hU hψ
  rw [biasedAmp_sq] at hw
  exact (ht E hE).2 _ hw

end Biased

/-- **The gain in the amplitude threshold.** The twirled Steane tower tolerates amplitudes up to
`1 / 573` (`steane_statDist_le_of_amp`), more than `18000` times the amplitude `1 / 10484640` of
the coherent Steane tower (`CoherentCliffordFrames.exists_level_statDist_le_of_gramDecodes`). -/
theorem amp_threshold_gain : (18000 : ℝ) * (1 / 10484640) < 1 / 573 := by norm_num

end TwirledHamiltonian
