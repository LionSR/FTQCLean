/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianFamily
import FTQCLean.FT.Generic.CoherentNoise.Threshold

/-!
# The threshold theorem for Hamiltonian noise, for any fault-tolerant protocol

Gottesman, Section 15.8.3, Theorem 15.5: below a threshold on the strength `η` of the coupling, a
computer with noise described by a Hamiltonian `H_S + H_B + H_SB` performs any quantum computation
with an outcome distribution as close to the ideal one as desired. This file proves it for the
simulations by any kit of gadgets that is fault tolerant for a code correcting `t ≥ 1` errors
(`HilbertMB.Kit.IsFT`), at every level of concatenation, for a bath on any Hilbert space in any
state, pure or mixed. The Hamiltonian model gives a locally bounded family of fault-path operators
with the rate `m η` (Lemma 15.6, `Kit.ACircuit.HamModel.isSpanFamily_fam`), and one decoder per
level of concatenation reduces it to the ideal circuit (Lemma 15.7,
`Kit.exists_level_statDist_mixed`).

## Main statements

* `Kit.exists_level_statDist_of_hamModel`: **the threshold theorem for Hamiltonian noise**, for any
  kit and any mixed state of the bath.
* `Kit.exists_level_statDist_of_hamModel_pure`: the same from a normalized vector of the bath.
* `Kit.exists_level_statDist_unitary_of_hamModel`: the same for circuits of unitary gates.
* `SteaneKit.steane_exists_level_statDist_of_hamModel`: the threshold `m η < 1 / 16305440` for the
  Steane kit.

**Scope restriction (circuits with one noiseless run):** as in `Kit.exists_level_statDist`, the
computation has one noiseless record up to hidden outcomes (`Kit.ACircuit.IsPure`), as a circuit of
unitary gates with a terminal measurement; the scope of the Hamiltonian model is stated at
`Kit.ACircuit.HamModel`. Theorem 15.5 for circuits of instruments chosen by the records, with
intermediate measurements, is `StabKit.threshold_hamiltonian_instrument`
(`FTQCLean.FT.Generic.Stabilizer.AdaptInstr`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309), Lemmas 15.6 and 15.7.
-/

open Finset

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel NonMarkovianModel

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb] {K : Kit A A W Sc Rb}
  [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

/-- **The distance from the ideal outcome distribution at the level `k` for Hamiltonian noise**
(Gottesman, Theorem 15.5, eqs. (15.97)-(15.104)): for a Hamiltonian model of the level-`k`
simulation by a fault-tolerant kit with coupling terms of norm at most `η`, at most `m` of them at
each location, and `m η ≤ p_T`, the statistical distance is at most `e (2 + 3 e)`,
`e = (1 + p_k) ^ T - 1`, where `p_k = p_th (m η / p_th) ^ ((t + 1) ^ k)` and `T` is the number of
locations of the circuit. -/
theorem statDist_tower_le_of_hamModel (hK : K.IsFT t) (ht : 1 ≤ t) {s : KSpec A Out}
    (hs : s.circ.IsPure) {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℕ} (Mh : (K.lev s k).circ.HamModel H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) (hle : m * η ≤ K.cohThreshold t) {h₀ : H}
    (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR (Mh.evolution (Mh.initI h₀))) s.circ.cm.ideal ≤
      ((1 + towerRate (truncConst (K.recSize t) t) t (m * η) k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (truncConst (K.recSize t) t) t (m * η) k) ^ (s.n + 2) - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  rw [← Mh.sum_fam_apply]
  exact statDist_tower_le hK ht hs (by positivity) hle (Mh.isSpanFamily_fam hη hm) h1.le
    ((Mh.norm_sum_fam_apply h₀).trans h1)

/-- **The threshold theorem for Hamiltonian noise, for any fault-tolerant protocol** (Gottesman,
Theorem 15.5). Let the gadgets of a kit be fault tolerant for a code correcting `t ≥ 1` errors, let
the circuit have one noiseless run, and `m η < p_T`. For every `ε > 0`, from some level of
concatenation on, for every Hamiltonian model of the simulation (Definition 15.2) with a bath on
any Hilbert space, coupling terms of norm at most `η` and at most `m` of them at each location, and
for every mixed state of the bath, the outcome distribution is within statistical distance `ε` of
the ideal one. -/
theorem exists_level_statDist_of_hamModel (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : s.circ.IsPure) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < K.cohThreshold t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h)))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist_mixed hK ht s hs (p := m * η) (by positivity) hlt hε
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm ι ρ => ?_⟩
  have hn : (ρ.avg fun h => ‖(∑ Φ, Mh.fam Φ) h‖ ^ 2) = 1 := by
    simp only [BathMixture.avg, Mh.norm_sum_fam_apply, ρ.norm_vec, one_pow, mul_one]
    exact ρ.hasSum_w.tsum_eq
  have h1 := h L hL H H Mh.fam (Mh.isSpanFamily_fam hη hm) ρ hn
  simp only [Mh.sum_fam_apply] at h1
  exact h1

/-- **The threshold theorem for Hamiltonian noise, for any fault-tolerant protocol**, from a
normalized vector of the bath. -/
theorem exists_level_statDist_of_hamModel_pure (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : s.circ.IsPure) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < K.cohThreshold t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h₀)))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist hK ht s hs (p := m * η) (by positivity) hlt hε
  refine ⟨L₀, fun L hL H _ _ _ r Mh hη hm h₀ h1 => ?_⟩
  have h2 := h L hL H H Mh.fam (Mh.isSpanFamily_fam hη hm) h₀ h1.le
    ((Mh.norm_sum_fam_apply h₀).trans h1)
  rwa [Mh.sum_fam_apply] at h2

/-- **The threshold theorem for Hamiltonian noise and circuits of unitary gates**, for any
fault-tolerant protocol, any input state of the circuit and any mixed state of the bath. -/
theorem exists_level_statDist_unitary_of_hamModel (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : ∀ j, Subsingleton (A.O (s.circ.prog.sh j))) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : (K.lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR (Mh.evolution (Mh.initI h)))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_of_hamModel hK ht s (s.circ.isPure_of_subsingleton hs) hη0 hlt hε

end Kit

/-! ### The Steane kit -/

namespace SteaneKit

open Kit

variable {u : Prop}

/-- **The threshold theorem for Hamiltonian noise for the Steane kit** (Gottesman, Theorem 15.5):
for circuits of unitary gates over its alphabet, any input state and any mixed state of the bath,
below `m η = 1 / 16305440`. -/
theorem steane_exists_level_statDist_of_hamModel (hu : ¬u) {Out : Type} [Fintype Out]
    [DecidableEq Out] (s : KSpec (alphabet u) Out)
    (hs : ∀ j, Subsingleton ((alphabet u).O (s.circ.prog.sh j))) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 16305440) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : ((steaneKit u).lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {ι : Type} (ρ : BathMixture H ι),
        statDist (ρ.law fun h => outDistQ ((steaneKit u).lev s L).circ.readR
          (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_unitary_of_hamModel (steane_isFT hu) le_rfl s hs hη0
    (by rwa [steane_cohThreshold]) hε

end SteaneKit

end HilbertMB
