/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.PreThreshold

/-!
# Theorem 15.5 on the Clifford tower with the schedule in the model, qubits coupled early

The forms of Theorem 15.5 of `FTQCLean.FT.Hamiltonian.DistanceThreshold`, in which the
Hamiltonian model of the level-`L` circuit of the Clifford tower `QHam.towerS` is a hypothesis,
with a weaker restriction on the coupling: the model is a model of the circuit with its prewaits
`QHam.pfill (towerS C L) σ ∅` for any schedule `σ` of the level, so a coupling term may act on a
qubit at every step before its first location. The count of coupling terms per location is
required at the locations of the tower only.

**Remaining restrictions.** A coupling term still belongs to a location acting on its qubits
during its step: a qubit is not coupled after its last location (the bath could read a measured
outcome, see the module docstring of `FTQCLean.FT.Hamiltonian.PreThreshold`), nor at the steps
between two of its locations at which no location acts on it (the circuits of `QHam.towerS` have
no waiting steps; `FTQCLean.FT.Hamiltonian.PreThreshold` has the tower in which they are
locations).

## Main statements

* `QHam.statDist_tower_le_of_hamModel_pre`: the bound at every level.
* `QHam.exists_level_statDist_of_hamModel_pre`,
  `QHam.exists_level_polylog_statDist_of_hamModel_pre`: the threshold and the overhead.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **Lemma 15.7 in Gram form for the Clifford tower with its prewaits**: for a schedule `σ` of
the level-`L` circuit and any two fault runs of the level with its prewaits on fault paths whose
parts in the level have empty level-`0` fault paths, the Gram form on the outcome `o` is
proportional to the ideal Born probability of `o` in `C`. -/
theorem gramDecodes_ptowerS (C : STower.Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ)
    (σ : (towerS C L).L → ℕ) (hσ : IsSched (towerS C L).prog σ)
    {Φ Φ' : Finset (pfill (towerS C L) σ ∅).L}
    (hΦ : cbadS C L Φ.toLeft = ∅) (hΦ' : cbadS C L Φ'.toLeft = ∅)
    {M M' : (pfill (towerS C L) σ ∅).L → Bool →
      Matrix ((towerS C L).Q → F2) ((towerS C L).Q → F2) ℂ}
    (hM : M ∈ Frames (pfill (towerS C L) σ ∅) Φ) (hM' : M' ∈ Frames (pfill (towerS C L) σ ∅) Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ (pfill (towerS C L) σ ∅))
      (runC (pfill (towerS C L) σ ∅).prog M)
      (runC (pfill (towerS C L) σ ∅).prog M') o = c * C.bornLaw 0 o := by
  obtain ⟨c, hc⟩ := gram_pfill C (towerS C L) σ ∅ hσ (prepFirstH_towerS C hC L)
    (fun Φ => cbadS C L Φ = ∅) (decT C L)
    (fun Φ Φ' h h' => exists_stab_of_lift C (baseStab C)
      (fun k => liftStab_of_liftSymp _ (liftSymp_towerS C hC k)) L Φ Φ' h h')
    (fun Φ h F hF r => push_recDist_of_cbadS_eq_empty C hC L Φ F hF h r) hΦ hΦ' hM hM'
  refine ⟨c, fun o => ?_⟩
  have e : readQ (pfill (towerS C L) σ ∅) = C.readout ∘
      fun p : Cfg (pfill (towerS C L) σ ∅).L (towerS C L).Q =>
        decT C L fun l => regRec (pfill (towerS C L) σ ∅).prog p.1 (Sum.inl l) :=
    funext fun p => readout_towerS C L _
  have hb : c * (C.bornLaw 0 o : ℂ) = ∑ r, if C.readout r = o then c * C.recDist 0 r else 0 := by
    rw [STower.Circuit.bornLaw, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  refine (congrArg (fun g => gramQ g (runC _ M) (runC _ M') o) e).trans
    ((gramQ_comp _ C.readout _ _ o).trans ((sum_congr rfl fun r _ => ?_).trans hb.symm))
  split_ifs
  · exact hc r
  · rfl

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
Clifford tower, the qubits coupled before their first location.** For a schedule `σ` of the
level-`L` simulation of `C` and a Hamiltonian model of the level with its prewaits, with coupling
terms of norm at most `η`, at most `m` of them at each location of the level (any number at the
prewaits), and `m η` below the threshold, the outcome distribution from a normalized bath state
is within statistical distance `ε (2 + 3 ε)` of the ideal one, `ε = (1 + p_L) ^ T - 1`. -/
theorem statDist_tower_le_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) (σ : (towerS C L).L → ℕ)
    (hσ : IsSched (towerS C L).prog σ) {r : ℕ} (M : HamModel (pfill (towerS C L) σ ∅) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
        (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  classical
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have : Nontrivial H := ⟨⟨h₀, 0, fun h => by simp [h] at hn₀⟩⟩
  set ψ₀ := initVec (pfill (towerS C L) σ ∅).L (pfill (towerS C L) σ ∅).Q h₀ with hψ₀
  have hψ : ‖ψ₀‖ = 1 := by rw [hψ₀, norm_initVec, hn₀]
  have hW : IsLocallyBounded (fun Φ => M.W Φ ψ₀)
      fun l => locCount M.cloc M.steps (some l) * η := by
    intro S
    calc ‖∑ Φ with S ⊆ Φ, M.W Φ ψ₀‖ = ‖(∑ Φ with S ⊆ Φ, M.W Φ) ψ₀‖ := by
          rw [_root_.sum_apply]
      _ ≤ ‖∑ Φ with S ⊆ Φ, M.W Φ‖ * ‖ψ₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
          rw [hψ, mul_one]
          exact M.isLocallyBounded_W hη S
  have hW' : IsLocallyBounded (preW fun Φ : Finset ((towerS C L).L ⊕
      PCell (towerS C L).prog σ ∅) => M.W Φ ψ₀) fun _ => (m : ℝ) * η := by
    intro S
    refine ((isLocallyBounded_preW hW) S).trans
      (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
    gcongr
    exact_mod_cast hm l
  have hB := norm_sum_cbadS_ne_le C (by positivity) hsmall hth L _ hW'
  rw [sum_preW _ fun Φ₀ => cbadS C L Φ₀ ≠ ∅] at hB
  have h := statDist_le_of_cover (pfill (towerS C L) σ ∅) (C.isProbDist_bornLaw 0)
    (fun Φ => cbadS C L Φ.toLeft = ∅)
    (fun _ _ hΦ hΦ' _ hM _ hM' => gramDecodes_ptowerS C hC L σ hσ hΦ hΦ' hM hM') M.W ψ₀
    (fun Φ => M.W_mem_runSpan Φ h₀) (by rw [M.sum_W, M.norm_evolution, hψ])
    (ε := (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1)
    (by rw [_root_.sum_apply]; exact hB)
  rwa [M.sum_W] at h

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, the threshold, with the
schedule as part of the model, the qubits coupled before their first location**: a coupling
with `m η < 1 / 10484640` is below threshold. For every `ε > 0`, from some level on, for every
schedule of the level, every Hamiltonian model of the level with its prewaits with coupling terms
of norm at most `η`, at most `m` at each location of the level, any bath and any normalized bath
state gives an outcome distribution within statistical distance `ε` of the ideal one.

Restricted relative to the book: a qubit is coupled only at the steps of its locations and
before its first one; the bath starts in a pure state. -/
theorem exists_level_statDist_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ σ : (towerS C L).L → ℕ, IsSched (towerS C L).prog σ →
      ∀ (r : ℕ) (M : HamModel (pfill (towerS C L) σ ∅) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
        (C.bornLaw 0) ≤ ε := by
  have hq₀ : 0 ≤ (m : ℝ) * η := by positivity
  have hth : (m : ℝ) * η < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨L₀, fun L hL σ hσ r M hη hm h₀ hn₀ => ?_⟩
  refine (statDist_tower_le_of_hamModel_pre C hC L σ hσ M hη hm (small_cohS hq₀ hlt.le) hth.le
    h₀ hn₀).trans ?_
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L) (Fintype.card C.L)
  refine (mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, with its overhead and the
schedule as part of the model, the qubits coupled before their first location.** For a Clifford
circuit `C` of `T` locations acting on prepared qubits, `0 < m η < 1 / 10484640` and
`0 < δ ≤ 1`, there is a level `L` such that, for every schedule of the level, every Hamiltonian
model of the level with its prewaits with coupling terms of norm at most `η`, at most `m` at each
location of the level, gives from a normalized bath state an outcome distribution within
statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`,
`c = 10484640`; the prewaits are not counted.

Restricted relative to the book: a qubit is coupled only at the steps of its locations and
before its first one; the bath starts in a pure state. -/
theorem exists_level_polylog_statDist_of_hamModel_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ σ : (towerS C L).L → ℕ, IsSched (towerS C L).prog σ →
        ∀ (r : ℕ) (M : HamModel (pfill (towerS C L) σ ∅) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (pfill (towerS C L) σ ∅)) (M.evolution (initVec _ _ h₀)))
          (C.bornLaw 0) ≤ 5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  have hq : 0 < (m : ℝ) * η := mul_pos (by exact_mod_cast hm0) hη0
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * (m * η)))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun σ hσ r M hη hm h₀ hn₀ => ?_, ?_⟩
  · have hth : (m : ℝ) * η ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt.le
    have h := statDist_tower_le_of_hamModel_pre C hC _ σ hσ M hη hm (small_cohS hq.le hlt.le)
      hth h₀ hn₀
    have he := polylog_level_le (Fintype.card C.L) hq hlt hδ hδ1
    have he0 := one_add_pow_sub_one_nonneg
      (NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊)
      (Fintype.card C.L)
    refine h.trans ((mul_two_add_three_mul_le he0 (he.trans hδ1)).trans ?_)
    linarith
  · have h1 : (Fintype.card (towerS C ⌈Real.logb 2 x⌉₊).L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerS_le C _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    push_cast
    exact pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1

end QHam
