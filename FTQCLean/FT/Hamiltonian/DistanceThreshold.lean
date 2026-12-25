/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Tower.CoherentCliffordPolylog
import FTQCLean.FT.Hamiltonian.DistanceSupport

/-!
# Theorem 15.5 in the Hamiltonian model as a statistical distance

Theorem 15.5 bounds the statistical distance between the output distribution of the simulation
under the noisy evolution and the output distribution of the ideal circuit. This file proves this
form for the Hamiltonian model of Definition 15.2 on the Clifford tower, the schedule of the
level-`L` circuit being part of the model (`QHam.HamModel`):

* a statement for any expansion of an evolution in fault-path operators
  (`QHam.statDist_le_of_cover`): if the Gram form of any two fault runs on good fault paths is
  proportional to a probability distribution `P`, the fault-path operators send the initial state
  to combinations of fault runs, the final state is normalized and the bad part has norm at most
  `ε`, then the output distribution is within `ε (2 + 3 ε)` of `P`;
* the evolution of the model is unitary, so the final state is normalized
  (`QHam.HamModel.norm_evolution`); the two hypotheses of the coherent-noise theorem of the
  library, isometric noise and bath operators independent of the outcomes, are not needed;
* the bound, the threshold and the overhead on the Clifford tower.

## Main statements

* `QHam.statDist_le_of_cover`
* `QHam.statDist_tower_le_of_hamModel`, `QHam.exists_level_statDist_of_hamModel`,
  `QHam.exists_level_polylog_statDist_of_hamModel`

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QCohAKP CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The statistical distance from a fault-path expansion.** Let `W` be operators indexed by the
fault paths of a circuit `D`, `P` a probability distribution on the outcomes and `good` a set of
fault paths such that the Gram form of any two fault runs on good fault paths is proportional to
`P`. If every `W Φ` sends `ψ₀` to a combination of fault runs on `Φ` tensored with bath vectors,
the vector `(∑ Φ, W Φ) ψ₀` is normalized and the bad part has norm at most `ε`, then the outcome
distribution of `(∑ Φ, W Φ) ψ₀` is within statistical distance `ε (2 + 3 ε)` of `P`. -/
theorem statDist_le_of_cover [Fintype Out] [DecidableEq Out] (D : STower.Circuit Out)
    {P : Out → ℝ} (hP : IsProbDist P) (good : Finset D.L → Prop) [DecidablePred good]
    (hG : ∀ Φ Φ', good Φ → good Φ' → ∀ M ∈ Frames D Φ, ∀ M' ∈ Frames D Φ', ∃ c : ℂ, ∀ o,
      gramQ (readQ D) (runC D.prog M) (runC D.prog M') o = c * P o)
    (W : Finset D.L → CoherentTower.Op (Cfg D.L D.Q) H) (ψ₀ : StateSp (Cfg D.L D.Q) H)
    (hspan : ∀ Φ, W Φ ψ₀ ∈ runSpanP D Φ D.prog) (hn : ‖(∑ Φ, W Φ) ψ₀‖ = 1) {ε : ℝ}
    (hB : ‖(∑ Φ with ¬ good Φ, W Φ) ψ₀‖ ≤ ε) :
    statDist (outDistQ (readQ D) ((∑ Φ, W Φ) ψ₀)) P ≤ ε * (2 + 3 * ε) := by
  set S : Set (Cfg D.L D.Q → ℂ) :=
    {ξ | ∃ Φ, good Φ ∧ ∃ M ∈ Frames D Φ, ξ = runC D.prog M} with hS
  have hSG : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∃ c : ℂ, ∀ o, gramQ (readQ D) ξ ξ' o = c * P o := by
    rintro _ ⟨Φ, hΦ, M, hM, rfl⟩ _ ⟨Φ', hΦ', M', hM', rfl⟩
    exact hG Φ Φ' hΦ hΦ' M hM M' hM'
  have hmem : (∑ Φ with good Φ, W Φ) ψ₀ ∈
      Submodule.span ℂ {w | ∃ ξ ∈ S, ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Φ hΦ => ?_
    refine Submodule.span_mono ?_ (hspan Φ)
    rintro _ ⟨_, ⟨M, hM, rfl⟩, h, rfl⟩
    exact ⟨_, ⟨Φ, (mem_filter.mp hΦ).2, M, hM, rfl⟩, h, rfl⟩
  obtain ⟨κ, hκ⟩ := factor_of_gram (readQ D) hSG hmem
  have hsplit : (∑ Φ, W Φ) ψ₀ =
      (∑ Φ with good Φ, W Φ) ψ₀ + (∑ Φ with ¬ good Φ, W Φ) ψ₀ := by
    rw [← _root_.add_apply, sum_filter_add_sum_filter_not]
  rw [hsplit] at hn ⊢
  exact statDist_outDistQ_le_of_factor _ hn hB hP hκ

variable [CompleteSpace H]

/-- **The evolution of the Hamiltonian model preserves the norm.** -/
theorem HamModel.norm_evolution {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)
    (Ψ : StateSp (Cfg D.L D.Q) H) : ‖M.evolution Ψ‖ = ‖Ψ‖ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hΨ : Ψ = 0 := PiLp.ext fun _ => Subsingleton.elim _ _
    rw [hΨ, map_zero]
  · exact ContinuousLinearMap.norm_map_of_mem_unitary M.evolution_mem_unitary Ψ

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
Clifford tower.** For a Hamiltonian model of the level-`L` simulation of `C` with coupling terms
of norm at most `η`, at most `m` of them at each location, and `m η` below the threshold, the
outcome distribution from a normalized bath state is within statistical distance `ε (2 + 3 ε)`
of the ideal one, `ε = (1 + p_L) ^ T - 1`, `p_L = p_th (m η / p_th) ^ (2 ^ L)`. -/
theorem statDist_tower_le_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) (L : ℕ) {r : ℕ} (M : HamModel (towerS C L) H r)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m)
    (hsmall : (1 + 4 * (m * η)) ^ 810 ≤ 2) (hth : m * η ≤ thresholdRate cohS 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have : Nontrivial H := ⟨⟨h₀, 0, fun h => by simp [h] at hn₀⟩⟩
  have hG : GramDecodes C L := gramDecodes_of_recGram C L (recGram_of_periodic C hC L
    (gramPeriodic_of_liftStab C (fun k => liftStab_of_liftSymp _ (liftSymp_towerS C hC k)) L))
  have hv : ‖initVec (towerS C L).L (towerS C L).Q h₀‖ = 1 := by rw [norm_initVec, hn₀]
  have hW : IsLocallyBounded (fun Φ => M.W Φ (initVec _ _ h₀)) fun _ => (m : ℝ) * η := by
    intro S
    calc ‖∑ Φ with S ⊆ Φ, M.W Φ (initVec _ _ h₀)‖
        = ‖(∑ Φ with S ⊆ Φ, M.W Φ) (initVec _ _ h₀)‖ := by rw [_root_.sum_apply]
      _ ≤ ‖∑ Φ with S ⊆ Φ, M.W Φ‖ * ‖initVec (towerS C L).L (towerS C L).Q h₀‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ∏ l ∈ S, (m : ℝ) * η := by
        rw [hv, mul_one]
        refine (M.isLocallyBounded_W hη S).trans
          (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
        gcongr
        exact_mod_cast hm l
  have hB := norm_sum_cbadS_ne_le C (by positivity) hsmall hth L _ hW
  rw [← _root_.sum_apply] at hB
  rw [← M.sum_W]
  exact statDist_le_of_cover _ (C.isProbDist_bornLaw 0)
    (fun Φ => cbadS C L Φ = ∅)
    (fun Φ Φ' hΦ hΦ' N hN N' hN' => hG _ ⟨Φ, hΦ, N, hN, rfl⟩ _ ⟨Φ', hΦ', N', hN', rfl⟩)
    M.W _ (fun Φ => M.W_mem_runSpan Φ h₀)
    (by rw [M.sum_W, M.norm_evolution, hv]) hB

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, the threshold, with the
schedule as part of the model**: a coupling with `m η < 1 / 10484640` is below threshold. For
every `ε > 0`, from some level on, every Hamiltonian model of the simulation of `C` with coupling
terms of norm at most `η`, at most `m` at each location, any bath and any normalized bath state
gives an outcome distribution within statistical distance `ε` of the ideal one. -/
theorem exists_level_statDist_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < 1 / 10484640) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (r : ℕ) (M : HamModel (towerS C L) H r),
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
      (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
      statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
        ε := by
  have hq₀ : 0 ≤ (m : ℝ) * η := by positivity
  have hth : (m : ℝ) * η < thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt
  set δ := min 1 (ε / 5) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohS_pos one_ne_zero hq₀ hth
    (Fintype.card C.L) hδ0
  refine ⟨L₀, fun L hL r M hη hm h₀ hn₀ => ?_⟩
  refine (statDist_tower_le_of_hamModel C hC L M hη hm (small_cohS hq₀ hlt.le) hth.le h₀
    hn₀).trans ?_
  set e := (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L - 1
  have he : e < δ := hL₀ L hL
  have he0 : 0 ≤ e := by
    have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq₀ L
    have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) L) ^ Fintype.card C.L :=
      one_le_pow₀ (by linarith)
    simp only [e]
    linarith
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 5 := min_le_right _ _
  nlinarith

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, with its overhead and the
schedule as part of the model.** For a Clifford circuit `C` of `T` locations acting on prepared
qubits, `0 < m η < 1 / 10484640` and `0 < δ ≤ 1`, there is a level `L` such that every
Hamiltonian model of the level-`L` simulation with coupling terms of norm at most `η`, at most
`m` at each location, gives from a normalized bath state an outcome distribution within
statistical distance `5 δ` of the ideal one, and the level-`L` circuit has at most
`450 x ^ (log₂ 450) T` locations, `x = max 1 (log (e T / (c δ)) / log (1 / (c m η)))`,
`c = 10484640`. -/
theorem exists_level_polylog_statDist_of_hamModel (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (readQ (towerS C L)) (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
          5 * δ) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  have hq : 0 < (m : ℝ) * η := mul_pos (by exact_mod_cast hm0) hη0
  set x := max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
    Real.log (1 / (10484640 * (m * η)))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  refine ⟨⌈Real.logb 2 x⌉₊, fun r M hη hm h₀ hn₀ => ?_, ?_⟩
  · have hth : (m : ℝ) * η ≤ thresholdRate cohS 1 := by rw [thresholdRate_cohS]; exact hlt.le
    have h := statDist_tower_le_of_hamModel C hC _ M hη hm (small_cohS hq.le hlt.le) hth h₀ hn₀
    have he := polylog_level_le (Fintype.card C.L) hq hlt hδ hδ1
    set e := (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) ⌈Real.logb 2 x⌉₊) ^
      Fintype.card C.L - 1 with he_def
    have he0 : 0 ≤ e := by
      have := NonMarkovianLevel.towerRate_nonneg (t := 1) cohS_pos hq.le ⌈Real.logb 2 x⌉₊
      have : (1 : ℝ) ≤ (1 + NonMarkovianLevel.towerRate cohS 1 (m * η) ⌈Real.logb 2 x⌉₊) ^
          Fintype.card C.L := one_le_pow₀ (by linarith)
      simp only [e]
      linarith
    refine h.trans ?_
    nlinarith
  · have h1 : (Fintype.card (towerS C ⌈Real.logb 2 x⌉₊).L : ℝ) ≤
        ((450 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) * Fintype.card C.L := by
      exact_mod_cast card_towerS_le C _
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 450) hx1
    push_cast
    exact h2

end QHam
