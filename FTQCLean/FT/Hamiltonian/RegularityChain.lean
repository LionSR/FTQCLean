/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Hamiltonian.RegularityLemma156
import FTQCLean.FT.Noise.HamiltonianLimit

/-!
# Theorem 15.5 for a bath and a coupling with no regularity in time: the Clifford tower

`QHam.HamModel` asks the Hamiltonian of the bath and the coupling terms to be continuous during
each time step. Definition 15.2 assumes nothing on the time dependence. This file replaces the
bath Hamiltonian and the coupling of a model by integrable ones (`QHam.HamModel.Noise`), with the
evolution of the Dyson series (`QHam.HamModel.Noise.evolution`). This evolution is a limit of
evolutions of models with the same schedule, the same system Hamiltonian, the same locations of the
coupling terms and the same bound on the coupling (`HamNoise.HamModel.Noise`). Every bound on the
final state that holds for all such models and is closed under limits therefore holds for integrable
baths and couplings (`QHam.HamModel.Noise.evolution_mem_of_isClosed`); Theorem 15.5 for the Clifford
tower is the instance `QHam.exists_level_polylog_of_hamModel_noise`.

**Scope restriction (system Hamiltonian):** the terms of the system Hamiltonian stay continuous
during each time step (`QHam.HamModel.k_continuousOn`); the proof of the support of the
fault-path operators (`QHam.HamModel.exists_stepEvol_eq`) is written for such terms.

## Main definitions

* `QHam.HamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model.
* `QHam.HamModel.Noise.evolution`, `QHam.HamModel.Noise.W`: its evolution and fault-path
  operators.

## Main statements

* `QHam.HamModel.Noise.evolution_eq_dysonExp`: the evolution is the Dyson series.
* `QHam.HamModel.Noise.sum_W`, `QHam.HamModel.Noise.isLocallyBounded_W`: Lemma 15.6.
* `QHam.HamModel.Noise.evolution_mem_unitary`, `QHam.HamModel.Noise.evolution_mem_of_isClosed`.
* `QHam.exists_level_polylog_of_hamModel_noise`: Theorem 15.5 for the Clifford tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model** (Definition 15.2
with no regularity in time, `HamNoise.HamModel.Noise`): the Hamiltonian of the bath and the coupling
terms of `M` are replaced by Bochner integrable ones, with the same locations of the coupling
terms. -/
abbrev Noise (M : HamModel D H r) : Type _ := M.val.Noise

namespace Noise

variable {M} (N : M.Noise)

/-- The Hamiltonian of the bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H := N.val.cfgHB

/-- The Hamiltonian of the bath is self-adjoint. -/
theorem HB_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (N.HB s) := N.val.isSelfAdjoint_cfgHB s

/-- The Hamiltonian of the bath acts on the bath only. -/
theorem HB_mem (s : ℝ) : N.HB s ∈ qloc D.L H (∅ : Finset D.Q) := N.val.cfgHB_mem s

/-- The Hamiltonian of the bath is integrable over the computation. -/
theorem HB_integrable : IntegrableOn N.HB (Set.Icc 0 (M.steps : ℝ)) := by
  rw [steps, ← N.property.2.1]
  exact N.property.1.integrableOn_cfgHB

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H := N.val.hSB

/-- The coupling terms are self-adjoint. -/
theorem hSB_isSelfAdjoint (a : Fin (r + 1)) (s : ℝ) : IsSelfAdjoint (N.hSB a s) :=
  N.val.hSB_isSelfAdjoint a s

/-- The coupling terms are integrable over the computation. -/
theorem hSB_integrable (a : Fin (r + 1)) :
    IntegrableOn (N.hSB a) (Set.Icc 0 (M.steps : ℝ)) := by
  rw [steps, ← N.property.2.1]
  exact N.property.1.hSB_integrable a

/-- **The coupling is local**: during a time step a coupling term with a location acts on the
qubits of this location, performed in this step, and the bath. -/
theorem cloc_some (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (l : D.L)
    (h : M.cloc j a = some l) : ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, N.hSB a (j + s) ∈ qloc D.L H (opSupp x.2) := by
  obtain ⟨-, h1, h2, -, h4⟩ := N.property
  have h0 := N.val.exists_mem_qloc (h1.symm ▸ hj) ((congrFun (congrFun h4 j) a).trans h)
  rwa [h2] at h0

/-- A coupling term without a location vanishes during the time step. -/
theorem cloc_none (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (h : M.cloc j a = none) (s : ℝ)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : N.hSB a (j + s) = 0 :=
  N.val.cloc_none j (N.property.2.1.symm ▸ hj) a
    ((congrFun (congrFun N.property.2.2.2.2 j) a).trans h) s hs

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`
(`HamNoise.HamModel.evolution`). -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H := N.val.evolution

/-- The evolution is the Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
theorem evolution_eq_dysonExp :
    N.evolution = dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps :=
  N.evolution_eq

/-- **The fault-path operators** of Lemma 15.6 with the bath Hamiltonian and the coupling `N`. -/
noncomputable def W (Ω : Finset D.L) : CoherentTower.Op (Cfg D.L D.Q) H :=
  regW M.HS N.HB N.hSB M.cloc M.steps (Ω.map Function.Embedding.some)

/-- The Hamiltonian of the bath is integrable on `[0, steps]`. -/
theorem intervalIntegrable_HB : IntervalIntegrable N.HB volume 0 M.steps :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 N.HB_integrable

/-- The coupling terms are integrable on `[0, steps]`. -/
theorem intervalIntegrable_hSB (a : Fin (r + 1)) :
    IntervalIntegrable (N.hSB a) volume 0 M.steps :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 (N.hSB_integrable a)

/-- Switching on the coupling terms without location does not change the evolution: they vanish
during every time step. -/
theorem regEvolution_insert_none (Ξ : Finset (Option D.L)) :
    regEvolution M.HS N.HB N.hSB M.cloc M.steps (insert none Ξ) =
      regEvolution M.HS N.HB N.hSB M.cloc M.steps Ξ := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg D.L D.Q) H) with hA | hA
  · exact Subsingleton.elim _ _
  refine dysonExp_congr_Ico (Nat.cast_nonneg _) fun s hs => ?_
  simp only [switchOff]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : M.cloc ⌊s⌋₊ a = none
  · have hj : ⌊s⌋₊ < M.steps := (Nat.floor_lt hs.1).2 hs.2
    have h0 := N.cloc_none _ hj a ha (s - ⌊s⌋₊)
      ⟨sub_nonneg.2 (Nat.floor_le hs.1), by linarith [Nat.lt_floor_add_one s]⟩
    rw [add_sub_cancel] at h0
    simp [ha, h0]
  · simp [mem_insert, ha]

/-- A fault path through the coupling terms without location vanishes. -/
theorem regW_eq_zero_of_none_mem {Ω : Finset (Option D.L)} (h : none ∈ Ω) :
    regW M.HS N.HB N.hSB M.cloc M.steps Ω = 0 := by
  rw [regW, ← insert_erase h, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hn : none ∉ t := fun h' => notMem_erase none Ω (ht' h')
  rw [card_insert_of_notMem (notMem_erase _ _), card_insert_of_notMem hn,
    N.regEvolution_insert_none, Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card ht'),
    pow_succ]
  simp

/-- **Eq. (15.39)**: the fault-path operators sum to the evolution. -/
theorem sum_W : ∑ Ω, N.W Ω = N.evolution := by
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (regW M.HS N.HB N.hSB M.cloc M.steps) fun _ => N.regW_eq_zero_of_none_mem
  simp only [filter_true] at h
  rw [evolution_eq_dysonExp, ← sum_regW M.HS N.HB N.hSB M.cloc M.steps, h]
  rfl

/-- **Eq. (15.42)**: the fault-path operators are locally bounded with the rate `m_L η`. -/
theorem isLocallyBounded_W {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    IsLocallyBounded N.W fun l => locCount M.cloc M.steps (some l) * η := by
  intro S
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg D.L D.Q) H) with hA | hA
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [Subsingleton.elim (∑ Φ with S ⊆ Φ, N.W Φ) 0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have h := isLocallyBounded_regW (cloc := M.cloc) M.one_le_steps M.HS_isSelfAdjoint
    N.HB_isSelfAdjoint N.hSB_isSelfAdjoint M.HS_stepwise.integrableOn N.HB_integrable
    (fun a => (N.hSB_integrable a).aestronglyMeasurable) hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => N.regW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary :
    N.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) :=
  N.property.1.evolution_mem_unitary

/-- **A closed condition on the evolution that holds for all Hamiltonian models with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel D H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S :=
  HamNoise.HamModel.Noise.evolution_mem_of_isClosed M.property N hη hS
    fun M' hM' hs ht hk hc hη' =>
      h ⟨M', hM'⟩ hs ht (funext fun l => congrFun (congrFun hk l) ()) hc hη'

end Noise

/-- The bath Hamiltonian and the coupling of a Hamiltonian model are integrable: a model is its
own noise, with the same evolution. -/
theorem exists_noise_eq : ∃ N : M.Noise, N.HB = M.HB ∧ N.hSB = M.hSB ∧
    N.evolution = M.evolution :=
  ⟨⟨M.val, M.property.isRegular, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

end HamModel

variable [DecidableEq Out]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 with no regularity in time of the
bath and of the coupling, for the Clifford tower** (Gottesman, Theorem 15.5, p. 309, with
Definition 15.2, p. 308). As `QHam.exists_level_polylog_of_hamModel`, for every integrable
Hamiltonian of the bath and every integrable coupling of norm at most `η` on the schedule of a
Hamiltonian model of the level-`L` simulation: the final state gives an outcome that the ideal
circuit never gives with probability at most `(δ ‖h₀‖) ^ 2`.

**Scope restriction (relative to Theorem 15.5):** those of
`QHam.exists_level_polylog_of_hamModel`, except that the Hamiltonian of the bath and the
coupling terms are strongly measurable and integrable in time instead of continuous during
each time step; the terms of the system Hamiltonian are continuous during each time step. -/
theorem exists_level_polylog_of_hamModel_noise (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη0 : 0 < η) {m : ℕ} (hm0 : 0 < m)
    (hlt : m * η < 1 / 10484640) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, (∀ (r : ℕ) (M : HamModel (towerS C L) H r) (N : M.Noise),
        (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) →
        (∀ l, locCount M.cloc M.steps (some l) ≤ m) → ∀ h₀ : H,
        wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2) ∧
      (Fintype.card (towerS C L).L : ℝ) ≤ 450 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (10484640 * δ)) /
          Real.log (1 / (10484640 * (m * η)))) ^ Real.logb 2 450 * Fintype.card C.L := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · obtain ⟨L, -, hL⟩ := exists_level_polylog_of_hamModel (H := ℂ) C hC hη0 hm0 hlt hδ hδ1
    refine ⟨L, fun r M N _ _ h₀ => ?_, hL⟩
    have h0 : wrongProbQ C (towerS C L) (N.evolution (initVec _ _ h₀)) = 0 :=
      sum_eq_zero fun p _ => by
        rw [Subsingleton.elim (N.evolution (initVec _ _ h₀) p) 0, norm_zero,
          zero_pow two_ne_zero]
    rw [h0]
    positivity
  obtain ⟨L, hL, hcard⟩ := exists_level_polylog_of_hamModel (H := H) C hC hη0 hm0 hlt hδ hδ1
  refine ⟨L, fun r M N hη hm h₀ => ?_, hcard⟩
  have hS : IsClosed {U : CoherentTower.Op (Cfg (towerS C L).L (towerS C L).Q) H |
      wrongProbQ C (towerS C L) (U (initVec _ _ h₀)) ≤ (δ * ‖h₀‖) ^ 2} := by
    refine isClosed_le ?_ continuous_const
    unfold wrongProbQ
    fun_prop
  exact N.evolution_mem_of_isClosed hη hS fun M' hs _ _ hc hη' =>
    hL r M' hη' (by rw [hc, hs]; exact hm) h₀

end QHam
