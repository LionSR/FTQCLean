/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.RegularityLemma156
import FTQCLean.FT.Hamiltonian.Model.NoiseModel

/-!
# The fault-path operators of the Hamiltonian noise model

Lemma 15.6 writes the evolution of a computer coupled to a bath as a sum of operators, one for every
set `Φ` of locations (a fault path). This file proves it once, for a model of the Hamiltonian noise
on the data of any circuit (`HamNoise.HamModel`): the operators sum to the evolution
(eqs. (15.33), (15.39)) for every model, and for integrable terms they are bounded by `m η` per
location, each of them (eq. (15.40)) and their sums (eq. (15.42)).
`FTQCLean.FT.Hamiltonian.Model.Form` proves that the operator of `Φ` performs the ideal circuit
outside `Φ`, and states the lemma in full.

## Main definitions

* `HamNoise.HamModel.W`: the fault-path operators.

## Main statements

* `HamNoise.HamModel.sum_W`: the fault-path expansion.
* `HamNoise.HamModel.IsRegular.norm_W_le`, `HamNoise.HamModel.IsRegular.isLocallyBounded_W`:
  **the bounds of Lemma 15.6**, with the rate `m η`.
* `HamNoise.HamModel.IsStepwise.W_eq_limitW`: the fault-path operators as products over the time
  steps.

The coupling acts on a system only during the time steps in which a location acts on it, as in the
proof of Lemma 15.6 (pp. 309-310), where every qubit and fine time at which `H_SB` acts lie in a
location; an idle system is coupled to the bath through a wait location (Definition 10.1, item 3).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.33)-(15.42).
-/

open Matrix Finset MeasureTheory

namespace QHam

/-- Over the finite sets of `Option α`, a function vanishing on the sets that contain `none` has
the same sum over the sets satisfying `p` as over the images `Φ.map some` of the sets `Φ` of `α`
satisfying `p`. -/
theorem sum_filter_eq_sum_map_some {α E : Type*} [Fintype α] [AddCommMonoid E]
    (p : Finset (Option α) → Prop) [DecidablePred p] (f : Finset (Option α) → E)
    (hf : ∀ Φ, none ∈ Φ → f Φ = 0) :
    ∑ Φ with p Φ, f Φ = ∑ Φ : Finset α with p (Φ.map Function.Embedding.some),
      f (Φ.map Function.Embedding.some) := by
  classical
  calc ∑ Φ with p Φ, f Φ = ∑ Φ with p Φ ∧ none ∉ Φ, f Φ := by
        rw [← filter_filter]
        exact (sum_filter_of_ne (p := fun Φ => none ∉ Φ) fun Φ _ hne hn => hne (hf Φ hn)).symm
    _ = _ := by
        refine sum_nbij' (fun Φ => Finset.eraseNone Φ) (fun Φ => Φ.map Function.Embedding.some)
          ?_ ?_ ?_ ?_ ?_
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]
          exact hΦ.1
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ ⊢
          exact ⟨hΦ, by simp⟩
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]
        · intro Φ _
          exact Finset.eraseNone_map_some Φ
        · intro Φ hΦ
          simp only [mem_filter, mem_univ, true_and] at hΦ
          rw [Finset.map_some_eraseNone, erase_eq_of_notMem hΦ.2]

/-- **An alternating sum over the subsets of a set with an element that a function ignores
vanishes.** -/
theorem sum_powerset_smul_eq_zero {α E : Type*} [DecidableEq α] [AddCommGroup E] {a : α}
    {f : Finset α → E} (hf : ∀ Ξ, f (insert a Ξ) = f Ξ) {Ω : Finset α} (h : a ∈ Ω) :
    ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • f Ξ = 0 := by
  rw [← insert_erase h, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hn : a ∉ t := fun h' => notMem_erase a Ω (ht' h')
  rw [card_insert_of_notMem (notMem_erase _ _), card_insert_of_notMem hn, hf,
    Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card ht'), pow_succ]
  simp

end QHam

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit FaultPathExpansion

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

/-! ### The fault-path expansion -/

/-- **The fault-path operators of the model** (eq. (15.34)): the coupling at the locations of
`Φ`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Φ : Finset I.Loc) : CoherentTower.Op I.X H :=
  regW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps (Φ.map Function.Embedding.some)

/-- Adding the coupling terms without location to the switched-on terms does not change the
evolution: these terms vanish during every time step. -/
theorem regEvolution_insert_none (Ξ : Finset (Option I.Loc)) :
    regEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps (insert none Ξ) =
      regEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ξ := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · exact Subsingleton.elim _ _
  refine dysonExp_congr_Ico (Nat.cast_nonneg _) fun s hs => ?_
  simp only [switchOff]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : M.cloc ⌊s⌋₊ a = none
  · have hj : ⌊s⌋₊ < M.steps := (Nat.floor_lt hs.1).2 hs.2
    have h0 := M.cloc_none _ hj a ha (s - ⌊s⌋₊)
      ⟨sub_nonneg.2 (Nat.floor_le hs.1), by linarith [Nat.lt_floor_add_one s]⟩
    rw [add_sub_cancel] at h0
    simp [ha, h0]
  · simp [mem_insert, ha]

/-- A fault path through the coupling terms without location vanishes. -/
theorem regW_eq_zero_of_none_mem {Ω : Finset (Option I.Loc)} (h : none ∈ Ω) :
    regW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps Ω = 0 :=
  sum_powerset_smul_eq_zero M.regEvolution_insert_none h

/-- **The fault-path expansion of the evolution** (eqs. (15.33), (15.39)): the fault-path operators
sum to the evolution of the model. -/
theorem sum_W : ∑ Φ, M.W Φ = M.evolution := by
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (regW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps)
    fun _ => M.regW_eq_zero_of_none_mem
  simp only [filter_true] at h
  rw [evolution, ← sum_regW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps, h]
  rfl

variable {M}

/-- **The fault-path operators are locally bounded** (Lemma 15.6, eq. (15.42)): with coupling terms
of norm at most `η`, the sum of the fault paths through the locations of `S` has norm at most the
product over `S` of `η` times the number of coupling terms of the location. -/
theorem IsRegular.isLocallyBounded_W (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η := by
  intro S
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [Subsingleton.elim (∑ Φ with S ⊆ Φ, M.W Φ) 0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have h := isLocallyBounded_regW (cloc := M.cloc) M.one_le_steps M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) M.hSB_isSelfAdjoint
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).1
      hM.intervalIntegrable_HS) (integrableOn_matB_one hM.HB_integrable)
    (fun a => (hM.hSB_integrable a).aestronglyMeasurable) hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => M.regW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The bound of a fault-path operator** (Lemma 15.6, eq. (15.40)): with coupling terms of norm at
most `η`, the operator of `Φ` has norm at most the product over `Φ` of `η` times the number of
coupling terms of the location. -/
theorem IsRegular.norm_W_le (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) (Φ : Finset I.Loc) :
    ‖M.W Φ‖ ≤ ∏ l ∈ Φ, locCount M.cloc M.steps (some l) * η := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [Subsingleton.elim (M.W Φ) 0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have h := norm_regW_le (cloc := M.cloc) M.one_le_steps M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) M.hSB_isSelfAdjoint
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).1
      hM.intervalIntegrable_HS) (integrableOn_matB_one hM.HB_integrable)
    (fun a => (hM.hSB_integrable a).aestronglyMeasurable) hη (Φ.map Function.Embedding.some)
  rwa [prod_map] at h

/-- **The evolution preserves the norm.** -/
theorem IsRegular.norm_evolution (hM : M.IsRegular) (Ψ : StateSp I.X H) :
    ‖M.evolution Ψ‖ = ‖Ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary hM.evolution_mem_unitary Ψ

namespace IsStepwise

/-- The Hamiltonian of the bath, on computer and bath, is continuous during each time step. -/
theorem matB_HB_stepwise (hM : M.IsStepwise) :
    IsStepwiseContinuous (fun s => (matB 1 (M.HB s) : CoherentTower.Op I.X H)) M.steps := by
  intro j hj
  obtain ⟨g, hg, h⟩ := hM.HB_stepwise j hj
  exact ⟨fun s => matB 1 (g s), (continuous_matB_right 1).comp_continuousOn hg,
    fun s hs => congrArg (matB 1) (h hs)⟩

/-- **For terms continuous during each time step** the fault-path operators are combinations of
the products over the time steps of the time-ordered exponentials. -/
theorem W_eq_limitW (hM : M.IsStepwise) (Φ : Finset I.Loc) :
    M.W Φ = limitW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps
      (Φ.map Function.Embedding.some) := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · exact Subsingleton.elim _ _
  · exact regW_eq_limitW hM.HS_stepwise hM.matB_HB_stepwise hM.hSB_stepwise _

end IsStepwise

end HamModel

end HamNoise
