/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCSkel.FT.Hamiltonian.RegularityLemma156

/-!
# Theorem 15.5 for a bath and a coupling with no regularity in time: the Clifford tower

`QHam.HamModel` asks the Hamiltonian of the bath and the coupling terms to be continuous during
each time step. Definition 15.2 assumes nothing on the time dependence. This file replaces the
bath Hamiltonian and the coupling of a model by integrable ones (`QHam.HamModel.Noise`: strongly
measurable, the bath Hamiltonian of integrable norm, the coupling terms bounded), with the
evolution of the Dyson series (`QHam.HamModel.Noise.evolution`), and proves that this evolution
is a limit of evolutions of models with the same schedule, the same system Hamiltonian, the same
locations of the coupling terms and the same bound on the coupling
(`QHam.HamModel.Noise.exists_tendsto_evolution`). Every bound on the final state that holds for
all such models and is closed under limits therefore holds for integrable baths and couplings
(`QHam.HamModel.Noise.evolution_mem_of_isClosed`); Theorem 15.5 for the Clifford tower is the
instance `QHam.exists_level_polylog_of_hamModel_noise`.

**Scope restriction (system Hamiltonian):** the terms of the system Hamiltonian stay continuous
during each time step (`QHam.HamModel.k_continuousOn`); the proof of the support of the
fault-path operators (`QHam.HamModel.exists_stepEvol_eq`) is written for such terms.

## Main definitions

* `QHam.HamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model.
* `QHam.HamModel.Noise.evolution`, `QHam.HamModel.Noise.W`: its evolution and fault-path
  operators.

## Main statements

* `NonMarkovianLimit.IsStepwiseContinuous.intervalIntegrable`: a function continuous on each
  time step is integrable.
* `NonMarkovianModel.tendsto_dysonExp_of_tendsto_integral`,
  `NonMarkovianModel.tendsto_dysonExp_add_sum`: the evolution is continuous in the generator for
  the `L¹` norm.
* `QHam.HamModel.evolution_eq_dysonExp`: the evolution of a model is the Dyson series.
* `QHam.HamModel.Noise.sum_W`, `QHam.HamModel.Noise.isLocallyBounded_W`: Lemma 15.6.
* `QHam.HamModel.Noise.exists_tendsto_evolution`, `QHam.HamModel.Noise.evolution_mem_unitary`.
* `QHam.exists_level_polylog_of_hamModel_noise`: Theorem 15.5 for the Clifford tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace NonMarkovianLimit

variable {A : Type*} [CStarAlgebra A] {D : ℕ}

/-- A sum of two functions continuous on each time step is continuous on each time step. -/
theorem IsStepwiseContinuous.add {X Y : ℝ → A} (hX : IsStepwiseContinuous X D)
    (hY : IsStepwiseContinuous Y D) : IsStepwiseContinuous (fun s => X s + Y s) D := by
  intro j hj
  obtain ⟨g, hg, hXg⟩ := hX j hj
  obtain ⟨g', hg', hYg⟩ := hY j hj
  exact ⟨fun s => g s + g' s, hg.add hg', fun s hs => congrArg₂ (· + ·) (hXg hs) (hYg hs)⟩

/-- A finite sum of functions continuous on each time step is continuous on each time step. -/
theorem IsStepwiseContinuous.sum {ι : Type*} [Fintype ι] {X : ι → ℝ → A}
    (hX : ∀ i, IsStepwiseContinuous (X i) D) : IsStepwiseContinuous (fun s => ∑ i, X i s) D := by
  intro j hj
  choose g hg hXg using fun i => hX i j hj
  exact ⟨fun s => ∑ i, g i s, continuousOn_finsetSum _ fun i _ => hg i,
    fun s hs => sum_congr rfl fun i _ => hXg i hs⟩

/-- **A function continuous on each of the `D` time steps is integrable on `[0, D]`.** -/
theorem IsStepwiseContinuous.intervalIntegrable {X : ℝ → A} (hX : IsStepwiseContinuous X D) :
    IntervalIntegrable X volume 0 D := by
  have h := IntervalIntegrable.trans_iterate (μ := volume) (f := X) (a := fun k : ℕ => (k : ℝ))
    (n := D) fun j hj => ?_
  · simpa using h
  obtain ⟨g, hg, hXg⟩ := hX j hj
  have hj1 : ((j : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hj1]
  have hc : ContinuousOn (fun t => g (t - j)) (Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ)) :=
    hg.comp (continuousOn_id.sub continuousOn_const) fun t ht =>
      ⟨sub_nonneg.2 ht.1, by push_cast at ht; linarith [ht.2]⟩
  refine (hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun (fun t ht => ?_)
    measurableSet_Ioo
  push_cast at ht
  have := hXg ⟨sub_nonneg.2 ht.1.le, by linarith [ht.2]⟩
  simp only [add_sub_cancel] at this
  exact this.symm

/-- A function continuous on each of the `D` time steps is integrable on `[0, D]`. -/
theorem IsStepwiseContinuous.integrableOn {X : ℝ → A} (hX : IsStepwiseContinuous X D) :
    IntegrableOn X (Set.Icc 0 (D : ℝ)) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg D)).1 hX.intervalIntegrable

end NonMarkovianLimit

namespace NonMarkovianModel

/-- A finite sum of integrable functions is integrable. -/
theorem intervalIntegrable_sum {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    {f : ι → ℝ → E} {T : ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun s => ∑ i, f i s) volume 0 T := by
  convert IntervalIntegrable.sum univ fun i _ => hf i using 1
  funext s
  simp

section Stability

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **The evolution is continuous in the generator for the `L¹` norm**: if
`∫₀ᵀ ‖H_n - G‖ → 0`, then `𝒯 exp (-i ∫₀ᵀ H_n) → 𝒯 exp (-i ∫₀ᵀ G)`. -/
theorem tendsto_dysonExp_of_tendsto_integral {Hn : ℕ → ℝ → A} {G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hHn : ∀ n, IntervalIntegrable (Hn n) volume 0 T) (hG : IntervalIntegrable G volume 0 T)
    (h : Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖Hn n s - G s‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => dysonExp (Hn n) T) Filter.atTop (nhds (dysonExp G T)) := by
  set c := ∫ s in (0 : ℝ)..T, ‖G s‖
  have hf : Continuous fun x : ℝ => x * Real.exp (x + 2 * c) := by fun_prop
  have hlim := (hf.tendsto 0).comp h
  simp only [zero_mul] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  have hd := ((hHn n).sub hG).norm
  have he0 : 0 ≤ ∫ s in (0 : ℝ)..T, ‖Hn n s - G s‖ :=
    intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _
  have hHn' : ∫ s in (0 : ℝ)..T, ‖Hn n s‖ ≤ (∫ s in (0 : ℝ)..T, ‖Hn n s - G s‖) + c := by
    rw [← intervalIntegral.integral_add hd hG.norm]
    refine intervalIntegral.integral_mono_on hT (hHn n).norm (hd.add hG.norm) fun s _ => ?_
    calc ‖Hn n s‖ = ‖(Hn n s - G s) + G s‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  refine (norm_dysonExp_sub_le hT (hHn n) hG).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) he0)
  linarith

/-- **Stability of the evolution of `H_S + H_B + ∑_a H_a` under `L¹` convergence** of the
Hamiltonian of the bath and of the coupling terms. -/
theorem tendsto_dysonExp_add_sum {ι : Type*} [Fintype ι] {S B : ℝ → A} {h : ι → ℝ → A}
    {Bn : ℕ → ℝ → A} {hn : ℕ → ι → ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hS : IntervalIntegrable S volume 0 T) (hB : IntervalIntegrable B volume 0 T)
    (hh : ∀ a, IntervalIntegrable (h a) volume 0 T)
    (hBn : ∀ n, IntervalIntegrable (Bn n) volume 0 T)
    (hhn : ∀ n a, IntervalIntegrable (hn n a) volume 0 T)
    (hBl : Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖Bn n s - B s‖) Filter.atTop (nhds 0))
    (hhl : ∀ a, Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖hn n a s - h a s‖) Filter.atTop
      (nhds 0)) :
    Filter.Tendsto (fun n => dysonExp (fun s => S s + Bn n s + ∑ a, hn n a s) T) Filter.atTop
      (nhds (dysonExp (fun s => S s + B s + ∑ a, h a s) T)) := by
  have hG := (hS.add hB).add (intervalIntegrable_sum hh)
  have hHn := fun n => (hS.add (hBn n)).add (intervalIntegrable_sum (hhn n))
  refine tendsto_dysonExp_of_tendsto_integral hT hHn hG ?_
  have hlim : Filter.Tendsto (fun n => (∫ s in (0 : ℝ)..T, ‖Bn n s - B s‖) +
      ∑ a, ∫ s in (0 : ℝ)..T, ‖hn n a s - h a s‖) Filter.atTop (nhds 0) := by
    simpa using hBl.add (tendsto_finsetSum univ fun a _ => hhl a)
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _)
    (fun n => ?_) hlim
  have hdB := ((hBn n).sub hB).norm
  have hdh : ∀ a, IntervalIntegrable (fun s => ‖hn n a s - h a s‖) volume 0 T := fun a =>
    ((hhn n a).sub (hh a)).norm
  rw [← intervalIntegral.integral_finsetSum fun a _ => hdh a,
    ← intervalIntegral.integral_add hdB (intervalIntegrable_sum hdh)]
  refine intervalIntegral.integral_mono_on hT ((hHn n).sub hG).norm
    (hdB.add (intervalIntegrable_sum hdh)) fun s _ => ?_
  calc ‖S s + Bn n s + ∑ a, hn n a s - (S s + B s + ∑ a, h a s)‖
      = ‖(Bn n s - B s) + ∑ a, (hn n a s - h a s)‖ := by rw [sum_sub_distrib]; congr 1; abel
    _ ≤ ‖Bn n s - B s‖ + ∑ a, ‖hn n a s - h a s‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))

end Stability

end NonMarkovianModel

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- **The evolution of a Hamiltonian model is the Dyson series** of `H_S + H_B + H_SB` over the
`steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg D.L D.Q) H) with hA | hA
  · exact Subsingleton.elim _ _
  have h : IsStepwiseContinuous (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps :=
    (M.HS_stepwise.add M.HB_stepwise).add (IsStepwiseContinuous.sum M.hSB_stepwise)
  exact (dysonExp_eq_tprod_timeOrderedExp (H := fun s => M.HS s + M.HB s + ∑ a, M.hSB a s)
    (D := M.steps) fun j hj => h j hj).symm

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model** (Definition 15.2
with no regularity in time): the Hamiltonian of the bath and the coupling terms of `M` are
replaced by Bochner integrable ones, with the same locations of the coupling terms. -/
structure Noise (M : HamModel D H r) where
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (M.steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (M.steps : ℝ))
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < M.steps, ∀ a l, M.cloc j a = some l →
    ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc D.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < M.steps, ∀ a, M.cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace Noise

variable {M} (N : M.Noise)

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`: the
Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H :=
  dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps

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
  rw [evolution, ← sum_regW M.HS N.HB N.hSB M.cloc M.steps, h]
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
  dysonExp_mem_unitary _ ((M.HS_stepwise.intervalIntegrable.add N.intervalIntegrable_HB).add
    (intervalIntegrable_sum N.intervalIntegrable_hSB)) fun s _ =>
      ((M.HS_isSelfAdjoint s).add (N.HB_isSelfAdjoint s)).add
        (isSelfAdjoint_sum _ fun a _ => N.hSB_isSelfAdjoint a s)

/-- **The evolution with an integrable bath Hamiltonian and coupling is a limit of evolutions of
Hamiltonian models** with the same schedule, the same terms of the system Hamiltonian, the same
locations of the coupling terms and the same bound `η` on the coupling terms. -/
theorem exists_tendsto_evolution {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → HamModel D H r,
      (∀ n, (M' n).steps = M.steps ∧ (M' n).time = M.time ∧ (M' n).k = M.k ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Filter.Tendsto (fun n => (M' n).evolution) Filter.atTop (nhds N.evolution) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  let K : Finset D.Q → Submodule ℝ (CoherentTower.Op (Cfg D.L D.Q) H) := fun S =>
    (qloc D.L H S).toSubmodule.restrictScalars ℝ
  have hK : ∀ S, IsClosed (K S : Set (CoherentTower.Op (Cfg D.L D.Q) H)) := fun S =>
    isClosed_qloc S
  have hbot : IsClosed ((⊥ : Submodule ℝ (CoherentTower.Op (Cfg D.L D.Q) H)) :
      Set (CoherentTower.Op (Cfg D.L D.Q) H)) := by
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  let M' : ℕ → HamModel D H r := fun n =>
    { M with
      HB := stepAverage N.HB M.steps n
      HB_isSelfAdjoint := isSelfAdjoint_stepAverage n fun s _ => N.HB_isSelfAdjoint s
      HB_mem := stepAverage_mem (K := K ∅) (hK ∅) n fun s _ => N.HB_mem s
      HB_stepwise := isStepwiseContinuous_stepAverage N.HB_integrable n
      hSB := fun a => stepAverage (N.hSB a) M.steps n
      hSB_isSelfAdjoint := fun a =>
        isSelfAdjoint_stepAverage n fun s _ => N.hSB_isSelfAdjoint a s
      hSB_stepwise := fun a => isStepwiseContinuous_stepAverage (N.hSB_integrable a) n
      cloc_some := fun j hj a l hl => by
        obtain ⟨x, hx, hxl, ht, hmem⟩ := N.cloc_some j hj a l hl
        exact ⟨x, hx, hxl, ht, fun s hs =>
          stepAverage_mem_step (K := K (opSupp x.2)) (hK _) n hmem hs⟩
      cloc_none := fun j hj a ha s hs => (Submodule.mem_bot ℝ).1
        (stepAverage_mem_step hbot n (fun s hs => (Submodule.mem_bot ℝ).2
          (N.cloc_none j hj a ha s hs)) hs) }
  refine ⟨M', fun n => ⟨rfl, rfl, rfl, rfl, fun a s _ =>
    norm_stepAverage_le n hη0 (fun s hs => hη a s (Set.Ico_subset_Icc_self hs)) s⟩, ?_⟩
  have hev : ∀ n, (M' n).evolution = dysonExp (fun s => M.HS s + stepAverage N.HB M.steps n s +
      ∑ a, stepAverage (N.hSB a) M.steps n s) M.steps := fun n => (M' n).evolution_eq_dysonExp
  simp only [hev]
  rcases subsingleton_or_nontrivial (CoherentTower.Op (Cfg D.L D.Q) H) with hA | hA
  · simp only [Subsingleton.elim _ N.evolution]
    exact tendsto_const_nhds
  exact tendsto_dysonExp_add_sum (Nat.cast_nonneg _) M.HS_stepwise.intervalIntegrable
    N.intervalIntegrable_HB N.intervalIntegrable_hSB
    (fun n => intervalIntegrable_stepAverage N.HB_integrable n)
    (fun n a => intervalIntegrable_stepAverage (N.hSB_integrable a) n)
    (tendsto_integral_norm_stepAverage_sub N.HB_integrable)
    fun a => tendsto_integral_norm_stepAverage_sub (N.hSB_integrable a)

/-- **A closed condition on the evolution that holds for all Hamiltonian models with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel D H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := N.exists_tendsto_evolution hη
  exact hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n =>
    h (M' n) (h1 n).1 (h1 n).2.1 (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

end Noise

/-- The bath Hamiltonian and the coupling of a Hamiltonian model are integrable: a model is its
own noise, with the same evolution. -/
theorem exists_noise_eq : ∃ N : M.Noise, N.HB = M.HB ∧ N.hSB = M.hSB ∧
    N.evolution = M.evolution :=
  ⟨{ HB := M.HB
     HB_isSelfAdjoint := M.HB_isSelfAdjoint
     HB_mem := M.HB_mem
     HB_integrable := M.HB_stepwise.integrableOn
     hSB := M.hSB
     hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
     hSB_integrable := fun a => (M.hSB_stepwise a).integrableOn
     cloc_some := M.cloc_some
     cloc_none := M.cloc_none }, rfl, rfl, M.evolution_eq_dysonExp.symm⟩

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
