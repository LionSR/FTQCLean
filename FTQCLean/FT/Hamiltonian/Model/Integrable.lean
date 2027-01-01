/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.Limit

/-!
# Integrable terms on the data of any circuit

Definition 15.2 (p. 308) lets the terms of the Hamiltonian vary in time and states no regularity.
By `HamNoise.HamModel.IsRegular.tendsto_evolution_average` a model with integrable terms is a limit
of models whose terms are continuous during each time step, if the terms of the system Hamiltonian
are limits of continuous ones with the same evolution over the step. This file gives such terms on
the data of any circuit whose allowed terms at a location form a `*`-subalgebra of matrices, as for
the circuits over an alphabet of gates, where all matrices on the systems of the location are
allowed.

## Main statements

* `QHam.exists_continuous_cellDyson_eq`: the approximation of a term of the system Hamiltonian.
* `HamNoise.HamModel.IsRegular.exists_tendsto_evolution_of_isTerm`: **the approximation of a
  model**; `HamNoise.HamModel.IsRegular.exists_tendsto_dysonExp_of_isTerm`: the same with any
  coupling terms.
* `HamNoise.HamModel.IsRegular.evolution_mem_of_isClosed_of_isTerm`: closed conditions on the
  evolution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), the proof of Lemma 15.6 and the remark after eq. (15.43)
(pp. 309-310).
-/

open Matrix Finset MeasureTheory Filter Topology

namespace QHam

open NonMarkovianModel NonMarkovianLimit

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- An entry of a matrix is bounded by the norm of its operator. -/
theorem norm_entry_le_toEuclideanCLM (N : Matrix Y Y ℂ) (a b : Y) :
    ‖N a b‖ ≤ ‖toEuclideanCLM (n := Y) (𝕜 := ℂ) N‖ := by
  have h := (toEuclideanCLM (n := Y) (𝕜 := ℂ) N).le_opNorm (EuclideanSpace.single b 1)
  rw [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ a).trans h)
  simp

/-- **The approximation of an integrable term by continuous ones with the same evolution**: let
`k s` be Hermitian matrices of a `*`-subalgebra, with entries integrable on `[0, 1]`. There are
Hermitian matrices `kn n s` of the subalgebra, continuous in `s`, whose evolution over the step is
that of `k`, with `∫₀¹ |kn n s a b - k s a b| ds → 0` for all entries. -/
theorem exists_continuous_cellDyson_eq (S : StarSubalgebra ℂ (Matrix Y Y ℂ))
    {k : ℝ → Matrix Y Y ℂ} (hk : ∀ s, (k s).IsHermitian)
    (hint : ∀ a b, IntegrableOn (fun s => k s a b) (Set.Icc 0 1)) (hS : ∀ s, k s ∈ S) :
    ∃ kn : ℕ → ℝ → Matrix Y Y ℂ, (∀ n s, (kn n s).IsHermitian) ∧
      (∀ n, ContinuousOn (kn n) (Set.Icc 0 1)) ∧ (∀ n s, kn n s ∈ S) ∧
      (∀ n, cellDyson (kn n) = cellDyson k) ∧
      ∀ a b, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖kn n s a b - k s a b‖) atTop (𝓝 0) := by
  let e : Matrix Y Y ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) :=
    toEuclideanCLM (n := Y) (𝕜 := ℂ)
  have hc : IsClosed (S.map e.toStarAlgHom : Set (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y)) :=
    Submodule.isClosed_of_finiteDimensional (S.map e.toStarAlgHom).toSubalgebra.toSubmodule
  have hei := integrableOn_of_entries e.toAlgEquiv.toLinearMap hint
  obtain ⟨Xn, hsa, hXc, hXS, hU, hL⟩ := exists_continuous_tendsto_dysonExp_eq hc hei
    (fun s => (hk s).isSelfAdjoint.map e) fun s => ⟨k s, hS s, rfl⟩
  have he : ∀ n s, e (e.symm (Xn n s)) = Xn n s := fun n s => e.apply_symm_apply _
  have hcont : ∀ n, ContinuousOn (fun s => e.symm (Xn n s)) (Set.Icc 0 1) := fun n =>
    (LinearMap.continuous_of_finiteDimensional
      e.symm.toAlgEquiv.toLinearMap).comp_continuousOn (hXc n)
  have hII : ∀ {E : Type} [NormedAddCommGroup E] {f : ℝ → E}, IntegrableOn f (Set.Icc 0 1) →
      IntervalIntegrable f volume 0 1 := fun hf =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hf
  refine ⟨fun n s => e.symm (Xn n s), fun n s => (hsa n s).map e.symm, hcont, fun n s => ?_,
    fun n => ?_, fun a b => ?_⟩
  · obtain ⟨N, hN, h⟩ := hXS n s
    change e.symm (Xn n s) ∈ S
    rw [← h]
    exact (e.symm_apply_apply N).symm ▸ hN
  · change e.symm (dysonExp (fun s => e (e.symm (Xn n s))) 1) = _
    simp only [he]
    exact congrArg e.symm (hU n)
  · refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) (fun n => ?_) hL
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hII ((continuous_apply_apply a b).comp_continuousOn (hcont n)).integrableOn_Icc).sub
        (hII (hint a b))).norm ((hII (hXc n).integrableOn_Icc).sub (hII hei)).norm fun s _ => ?_
    refine (norm_entry_le_toEuclideanCLM (e.symm (Xn n s) - k s) a b).trans (le_of_eq ?_)
    change ‖e (e.symm (Xn n s) - k s)‖ = ‖Xn n s - e (k s)‖
    rw [map_sub, he]

end QHam

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {I : Interface} {M : HamModel I H r}

/-- **A model with integrable terms is a limit of models with terms continuous during each time
step**, with the same schedule and the same locations of the coupling terms, for any coupling terms
`V`: the coupling terms are averaged over short windows (`NonMarkovianLimit.stepAverage`), and the
evolutions with the averages of `V` converge to the evolution with `V`. The matrices allowed as a
term of the system Hamiltonian at a location are those of a `*`-subalgebra. -/
theorem IsRegular.exists_tendsto_dysonExp_of_isTerm (hM : M.IsRegular)
    (hI : ∀ l, ∃ S : StarSubalgebra ℂ (Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ),
      ∀ N, I.IsTerm l N ↔ N ∈ S) :
    ∃ M' : ℕ → HamModel I H r,
      (∀ n, (M' n).IsStepwise ∧ (M' n).steps = M.steps ∧ (M' n).time = M.time ∧
        (M' n).cloc = M.cloc ∧ ∀ a, (M' n).hSB a = stepAverage (M.hSB a) M.steps n) ∧
      ∀ {r' : ℕ} {V : Fin r' → ℝ → CoherentTower.Op I.X H},
        (∀ a, IntegrableOn (V a) (Set.Icc 0 (M.steps : ℝ))) →
        Tendsto (fun n => dysonExp (fun s => (M' n).HS s + matB 1 ((M' n).HB s) +
          ∑ a, stepAverage (V a) M.steps n s) M.steps) atTop
          (𝓝 (dysonExp (fun s => M.HS s + matB 1 (M.HB s) + ∑ a, V a s) M.steps)) := by
  choose S hS using hI
  choose kn h1 h2 h3 h4 h5 using fun l p => exists_continuous_cellDyson_eq (S l)
    (M.k_isHermitian l p) (hM.k_integrable l p) fun s => (hS l _).1 (M.k_isTerm l p s)
  have hst := fun n => hM.isStepwise_average (h1 := fun l p => h1 l p n)
    (h3 := fun l p s => (hS l _).2 (h3 l p n s)) (h4 := fun l p => h4 l p n)
    (fun l p => h2 l p n) n
  exact ⟨_, fun n => ⟨hst n, rfl, rfl, rfl, fun _ => rfl⟩, fun hV => hM.tendsto_dysonExp
    (fun n => (hst n).isRegular) (fun _ => rfl) (fun _ => rfl) h5
    (tendsto_integral_norm_stepAverage_sub hM.HB_integrable) hV
    (fun n a => (isStepwiseContinuous_stepAverage (hV a) n).integrableOn)
    fun a => tendsto_integral_norm_stepAverage_sub (hV a)⟩

/-- **The evolution of a model with integrable terms is a limit of evolutions of models with terms
continuous during each time step**, with the same schedule, the same locations of the coupling terms
and the same bound `η` on the coupling terms. The matrices allowed as a term of the system
Hamiltonian at a location are those of a `*`-subalgebra. -/
theorem IsRegular.exists_tendsto_evolution_of_isTerm (hM : M.IsRegular)
    (hI : ∀ l, ∃ S : StarSubalgebra ℂ (Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ),
      ∀ N, I.IsTerm l N ↔ N ∈ S)
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → HamModel I H r,
      (∀ n, (M' n).IsStepwise ∧ (M' n).steps = M.steps ∧ (M' n).time = M.time ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Tendsto (fun n => (M' n).evolution) atTop (𝓝 M.evolution) := by
  obtain ⟨M', h1, h2⟩ := hM.exists_tendsto_dysonExp_of_isTerm hI
  refine ⟨M', fun n => ⟨(h1 n).1, (h1 n).2.1, (h1 n).2.2.1, (h1 n).2.2.2.1, fun a s _ => ?_⟩, ?_⟩
  · rw [(h1 n).2.2.2.2 a]
    exact norm_stepAverage_le n ((norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩))
      (fun s hs => hη a s (Set.Ico_subset_Icc_self hs)) s
  · refine (h2 hM.hSB_integrable).congr fun n => ?_
    simp only [evolution, (h1 n).2.1, (h1 n).2.2.2.2]

/-- **A closed condition on the evolution that holds for all models with terms continuous during
each time step**, with the schedule and the locations of the coupling terms of `M` and coupling
terms of norm at most `η`, holds for `M`. -/
theorem IsRegular.evolution_mem_of_isClosed_of_isTerm (hM : M.IsRegular)
    (hI : ∀ l, ∃ S : StarSubalgebra ℂ (Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ),
      ∀ N, I.IsTerm l N ↔ N ∈ S)
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op I.X H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel I H r, M'.IsStepwise → M'.steps = M.steps → M'.time = M.time →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
        M'.evolution ∈ S) : M.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := hM.exists_tendsto_evolution_of_isTerm hI hη
  exact hS.mem_of_tendsto h2 (Eventually.of_forall fun n => h (M' n) (h1 n).1 (h1 n).2.1
    (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

end HamModel

end HamNoise
