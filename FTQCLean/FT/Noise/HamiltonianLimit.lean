/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegAllGenerator
import FTQCLean.FT.Noise.HamiltonianClifford

/-!
# Hamiltonian models with integrable terms as limits of models with continuous terms

Definition 15.2 (p. 308) lets every term of the Hamiltonian vary in time and states no regularity.
The evolution of a model of the Hamiltonian noise (`HamNoise.HamModel`) with integrable terms is a
limit of evolutions of models with terms continuous during each time step, with the same schedule,
the same locations of the coupling terms and the same bound on the coupling terms: the
Hamiltonian of the bath and the coupling terms are averaged over short windows, and the terms of
the system Hamiltonian are replaced by continuous terms with the same evolution over the step.
So a bound on the final state that is closed under limits and holds for all models with continuous
terms holds for all models with integrable terms. The argument is given once, for the data of any
circuit, and is used for circuits without control and with classical feed-forward.

## Main definitions

* `HamNoise.HamModel.average`: the averages of a model over short windows.
* `HamNoise.HamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model.

## Main statements

* `NonMarkovianModel.tendsto_dysonExp_add_sum`: the evolution of `H_S + H_B + ∑_a H_a` is
  continuous in the terms for the `L¹` norm.
* `QHam.exists_continuous_generator_entries`: an integrable term is a limit of continuous terms
  with the same evolution, in terms of the entries of the matrices.
* `HamNoise.HamModel.IsRegular.tendsto_evolution`: the evolution is continuous in the terms of the
  model for the `L¹` norm.
* `HamNoise.HamModel.IsRegular.tendsto_evolution_average`: the limit for a given approximation of
  the terms of the system Hamiltonian.
* `HamNoise.HamModel.IsRegular.exists_tendsto_evolution`: the limit for the circuits on register
  and qubits.
* `HamNoise.HamModel.IsRegular.evolution_mem_of_isClosed`,
  `HamNoise.HamModel.IsRegular.evolution_mem_of_isClosed_of_continuousOn`: closed conditions on the
  evolution.
* `HamNoise.HamModel.exists_noise`: every integrable bath Hamiltonian and coupling that acts at the
  locations gives such a noise.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), the proof of Lemma 15.6 (p. 309, eq. (15.43) and the
remark on terms that do not vary smoothly).
-/

open Matrix Finset MeasureTheory Filter Topology

namespace NonMarkovianModel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **Stability of the evolution of `H_S + H_B + ∑_a H_a` under `L¹` convergence** of the
Hamiltonians of the system and of the bath and of the coupling terms. -/
theorem tendsto_dysonExp_add_sum {ι : Type*} [Fintype ι] {S B : ℝ → A} {h : ι → ℝ → A}
    {Sn Bn : ℕ → ℝ → A} {hn : ℕ → ι → ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hS : IntervalIntegrable S volume 0 T) (hB : IntervalIntegrable B volume 0 T)
    (hh : ∀ a, IntervalIntegrable (h a) volume 0 T)
    (hSn : ∀ n, IntervalIntegrable (Sn n) volume 0 T)
    (hBn : ∀ n, IntervalIntegrable (Bn n) volume 0 T)
    (hhn : ∀ n a, IntervalIntegrable (hn n a) volume 0 T)
    (hSl : Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖Sn n s - S s‖) atTop (𝓝 0))
    (hBl : Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖Bn n s - B s‖) atTop (𝓝 0))
    (hhl : ∀ a, Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖hn n a s - h a s‖) atTop (𝓝 0)) :
    Tendsto (fun n => dysonExp (fun s => Sn n s + Bn n s + ∑ a, hn n a s) T) atTop
      (𝓝 (dysonExp (fun s => S s + B s + ∑ a, h a s) T)) := by
  have hG := (hS.add hB).add (intervalIntegrable_sum hh)
  have hHn := fun n => ((hSn n).add (hBn n)).add (intervalIntegrable_sum (hhn n))
  refine tendsto_dysonExp_of_tendsto_integral_norm_sub hT (Eventually.of_forall hHn) hG ?_
  have hlim : Tendsto (fun n => (∫ s in (0 : ℝ)..T, ‖Sn n s - S s‖) +
      (∫ s in (0 : ℝ)..T, ‖Bn n s - B s‖) +
        ∑ a, ∫ s in (0 : ℝ)..T, ‖hn n a s - h a s‖) atTop (𝓝 0) := by
    simpa using (hSl.add hBl).add (tendsto_finsetSum univ fun a _ => hhl a)
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _)
    (fun n => ?_) hlim
  have hdS := ((hSn n).sub hS).norm
  have hdB := ((hBn n).sub hB).norm
  have hdh : ∀ a, IntervalIntegrable (fun s => ‖hn n a s - h a s‖) volume 0 T := fun a =>
    ((hhn n a).sub (hh a)).norm
  rw [← intervalIntegral.integral_finsetSum fun a _ => hdh a,
    ← intervalIntegral.integral_add hdS hdB,
    ← intervalIntegral.integral_add (hdS.add hdB) (intervalIntegrable_sum hdh)]
  refine intervalIntegral.integral_mono_on hT ((hHn n).sub hG).norm
    ((hdS.add hdB).add (intervalIntegrable_sum hdh)) fun s _ => ?_
  calc ‖Sn n s + Bn n s + ∑ a, hn n a s - (S s + B s + ∑ a, h a s)‖
      = ‖(Sn n s - S s) + (Bn n s - B s) + ∑ a, (hn n a s - h a s)‖ := by
        rw [sum_sub_distrib]; congr 1; abel
    _ ≤ ‖Sn n s - S s‖ + ‖Bn n s - B s‖ + ∑ a, ‖hn n a s - h a s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))

end NonMarkovianModel

namespace QHam

open QCoh CoherentTower NonMarkovianModel NonMarkovianLimit

/-- **`L¹` convergence from the entries**: a linear image of matrices whose entries tend to zero in
`L¹` tends to zero in `L¹`. -/
theorem tendsto_integral_norm_of_entries {X : Type} [Finite X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : Matrix X X ℂ →ₗ[ℂ] E)
    {N : ℕ → ℝ → Matrix X X ℂ} (hN : ∀ n x y, IntegrableOn (fun s => N n s x y) (Set.Icc 0 1))
    (h : ∀ x y, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖N n s x y‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖φ (N n s)‖) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite X
  have hφ : ∀ M : Matrix X X ℂ,
      ‖φ M‖ ≤ ∑ c : X × X, ‖M c.1 c.2‖ * ‖φ (Matrix.single c.1 c.2 1)‖ := fun M => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    rw [Fintype.sum_prod_type]
    simp only [map_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (sum_le_sum fun y _ => ?_))
    rw [← norm_smul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hII : ∀ {f : ℝ → ℂ}, IntegrableOn f (Set.Icc 0 1) → IntervalIntegrable f volume 0 1 :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hf
  have hi : ∀ n (c : X × X), IntervalIntegrable
      (fun s => ‖N n s c.1 c.2‖ * ‖φ (Matrix.single c.1 c.2 1)‖) volume 0 1 := fun n c =>
    (hII (hN n c.1 c.2)).norm.mul_const _
  have hlim : Tendsto (fun n => ∑ c : X × X, (∫ s in (0 : ℝ)..1, ‖N n s c.1 c.2‖) *
      ‖φ (Matrix.single c.1 c.2 1)‖) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun (c : X × X) _ =>
      (h c.1 c.2).mul_const ‖φ (Matrix.single c.1 c.2 1)‖
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
    fun _ _ => norm_nonneg _) (fun n => ?_) hlim
  simp only [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_finsetSum fun c _ => hi n c]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (integrableOn_of_entries φ (hN n))).norm (intervalIntegrable_sum (hi n)) fun s _ => hφ _

section Cells

variable {L Q : Type} [Fintype Q] [DecidableEq Q]

/-- The entries of a matrix on a cell and the qubits are bounded by the norm of its operator. -/
theorem norm_apply_le_norm_cellMat [Fintype L] [DecidableEq L] (l : L)
    (m : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)
    (c c' : Bool × (Q → F2)) :
    ‖m c c'‖ ≤ ‖(cellMat l m : CoherentTower.Op (Cfg L Q) ℂ)‖ := by
  let p : Bool × (Q → F2) → Cfg L Q := fun c => (Function.update (fun _ => false) l c.1, c.2)
  have h1 : cellMat (H := ℂ) l m (injP (p c') 1) (p c) = m c c' := by
    have h := DFunLike.congr_fun (ent_cellMat (H := ℂ) l m (p c) (p c')) 1
    rw [ent_apply] at h
    rw [h]
    simp [p]
  have h2 : ‖injP (p c') (1 : ℂ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [injP_apply, apply_ite]
  rw [← h1]
  refine (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq ?_)
  rw [h2, mul_one]

/-- **An integrable term of the system Hamiltonian is a limit in `L¹` of continuous terms with the
same evolution over the step** (`QHam.exists_continuous_generator_tendsto`), in terms of the entries
of the matrices. -/
theorem exists_continuous_generator_entries [Finite L] (l : L) (S : Finset Q)
    {k : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hk : ∀ s, (k s).IsHermitian)
    (hint : ∀ a b, IntegrableOn (fun s => k s a b) (Set.Icc 0 1))
    (hloc : ∀ s b b', IsLocalMat S (cellBlock (k s) b b')) :
    ∃ kn : ℕ → ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ,
      (∀ n s, (kn n s).IsHermitian) ∧ (∀ n, ContinuousOn (kn n) (Set.Icc 0 1)) ∧
      (∀ n s b b', IsLocalMat S (cellBlock (kn n s) b b')) ∧
      (∀ n, cellDyson (kn n) = cellDyson k) ∧
      ∀ a b, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖kn n s a b - k s a b‖) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite L
  obtain ⟨kn, h1, h2, h3, h4, h5⟩ :=
    exists_continuous_generator_tendsto (H := ℂ) l S hk hint hloc
  have hkn : ∀ n a b, IntegrableOn (fun s => kn n s a b) (Set.Icc 0 1) := fun n a b =>
    ((continuous_apply_apply a b).comp_continuousOn (h2 n)).integrableOn_Icc
  have hII : ∀ {E : Type} [NormedAddCommGroup E] {f : ℝ → E}, IntegrableOn f (Set.Icc 0 1) →
      IntervalIntegrable f volume 0 1 := fun hf =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hf
  refine ⟨kn, h1, h2, h3, fun n => ?_, fun a b => ?_⟩
  · have h := h4 n
    rw [HamNoise.timeOrderedExp_cellMat l (h2 n), HamNoise.dysonExp_cellMat l (hkn n),
      HamNoise.dysonExp_cellMat l hint] at h
    obtain ⟨R, -, hR⟩ := exists_continuous_leftInverse_cellMat (H := ℂ) (Q := Q) l
    rw [← hR (cellDyson (kn n)), h, hR]
  · refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) (fun n => ?_) h5
    have hsub : ∀ s, (cellMat l (kn n s - k s) : CoherentTower.Op (Cfg L Q) ℂ) =
        cellMat l (kn n s) - cellMat l (k s) := fun s => by
      rw [sub_eq_add_neg, cellMat_add, ← neg_one_smul ℂ (k s), cellMat_smul, neg_one_smul,
        ← sub_eq_add_neg]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hII (hkn n a b)).sub (hII (hint a b))).norm
      ((hII (integrableOn_cellMat l (hkn n))).sub (hII (integrableOn_cellMat l hint))).norm
      fun s _ => ?_
    rw [← hsub]
    exact norm_apply_le_norm_cellMat l (kn n s - k s) a b

end Cells

end QHam

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit QFF

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}

section General

variable {I : Interface} {M : HamModel I H r}

variable (M) in
/-- **The averages of a model over short windows**: the model with given terms `kn` of the system
Hamiltonian, with the evolution of those of `M` over the step, in which the Hamiltonian of the bath
and the coupling terms are averaged over windows of a length that tends to zero with `n`
(`NonMarkovianLimit.stepAverage`). -/
noncomputable def average (kn : ∀ l, I.P l → ℝ → Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ)
    (h1 : ∀ l p s, (kn l p s).IsHermitian) (h3 : ∀ l p s, I.IsTerm l (kn l p s))
    (h4 : ∀ l p, cellDyson (kn l p) = cellDyson (M.k l p)) (n : ℕ) : HamModel I H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  causal := M.causal
  k := kn
  k_isHermitian := h1
  k_isTerm := h3
  k_ideal l p a x y := by rw [h4 l p]; exact M.k_ideal l p a x y
  HB := stepAverage M.HB M.steps n
  HB_isSelfAdjoint := isSelfAdjoint_stepAverage n fun s _ => M.HB_isSelfAdjoint s
  hSB a := stepAverage (M.hSB a) M.steps n
  hSB_isSelfAdjoint a := isSelfAdjoint_stepAverage n fun s _ => M.hSB_isSelfAdjoint a s
  cloc := M.cloc
  cloc_some j hj a l hl := ⟨(M.cloc_some j hj a l hl).1, fun _ hs =>
    stepAverage_mem_step (K := (tensAlg H (I.coup M.time l)).toSubmodule.restrictScalars ℝ)
      (isClosed_tensAlg _) n (M.cloc_some j hj a l hl).2 hs⟩
  cloc_none j hj a ha s hs := by
    have hbot : IsClosed ((⊥ : Submodule ℝ (CoherentTower.Op I.X H)) :
        Set (CoherentTower.Op I.X H)) := by
      rw [Submodule.bot_coe]
      exact isClosed_singleton
    exact (Submodule.mem_bot ℝ).1 (stepAverage_mem_step hbot n (fun s hs =>
      (Submodule.mem_bot ℝ).2 (M.cloc_none j hj a ha s hs)) hs)

section Average

variable {kn : ∀ l, I.P l → ℝ → Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ}
  {h1 : ∀ l p s, (kn l p s).IsHermitian} {h3 : ∀ l p s, I.IsTerm l (kn l p s)}
  {h4 : ∀ l p, cellDyson (kn l p) = cellDyson (M.k l p)}

/-- The averages of a model with integrable terms are continuous during each time step, if the given
terms of the system Hamiltonian are. -/
theorem IsRegular.isStepwise_average (hM : M.IsRegular)
    (h2 : ∀ l p, ContinuousOn (kn l p) (Set.Icc 0 1)) (n : ℕ) :
    (M.average kn h1 h3 h4 n).IsStepwise where
  k_continuousOn := h2
  HB_stepwise := isStepwiseContinuous_stepAverage hM.HB_integrable n
  hSB_stepwise a := isStepwiseContinuous_stepAverage (hM.hSB_integrable a) n

/-- The averages of a model keep a bound on the coupling terms. -/
theorem norm_hSB_average_le {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (n : ℕ) (a : Fin (r + 1)) (s : ℝ) : ‖(M.average kn h1 h3 h4 n).hSB a s‖ ≤ η :=
  norm_stepAverage_le n ((norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩))
    (fun s hs => hη a s (Set.Ico_subset_Icc_self hs)) s

end Average

section Limit

variable {kn : ℕ → ∀ l, I.P l → ℝ → Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ}
  {h1 : ∀ n l p s, (kn n l p s).IsHermitian} {h3 : ∀ n l p s, I.IsTerm l (kn n l p s)}
  {h4 : ∀ n l p, cellDyson (kn n l p) = cellDyson (M.k l p)}

/-- **`L¹` convergence of the system Hamiltonians** from that of the entries of the terms. -/
theorem IsRegular.tendsto_HS (hM : M.IsRegular) {M' : ℕ → HamModel I H r}
    (hM' : ∀ n, (M' n).IsRegular) (ht : ∀ n, (M' n).time = M.time)
    (h : ∀ l p a b, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖(M' n).k l p s a b - M.k l p s a b‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..M.steps, ‖(M' n).HS s - M.HS s‖) atTop (𝓝 0) := by
  have hc : ∀ n l, I.cell (M' n).time l = I.cell M.time l := fun n l => by rw [ht n]
  have hd : ∀ n l x y, IntegrableOn (fun s => ((M' n).term l s - M.term l s) x y)
      (Set.Icc 0 1) := fun n l x y =>
    (Cell.integrableOn_op _ (fun p => (hM' n).k_integrable l p) x y).sub
      (Cell.integrableOn_op _ (fun p => hM.k_integrable l p) x y)
  refine tendsto_integral_norm_sub_of_steps (fun j => univ.filter fun l => M.time l = j)
    (φ := fun n l s => matA I.X H ((M' n).term l s - M.term l s)) (fun n l =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
        (integrableOn_of_entries (matA I.X H).toLinearMap (hd n l))) (fun n j _ s hs => ?_)
    fun l => tendsto_integral_norm_of_entries (matA I.X H).toLinearMap (fun n => hd n l)
      fun x y => ?_
  · rw [(M' n).HS_add j hs, M.HS_add j hs, ht n, ← sum_sub_distrib]
    exact sum_congr rfl fun l _ => (map_sub (matA I.X H) _ _).symm
  · simp only [Matrix.sub_apply, term, hc, Cell.op_apply]
    split_ifs
    · exact h l _ _ _
    · simp

/-- **Stability of the evolution of a model**: models with the time steps and the schedule of `M`
whose terms converge to those of `M` in `L¹` have evolutions that converge to that of `M`. -/
theorem IsRegular.tendsto_evolution (hM : M.IsRegular) {M' : ℕ → HamModel I H r}
    (hM' : ∀ n, (M' n).IsRegular) (hs : ∀ n, (M' n).steps = M.steps)
    (ht : ∀ n, (M' n).time = M.time)
    (h : ∀ l p a b, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖(M' n).k l p s a b - M.k l p s a b‖)
      atTop (𝓝 0))
    (hB : Tendsto (fun n => ∫ s in (0 : ℝ)..M.steps, ‖(M' n).HB s - M.HB s‖) atTop (𝓝 0))
    (hSB : ∀ a, Tendsto (fun n => ∫ s in (0 : ℝ)..M.steps, ‖(M' n).hSB a s - M.hSB a s‖) atTop
      (𝓝 0)) :
    Tendsto (fun n => (M' n).evolution) atTop (𝓝 M.evolution) := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · simp only [Subsingleton.elim _ M.evolution]
    exact tendsto_const_nhds
  have hII : ∀ {E : Type _} [NormedAddCommGroup E] {f : ℝ → E},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  have hBr : ∀ n, IntegrableOn (M' n).HB (Set.Icc 0 (M.steps : ℝ)) := fun n =>
    hs n ▸ (hM' n).HB_integrable
  have hBi := hII (integrableOn_matB_one (X := I.X) hM.HB_integrable)
  have hBn := fun n => hII (integrableOn_matB_one (X := I.X) (hBr n))
  simp only [evolution, hs]
  refine tendsto_dysonExp_add_sum (Nat.cast_nonneg _) hM.intervalIntegrable_HS hBi
    (fun a => hII (hM.hSB_integrable a)) (fun n => hs n ▸ (hM' n).intervalIntegrable_HS) hBn
    (fun n a => hII (hs n ▸ (hM' n).hSB_integrable a)) (hM.tendsto_HS hM' ht h) ?_ hSB
  let ψ : (H →L[ℂ] H) →L[ℂ] CoherentTower.Op I.X H :=
    ⟨⟨⟨matB 1, matB_add_right 1⟩, fun c E => matB_smul_right c 1 E⟩, continuous_matB_right 1⟩
  have h0 := hB.const_mul ‖ψ‖
  rw [mul_zero] at h0
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (Nat.cast_nonneg _)
    fun _ _ => norm_nonneg _) (fun n => ?_) h0
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (Nat.cast_nonneg _) ((hBn n).sub hBi).norm
    (((hII (hBr n)).sub (hII hM.HB_integrable)).norm.const_mul _) fun s _ => ?_
  have hsub : ψ ((M' n).HB s - M.HB s) = matB 1 ((M' n).HB s) - matB 1 (M.HB s) :=
    map_sub ψ ((M' n).HB s) (M.HB s)
  rw [← hsub]
  exact ψ.le_opNorm _

/-- **The evolution of a model with integrable terms is the limit of the evolutions of its
averages**, for terms `kn n` of the system Hamiltonian, continuous during the step, with the
evolution of those of the model, that converge to them in `L¹`. -/
theorem IsRegular.tendsto_evolution_average (hM : M.IsRegular)
    (h2 : ∀ n l p, ContinuousOn (kn n l p) (Set.Icc 0 1))
    (h5 : ∀ l p a b, Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖kn n l p s a b - M.k l p s a b‖) atTop
      (𝓝 0)) :
    Tendsto (fun n => (M.average (kn n) (h1 n) (h3 n) (h4 n) n).evolution) atTop
      (𝓝 M.evolution) :=
  hM.tendsto_evolution (M' := fun n => M.average (kn n) (h1 n) (h3 n) (h4 n) n)
    (fun n => (hM.isStepwise_average (h2 n) n).isRegular) (fun _ => rfl) (fun _ => rfl) h5
    (tendsto_integral_norm_stepAverage_sub hM.HB_integrable)
    fun a => tendsto_integral_norm_stepAverage_sub (hM.hSB_integrable a)

end Limit

/-- **A closed condition on the evolution that holds for all models with terms continuous during
each time step**, with the schedule, the system Hamiltonian and the locations of the coupling terms
of `M` and coupling terms of norm at most `η`, holds for `M`, if the terms of its system Hamiltonian
are continuous during the step. -/
theorem IsRegular.evolution_mem_of_isClosed_of_continuousOn (hM : M.IsRegular)
    (hk : ∀ l p, ContinuousOn (M.k l p) (Set.Icc 0 1)) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op I.X H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel I H r, M'.IsStepwise → M'.steps = M.steps → M'.time = M.time →
      M'.k = M.k → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S := by
  have hlim := hM.tendsto_evolution_average (kn := fun _ => M.k) (h1 := fun _ => M.k_isHermitian)
    (h3 := fun _ => M.k_isTerm) (h4 := fun _ _ _ => rfl) (fun _ => hk) fun l p a b => by simp
  exact hS.mem_of_tendsto hlim (Eventually.of_forall fun n => h _ (hM.isStepwise_average hk n)
    rfl rfl rfl rfl fun a s _ => norm_hSB_average_le hη n a s)

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model** (Definition 15.2 with
no regularity in time): a model with integrable terms that has the time steps, the schedule, the
system Hamiltonian and the locations of the coupling terms of `M`. -/
abbrev Noise (M : HamModel I H r) : Type _ :=
  {N : HamModel I H r // N.IsRegular ∧ N.steps = M.steps ∧ N.time = M.time ∧ N.k = M.k ∧
    N.cloc = M.cloc}

namespace Noise

/-- The system Hamiltonian is that of the model. -/
theorem HS_eq (N : M.Noise) : N.val.HS = M.HS := by
  funext s
  unfold HS term
  rw [N.property.2.2.1, N.property.2.2.2.1]

/-- The evolution is the Dyson series of the system Hamiltonian of the model and of the bath
Hamiltonian and the coupling. -/
theorem evolution_eq (N : M.Noise) : N.val.evolution =
    dysonExp (fun s => M.HS s + matB 1 (N.val.HB s) + ∑ a, N.val.hSB a s) M.steps := by
  rw [evolution, N.HS_eq, N.property.2.1]

/-- **A closed condition on the evolution that holds for all models with terms continuous during
each time step**, with the schedule, the system Hamiltonian and the locations of the coupling terms
of `M` and coupling terms of norm at most `η`, holds for every integrable bath Hamiltonian and
coupling of norm at most `η`. -/
theorem evolution_mem_of_isClosed (hM : M.IsStepwise) (N : M.Noise) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.val.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op I.X H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel I H r, M'.IsStepwise → M'.steps = M.steps → M'.time = M.time →
      M'.k = M.k → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    N.val.evolution ∈ S := by
  obtain ⟨hN, h1, h2, h3, h4⟩ := N.property
  exact hN.evolution_mem_of_isClosed_of_continuousOn (by rw [h3]; exact hM.k_continuousOn)
    (by rw [h1]; exact hη) hS fun M' hM' hs ht hk hc hη' =>
      h M' hM' (hs.trans h1) (ht.trans h2) (hk.trans h3) (hc.trans h4) hη'

end Noise

end General

section Data

variable {Out : Type} {D : STower.Circuit Out} {P : D.L → Type} {g : ∀ l, (D.L → Bool) → P l}
  {hg : ∀ l, CellInv (g l) l} {K : ∀ l, P l → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
  {reads : D.L → Set D.L → Prop} {M : HamModel (cfgData D P hg K reads) H r}

/-- **The evolution of a model with integrable terms is a limit of evolutions of models with terms
continuous during each time step**, with the same schedule, the same locations of the coupling terms
and the same bound `η` on the coupling terms. -/
theorem IsRegular.exists_tendsto_evolution (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → HamModel (cfgData D P hg K reads) H r,
      (∀ n, (M' n).IsStepwise ∧ (M' n).steps = M.steps ∧ (M' n).time = M.time ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Tendsto (fun n => (M' n).evolution) atTop (𝓝 M.evolution) := by
  choose kn h1 h2 h3 h4 h5 using fun (l : D.L) (p : P l) =>
    exists_continuous_generator_entries l (opSupp (opOf D l)) (M.k_isHermitian l p)
      (hM.k_integrable l p) (M.k_isTerm l p)
  exact ⟨fun n => M.average (fun l p => kn l p n) (fun l p => h1 l p n) (fun l p => h3 l p n)
    (fun l p => h4 l p n) n,
    fun n => ⟨hM.isStepwise_average (fun l p => h2 l p n) n, rfl, rfl, rfl,
      fun a s _ => norm_hSB_average_le hη n a s⟩,
    hM.tendsto_evolution_average (fun n l p => h2 l p n) h5⟩

/-- **A closed condition on the evolution that holds for all models with terms continuous during
each time step**, with the schedule and the locations of the coupling terms of `M` and coupling
terms of norm at most `η`, holds for `M`. -/
theorem IsRegular.evolution_mem_of_isClosed (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg D.L D.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : HamModel (cfgData D P hg K reads) H r, M'.IsStepwise → M'.steps = M.steps →
      M'.time = M.time → M'.cloc = M.cloc →
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) → M'.evolution ∈ S) :
    M.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := hM.exists_tendsto_evolution hη
  exact hS.mem_of_tendsto h2 (Eventually.of_forall fun n => h (M' n) (h1 n).1 (h1 n).2.1
    (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

/-- **Integrable bath Hamiltonians and couplings on a model**, given as operators on register,
qubits and bath: every integrable Hamiltonian that acts on the bath only and all integrable
coupling terms that act at their locations. -/
theorem exists_noise (hM : M.IsRegular) {HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H}
    (hB : ∀ s, IsSelfAdjoint (HB s)) (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q))
    (hBi : IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)))
    {hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H}
    (hs : ∀ a s, IsSelfAdjoint (hSB a s))
    (hi : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (M.steps : ℝ)))
    (hsome : ∀ j < M.steps, ∀ a l, M.cloc j a = some l → ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc D.L H (opSupp x.2))
    (hnone : ∀ j < M.steps, ∀ a, M.cloc j a = none →
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0) :
    ∃ N : M.Noise, N.val.cfgHB = HB ∧ N.val.hSB = hSB :=
  ⟨⟨{ M with
      HB := fun s => entW D.L (HB s) 0 0
      HB_isSelfAdjoint := fun s => isSelfAdjoint_entW (hB s) 0
      hSB := hSB
      hSB_isSelfAdjoint := hs
      cloc_some := fun j hj a l h => coupling_iff.1 (hsome j hj a l h)
      cloc_none := hnone },
    { k_integrable := hM.k_integrable
      HB_integrable := integrableOn_entW hBi 0
      hSB_integrable := hi }, rfl, rfl, rfl, rfl⟩, funext fun s => matB_one_entW (hBm s), rfl⟩

end Data

end HamModel

end HamNoise
