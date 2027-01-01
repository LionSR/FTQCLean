/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Stepwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration over the time steps of a computation

Time is measured in time steps, the step `j` being `[j, j + 1)`. This file relates the integral of
a function over a computation of `D` steps to integrals over `[0, 1]`, one for each step, and shows
that a function continuous during each step is integrable.

## Main statements

* `NonMarkovianModel.intervalIntegrable_of_steps`: a function equal during each step to an
  integrable function is integrable, and its integral is the sum of the integrals over the steps.
* `NonMarkovianModel.tendsto_integral_norm_sub_of_steps`: `L¹` convergence from the time steps.
* `NonMarkovianLimit.IsStepwiseContinuous.integrableOn`: a function continuous on each time step is
  integrable.
* `QHam.floor_fract_natCast_add`: the time step of a time and the time since its beginning.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Finset MeasureTheory

namespace NonMarkovianModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function equal during the time step `[j, j + 1)` to a function integrable on `[0, 1]`,
shifted to the step, is integrable on the step, with the same integral. -/
theorem intervalIntegrable_step {f g : ℝ → E} {j : ℕ} (hg : IntervalIntegrable g volume 0 1)
    (hfg : ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) = g s) :
    IntervalIntegrable f volume j (j + 1) ∧
      ∫ t in (j : ℝ)..j + 1, f t = ∫ s in (0 : ℝ)..1, g s := by
  have hj : (j : ℝ) ≤ j + 1 := by linarith
  have h := hg.comp_sub_right (j : ℝ)
  rw [zero_add, add_comm] at h
  have heq : Set.EqOn f (fun t => g (t - j)) (Set.Ico (j : ℝ) (j + 1)) := fun t ht => by
    have := hfg (t - j) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this
  refine ⟨?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ico_of_le hj] at h ⊢
    exact h.congr_fun heq.symm measurableSet_Ico
  · rw [intervalIntegral.integral_of_le hj, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (heq.mono Set.Ioo_subset_Ico_self),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hj,
      intervalIntegral.integral_comp_sub_right]
    simp

/-- **A function equal during each of the `D` time steps to a function integrable on `[0, 1]`**,
shifted to the step, is integrable on `[0, D]`, and its integral is the sum of the integrals of
these functions. -/
theorem intervalIntegrable_of_steps {f : ℝ → E} {D : ℕ} {g : ℕ → ℝ → E}
    (hg : ∀ j < D, IntervalIntegrable (g j) volume 0 1)
    (hfg : ∀ j < D, ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) = g j s) :
    IntervalIntegrable f volume 0 D ∧
      ∫ t in (0 : ℝ)..D, f t = ∑ j ∈ range D, ∫ s in (0 : ℝ)..1, g j s := by
  have hstep : ∀ j < D, IntervalIntegrable f volume (j : ℝ) ((j + 1 : ℕ) : ℝ) := fun j hj => by
    rw [Nat.cast_succ]
    exact (intervalIntegrable_step (hg j hj) (hfg j hj)).1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hstep
  simp only [Nat.cast_zero, Nat.cast_succ] at hsum
  refine ⟨by simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ)) hstep, ?_⟩
  rw [← hsum]
  exact sum_congr rfl fun j hj =>
    (intervalIntegrable_step (hg j (mem_range.1 hj)) (hfg j (mem_range.1 hj))).2

omit [NormedSpace ℝ E] in
/-- **`L¹` convergence from the time steps**: if during each of the `D` time steps `F n - G` is
a finite sum of functions whose integrals of norms over `[0, 1]` tend to zero, then
`∫₀ᴰ ‖F n - G‖ → 0`. -/
theorem tendsto_integral_norm_sub_of_steps {ι : Type*} {F : ℕ → ℝ → E} {G : ℝ → E} {D : ℕ}
    (I : ℕ → Finset ι) {φ : ℕ → ι → ℝ → E} (hφ : ∀ n i, IntervalIntegrable (φ n i) volume 0 1)
    (hFG : ∀ n, ∀ j < D, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      F n (j + s) - G (j + s) = ∑ i ∈ I j, φ n i s)
    (hlim : ∀ i, Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖φ n i s‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..D, ‖F n t - G t‖) Filter.atTop (nhds 0) := by
  have hsum : ∀ n (s : Finset ι), IntervalIntegrable (fun t => ∑ i ∈ s, φ n i t) volume 0 1 :=
    fun n s => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i _ => hφ n i
  have hnorm : ∀ n (s : Finset ι),
      IntervalIntegrable (fun t => ∑ i ∈ s, ‖φ n i t‖) volume 0 1 :=
    fun n s => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun i _ => (hφ n i).norm
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg (Nat.cast_nonneg D)
    fun _ _ => norm_nonneg _) (fun n => ?_)
    (by simpa using tendsto_finsetSum (range D) fun j _ => tendsto_finsetSum (I j) fun i _ =>
      hlim i : Filter.Tendsto (fun n => ∑ j ∈ range D, ∑ i ∈ I j,
        ∫ s in (0 : ℝ)..1, ‖φ n i s‖) Filter.atTop (nhds 0))
  rw [(intervalIntegrable_of_steps (f := fun t => ‖F n t - G t‖)
    (g := fun j s => ‖∑ i ∈ I j, φ n i s‖) (fun j _ => (hsum n (I j)).norm)
    fun j hj s hs => by rw [hFG n j hj s hs]).2]
  refine sum_le_sum fun j _ => ?_
  rw [← intervalIntegral.integral_finsetSum fun i _ => (hφ n i).norm]
  exact intervalIntegral.integral_mono_on zero_le_one (hsum n (I j)).norm (hnorm n (I j))
    fun s _ => norm_sum_le _ _

/-- A finite sum of integrable functions is integrable. -/
theorem intervalIntegrable_sum {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    {f : ι → ℝ → E} {T : ℝ} (hf : ∀ i, IntervalIntegrable (f i) volume 0 T) :
    IntervalIntegrable (fun s => ∑ i, f i s) volume 0 T := by
  convert IntervalIntegrable.sum univ fun i _ => hf i using 1
  funext s
  simp

end NonMarkovianModel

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

namespace QHam

/-- The time step of the time `j + s` is `j`, and the time since its beginning is `s`, for
`s ∈ [0, 1)`. -/
theorem floor_fract_natCast_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ⌊(j : ℝ) + s⌋₊ = j ∧ Int.fract ((j : ℝ) + s) = s := by
  refine ⟨?_, by rw [Int.fract_natCast_add, Int.fract_eq_self.mpr hs]⟩
  rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
  constructor <;> linarith [hs.1, hs.2]

end QHam
