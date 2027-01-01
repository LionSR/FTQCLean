/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Model.TimeOrdered
import FTQCLean.FT.Hamiltonian.Model.RegularityAverage
import FTQCLean.FT.Hamiltonian.Model.RegularityDyson
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# The evolution of an integrable generator and the time-ordered exponential

For a continuous generator the evolution defined by the Dyson series
(`NonMarkovianModel.dysonExp`) is the limit of the products of short-time exponentials
(`NonMarkovianModel.timeOrderedExp`, eq. (15.43)); for a generator continuous on each time step
it is the time-ordered product of the time-ordered exponentials of the steps. The three facts
about the evolution used in the proof of Theorem 15.5 hold for integrable generators: a closed
subalgebra containing the generator contains the evolution, a self-adjoint generator gives a
unitary evolution, and generators commuting at all pairs of times factor the evolution.

## Main statements

* `NonMarkovianModel.dysonExp_eq_timeOrderedExp`,
  `NonMarkovianModel.dysonExp_eq_timeOrderedExp_of_eqOn`,
  `NonMarkovianModel.dysonExp_eq_tprod_timeOrderedExp`: agreement with the product formula.
* `NonMarkovianModel.dysonExp_mem`, `NonMarkovianModel.dysonExp_mem_unitary`,
  `NonMarkovianModel.dysonExp_add_of_commute`, `NonMarkovianModel.dysonExp_list_sum_of_commute`:
  the evolution of an integrable generator.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), eq. (15.43) and the remark after it (pp. 309-310).
-/

open MeasureTheory Set Filter Topology

namespace NonMarkovianModel

/-- The step containing a time: if `t ∈ [j Δ, (j + 1) Δ)` then `⌊t / Δ⌋ = j`. -/
theorem floor_div_eq_of_mem_Ico {Δ t : ℝ} (hΔ : 0 < Δ) {j : ℕ}
    (ht : t ∈ Ico (j * Δ) ((j + 1) * Δ)) : ⌊t / Δ⌋₊ = j := by
  rw [Nat.floor_eq_iff (div_nonneg ((by positivity : (0 : ℝ) ≤ j * Δ).trans ht.1) hΔ.le),
    le_div_iff₀ hΔ, div_lt_iff₀ hΔ]
  exact ht

/-- The left end of the step containing `s ≥ 0`: `⌊s / Δ⌋ Δ ≤ s < ⌊s / Δ⌋ Δ + Δ`. -/
theorem floor_div_mul_le {Δ s : ℝ} (hΔ : 0 < Δ) (hs : 0 ≤ s) :
    (⌊s / Δ⌋₊ : ℝ) * Δ ≤ s ∧ s < ⌊s / Δ⌋₊ * Δ + Δ := by
  constructor
  · have := Nat.floor_le (div_nonneg hs hΔ.le)
    rwa [le_div_iff₀ hΔ] at this
  · have := Nat.lt_floor_add_one (s / Δ)
    rwa [div_lt_iff₀ hΔ, add_mul, one_mul] at this

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral over an interval of a function taking its values almost everywhere on the
interval in a closed subspace lies in the subspace. -/
theorem intervalIntegral_mem_of_ae_mem {K : Submodule ℝ E} (hK : IsClosed (K : Set E))
    {φ : ℝ → E} {a b : ℝ} (hφ : ∀ᵐ u ∂volume.restrict (uIoc a b), φ u ∈ K) :
    ∫ u in a..b, φ u ∈ K := by
  by_cases hi : IntervalIntegrable φ volume a b
  · rcases eq_or_ne a b with rfl | hab
    · rw [intervalIntegral.integral_same]
      exact K.zero_mem
    · have hvol : volume (uIoc a b) ≠ 0 := by
        rw [Real.volume_uIoc]
        simp [sub_eq_zero, hab.symm]
      have hm := K.convex.set_average_mem hK hvol
        (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top) hφ hi.def'
      rw [interval_average_eq] at hm
      have := K.smul_mem (b - a) hm
      rwa [smul_inv_smul₀ (sub_ne_zero.2 hab.symm)] at this
  · rw [intervalIntegral.integral_undef hi]
    exact K.zero_mem

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A function agreeing on each time step `[j, j + 1)`, `j < D`, with a function continuous on
the closed step is integrable on `[0, D]`. -/
theorem intervalIntegrable_of_stepwise {H : ℝ → E} {D : ℕ}
    (hH : ∀ j < D, ∃ g : ℝ → E, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => H (j + s)) g (Ico 0 1)) : IntervalIntegrable H volume 0 D := by
  have hstep : ∀ k < D, IntervalIntegrable H volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    obtain ⟨g, hg, hHg⟩ := hH k hk
    have hc : ContinuousOn (fun t => g (t - k)) (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      hg.comp (continuous_sub_right _).continuousOn fun t ht => by
        push_cast at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine (intervalIntegrable_iff_integrableOn_Ico_of_le (by push_cast; linarith)).2 ?_
    refine (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun (fun t ht => ?_)
      measurableSet_Ico
    push_cast at ht
    have := hHg ⟨sub_nonneg.2 ht.1, by linarith [ht.2]⟩
    simp only [add_sub_cancel] at this
    exact this.symm
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ)) hstep

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The generator `s ↦ H (⌊s / Δ⌋ Δ)`, constant on each interval `[j Δ, (j + 1) Δ)`, is
integrable on `[0, N Δ]`. -/
theorem intervalIntegrable_floor_step (H : ℝ → E) {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    IntervalIntegrable (fun s => H (⌊s / Δ⌋₊ * Δ)) volume 0 (N * Δ) := by
  have hk : ∀ k < N, IntervalIntegrable (fun s => H (⌊s / Δ⌋₊ * Δ)) volume ((k : ℕ) * Δ)
      (((k + 1 : ℕ) : ℝ) * Δ) := by
    intro k _
    have hle : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast k.le_succ) hΔ.le
    refine (intervalIntegrable_iff_integrableOn_Ico_of_le hle).2 ?_
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ => H (k * Δ)) _
      ).integrableOn_Icc.mono_set Ico_subset_Icc_self).congr_fun (fun t ht => ?_)
        measurableSet_Ico
    push_cast at ht
    simp only [floor_div_eq_of_mem_Ico hΔ ht]
  simpa using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ) * Δ) hk

end Integral

section Banach

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **Stability of the evolution**: if `∫₀ᵀ ‖G_i - H‖ → 0`, the evolutions of the generators
`G_i` converge to that of `H`. -/
theorem tendsto_dysonExp_of_tendsto_integral_norm_sub {ι : Type*} {l : Filter ι} {G : ι → ℝ → A}
    {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T) (hG : ∀ᶠ i in l, IntervalIntegrable (G i) volume 0 T)
    (hH : IntervalIntegrable H volume 0 T)
    (hlim : Tendsto (fun i => ∫ s in (0 : ℝ)..T, ‖G i s - H s‖) l (𝓝 0)) :
    Tendsto (fun i => dysonExp (G i) T) l (𝓝 (dysonExp H T)) := by
  set c := ∫ s in (0 : ℝ)..T, ‖H s‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ i in l, ‖dysonExp (G i) T - dysonExp H T‖ ≤
      (∫ s in (0 : ℝ)..T, ‖G i s - H s‖) *
        Real.exp ((∫ s in (0 : ℝ)..T, ‖G i s - H s‖) + 2 * c) := by
    filter_upwards [hG] with i hi
    refine (norm_dysonExp_sub_le hT hi hH).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (intervalIntegral.integral_nonneg hT fun _ _ => norm_nonneg _))
    have : ∫ s in (0 : ℝ)..T, ‖G i s‖ ≤ (∫ s in (0 : ℝ)..T, ‖G i s - H s‖) + c := by
      rw [← intervalIntegral.integral_add (hi.sub hH).norm hH.norm]
      refine intervalIntegral.integral_mono_on hT hi.norm ((hi.sub hH).norm.add hH.norm)
        fun s _ => ?_
      simpa using norm_add_le (G i s - H s) (H s)
    linarith
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) hb ?_
  have hc : Tendsto (fun x : ℝ => x * Real.exp (x + 2 * c)) (𝓝 0)
      (𝓝 (0 * Real.exp (0 + 2 * c))) :=
    ((continuous_id.mul (Real.continuous_exp.comp (continuous_id.add continuous_const))).tendsto
      0)
  rw [zero_mul] at hc
  exact hc.comp hlim

/-- The evolution over `N` consecutive intervals of length `Δ` is the time-ordered product of
the evolutions over the intervals. -/
theorem dysonExp_natCast_mul_eq_tprod {G : ℝ → A} {Δ : ℝ} (hΔ : 0 ≤ Δ) (N : ℕ)
    (hG : IntervalIntegrable G volume 0 (N * Δ)) :
    dysonExp G (N * Δ) = tprod (fun j : ℕ => dysonExp (fun u => G (j * Δ + u)) Δ) N := by
  induction N with
  | zero => simpa using dysonExp_zero_time G
  | succ N ih =>
    have hN : IntervalIntegrable G volume 0 (N * Δ) := hG.mono_set (uIcc_subset_uIcc
      left_mem_uIcc (Icc_subset_uIcc ⟨by positivity, by push_cast; nlinarith⟩))
    rw [tprod_succ, ← ih hN, Nat.cast_succ, add_mul, one_mul,
      dysonExp_add_time (by positivity) hΔ (by simpa [add_mul] using hG)]

/-- **The Riemann product is the evolution of a step generator**: the evolution of
`s ↦ H (⌊s / Δ⌋ Δ)` over `N` steps of length `Δ` is `∏ⱼ e^{-i Δ H (j Δ)}`, later factors to the
left. -/
theorem dysonExp_floor_step (H : ℝ → A) {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    dysonExp (fun s => H (⌊s / Δ⌋₊ * Δ)) (N * Δ) =
      tprod (fun j : ℕ => stepExp (H (j * Δ)) Δ) N := by
  rw [dysonExp_natCast_mul_eq_tprod hΔ.le N (intervalIntegrable_floor_step H hΔ N)]
  refine tprod_congr fun j _ => ?_
  rw [← dysonExp_const _ hΔ.le]
  refine dysonExp_congr_Ico hΔ.le fun u hu => ?_
  have hmem : j * Δ + u ∈ Ico (j * Δ) ((j + 1) * Δ) :=
    ⟨le_add_of_nonneg_right hu.1, by rw [add_mul, one_mul]; exact (add_lt_add_iff_left _).2 hu.2⟩
  simp only [floor_div_eq_of_mem_Ico hΔ hmem]

/-- **For a continuous generator the Dyson series is the time-ordered exponential**, the limit
of the products of short-time exponentials (eq. (15.43)). -/
theorem dysonExp_eq_timeOrderedExp {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hH : ContinuousOn H (Icc 0 T)) : dysonExp H T = timeOrderedExp H T := by
  rcases hT.eq_or_lt with rfl | hT
  · rw [dysonExp_zero_time]
    have h1 : riemann H 0 = fun _ => 1 := funext (riemann_zero_time H)
    have := tendsto_riemann le_rfl hH
    rw [h1] at this
    exact tendsto_nhds_unique tendsto_const_nhds this
  have hN0 : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by exact_mod_cast hN
  have hTN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * (T / N) = T := fun N hN =>
    mul_div_cancel₀ T (hN0 N hN).ne'
  have hint : ∀ N : ℕ, 1 ≤ N →
      IntervalIntegrable (fun s => H (⌊s / (T / N)⌋₊ * (T / N))) volume 0 T := fun N hN => by
    have := intervalIntegrable_floor_step H (div_pos hT (hN0 N hN)) N
    rwa [hTN N hN] at this
  have hstep : ∀ N : ℕ, 1 ≤ N →
      dysonExp (fun s => H (⌊s / (T / N)⌋₊ * (T / N))) T = riemann H T N := fun N hN => by
    have := dysonExp_floor_step H (div_pos hT (hN0 N hN)) N
    rwa [hTN N hN] at this
  have hconv : Tendsto (fun N : ℕ => ∫ s in (0 : ℝ)..T, ‖H (⌊s / (T / N)⌋₊ * (T / N)) - H s‖)
      atTop (𝓝 0) := by
    have huc := isCompact_Icc.uniformContinuousOn_of_continuous hH
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (T + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := (Nat.le_add_left 1 N₀).trans hN
    have hΔ : 0 < T / N := div_pos hT (hN0 N hN1)
    have hΔδ : T / N < δ :=
      (div_lt_comm₀ (hN0 N hN1) hδ).2 (hN₀.trans (by exact_mod_cast Nat.lt_of_succ_le hN))
    have hpt : ∀ s ∈ Icc 0 T, ‖H (⌊s / (T / N)⌋₊ * (T / N)) - H s‖ ≤ ε / (T + 1) := by
      intro s hs
      have hp := floor_div_mul_le hΔ hs.1
      have := hδ' _ ⟨by positivity, hp.1.trans hs.2⟩ s hs (by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨(sub_nonpos.2 hp.1).trans_lt hδ, (sub_lt_iff_lt_add'.2 hp.2).trans hΔδ⟩)
      rw [dist_eq_norm] at this
      exact this.le
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, ‖H (⌊s / (T / N)⌋₊ * (T / N)) - H s‖ :=
      intervalIntegral.integral_nonneg hT.le fun _ _ => norm_nonneg _
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s => ‖H (⌊s / (T / N)⌋₊ * (T / N)) - H s‖) (a := 0) (b := T) fun s hs => by
        rw [norm_norm]
        rw [uIoc_of_le hT.le] at hs
        exact hpt s (Ioc_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, sub_zero, abs_of_nonneg hT.le] at hle
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc _ ≤ ε / (T + 1) * T := hle
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (lt_add_one T) hε
  refine tendsto_nhds_unique ?_ (tendsto_riemann hT.le hH)
  refine (tendsto_dysonExp_of_tendsto_integral_norm_sub hT.le (eventually_atTop.2 ⟨1, hint⟩)
    (hH.intervalIntegrable_of_Icc hT.le) hconv).congr' ?_
  exact eventually_atTop.2 ⟨1, hstep⟩

/-- For a generator that agrees on `[0, 1)` with a function continuous on `[0, 1]`, the Dyson
series over one time step is the time-ordered exponential. -/
theorem dysonExp_eq_timeOrderedExp_of_eqOn {H g : ℝ → A} (hg : ContinuousOn g (Icc 0 1))
    (h : EqOn H g (Ico 0 1)) : dysonExp H 1 = timeOrderedExp H 1 :=
  (dysonExp_congr_Ico zero_le_one h).trans ((dysonExp_eq_timeOrderedExp zero_le_one hg).trans
    (NonMarkovianLimit.timeOrderedExp_congr_Ico h).symm)

/-- **For a generator continuous on each time step the Dyson series is the time-ordered product
of the time-ordered exponentials of the steps.** -/
theorem dysonExp_eq_tprod_timeOrderedExp {H : ℝ → A} {D : ℕ}
    (hH : ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => H (j + s)) g (Ico 0 1)) :
    dysonExp H D = tprod (fun j : ℕ => timeOrderedExp (fun s => H (j + s)) 1) D := by
  rw [dysonExp_eq_tprod D (intervalIntegrable_of_stepwise hH)]
  refine tprod_congr fun j hj => ?_
  obtain ⟨g, hg, hHg⟩ := hH j hj
  exact dysonExp_eq_timeOrderedExp_of_eqOn hg hHg

/-- **The evolution lies in every closed subalgebra containing the generator.** -/
theorem dysonExp_mem {S : Subalgebra ℂ A} (hS : IsClosed (S : Set A)) {X : ℝ → A} {T : ℝ}
    (hT : 0 ≤ T) (hX : IntervalIntegrable X volume 0 T) (hmem : ∀ s ∈ Ico 0 T, X s ∈ S) :
    dysonExp X T ∈ S := by
  have hK : IsClosed ((S.toSubmodule.restrictScalars ℝ : Submodule ℝ A) : Set A) := hS
  have hterm : ∀ n, ∀ t ∈ Icc 0 T, dysonTerm X n t ∈ S := by
    intro n
    induction n with
    | zero => exact fun _ _ => S.one_mem
    | succ n ih =>
      intro t ht
      rw [dysonTerm_succ]
      refine intervalIntegral_mem_of_ae_mem (K := S.toSubmodule.restrictScalars ℝ) hK ?_
      rw [uIoc_of_le ht.1]
      have hT' : ∀ᵐ u ∂volume.restrict (Ioc 0 t), u ∉ ({T} : Set ℝ) :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 Real.volume_singleton)
      filter_upwards [hT', ae_restrict_mem measurableSet_Ioc] with u hu hu'
      have hu1 : u ∈ Ico 0 T := ⟨hu'.1.le, lt_of_le_of_ne (hu'.2.trans ht.2) hu⟩
      exact S.smul_mem (S.mul_mem (hmem u hu1) (ih u (Ico_subset_Icc_self hu1))) _
  have hs := (summable_dysonTerm hX ⟨hT, le_rfl⟩).of_norm
  exact hS.mem_of_tendsto hs.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N => S.sum_mem fun n _ => hterm n T ⟨hT, le_rfl⟩)

/-- An element commuting with the generator on `[0, 1)` commutes with the time-ordered
exponential over one time step, for a generator agreeing on `[0, 1)` with a continuous one. -/
theorem commute_timeOrderedExp_of_eqOn {a : A} {H g : ℝ → A} (hg : ContinuousOn g (Icc 0 1))
    (h : EqOn H g (Ico 0 1)) (ha : ∀ s ∈ Ico (0 : ℝ) 1, Commute a (H s)) :
    Commute a (timeOrderedExp H 1) := by
  rw [NonMarkovianLimit.timeOrderedExp_congr_Ico h]
  have hmem := timeOrderedExp_mem (S := Subalgebra.centralizer ℂ {a})
    (Set.isClosed_centralizer _) zero_le_one hg fun s hs => by
      rw [Subalgebra.mem_centralizer_iff]
      rintro b rfl
      rw [← h hs]
      exact (ha s hs).eq
  exact (Subalgebra.mem_centralizer_iff ℂ).1 hmem a rfl

/-- Generators continuous on each time step that commute at all pairs of times factor the
evolution over `D` time steps. -/
theorem dysonExp_add_of_commute_of_stepwise {X Y : ℝ → A} {D : ℕ}
    (hX : ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => X (j + s)) g (Ico 0 1))
    (hY : ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => Y (j + s)) g (Ico 0 1))
    (hXY : ∀ s s', Commute (X s) (Y s')) :
    dysonExp (fun s => X s + Y s) D = dysonExp X D * dysonExp Y D := by
  have hXY' : ∀ j < D, ∃ g : ℝ → A, ContinuousOn g (Icc 0 1) ∧
      EqOn (fun s => X (j + s) + Y (j + s)) g (Ico 0 1) := by
    intro j hj
    obtain ⟨g, hg, hXg⟩ := hX j hj
    obtain ⟨g', hg', hYg⟩ := hY j hj
    exact ⟨fun s => g s + g' s, hg.add hg', fun s hs => congrArg₂ (· + ·) (hXg hs) (hYg hs)⟩
  rw [dysonExp_eq_tprod_timeOrderedExp (H := fun s => X s + Y s) hXY',
    dysonExp_eq_tprod_timeOrderedExp hX, dysonExp_eq_tprod_timeOrderedExp hY,
    ← tprod_mul_of_commute]
  · refine tprod_congr fun j hj => ?_
    obtain ⟨g, hg, hXg⟩ := hX j hj
    obtain ⟨g', hg', hYg⟩ := hY j hj
    rw [NonMarkovianLimit.timeOrderedExp_congr_Ico hXg,
      NonMarkovianLimit.timeOrderedExp_congr_Ico hYg,
      NonMarkovianLimit.timeOrderedExp_congr_Ico (G := fun s => g s + g' s)
        fun s hs => congrArg₂ (· + ·) (hXg hs) (hYg hs)]
    exact timeOrderedExp_add_of_commute zero_le_one hg hg' fun s hs s' hs' => by
      rw [← hXg hs, ← hYg hs']
      exact hXY _ _
  · intro i hi j hj
    obtain ⟨g, hg, hXg⟩ := hX i hi
    obtain ⟨g', hg', hYg⟩ := hY j hj
    have h1 : ∀ s ∈ Ico (0 : ℝ) 1,
        Commute (X (i + s)) (timeOrderedExp (fun s => Y (j + s)) 1) :=
      fun s _ => commute_timeOrderedExp_of_eqOn hg' hYg fun s' _ => hXY _ _
    exact (commute_timeOrderedExp_of_eqOn hg hXg fun s hs => (h1 s hs).symm).symm

omit [NormOneClass A] [CompleteSpace A] in
/-- The elements commuting with `a` form a closed real subspace. -/
theorem exists_isClosed_submodule_commute (a : A) :
    ∃ K : Submodule ℝ A, IsClosed (K : Set A) ∧ ∀ x, x ∈ K ↔ Commute a x :=
  ⟨(Subalgebra.centralizer ℂ {a}).toSubmodule.restrictScalars ℝ, Set.isClosed_centralizer _,
    fun x => by
      rw [Submodule.restrictScalars_mem, Subalgebra.mem_toSubmodule,
        Subalgebra.mem_centralizer_iff]
      simp [Commute, SemiconjBy]⟩

/-- **Integrable generators that commute at all pairs of times factor the evolution**:
`U_{X + Y} = U_X U_Y` over `D` time steps. -/
theorem dysonExp_add_of_commute {X Y : ℝ → A} (D : ℕ) (hX : IntervalIntegrable X volume 0 D)
    (hY : IntervalIntegrable Y volume 0 D)
    (hXY : ∀ s ∈ Ico (0 : ℝ) D, ∀ s' ∈ Ico (0 : ℝ) D, Commute (X s) (Y s')) :
    dysonExp (fun s => X s + Y s) D = dysonExp X D * dysonExp Y D := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hXi := (intervalIntegrable_iff_integrableOn_Icc_of_le hD).1 hX
  have hYi := (intervalIntegrable_iff_integrableOn_Icc_of_le hD).1 hY
  have hc1 : ∀ s ∈ Ico (0 : ℝ) D, ∀ n t, Commute (X s) (stepAverage Y D n t) := by
    intro s hs n t
    obtain ⟨K, hK, hmem⟩ := exists_isClosed_submodule_commute (X s)
    exact (hmem _).1 (stepAverage_mem hK n (fun s' hs' => (hmem _).2 (hXY s hs s' hs')) t)
  have hc2 : ∀ n t t', Commute (stepAverage X D n t) (stepAverage Y D n t') := by
    intro n t t'
    obtain ⟨K, hK, hmem⟩ := exists_isClosed_submodule_commute (stepAverage Y D n t')
    exact ((hmem _).1 (stepAverage_mem hK n
      (fun s hs => (hmem _).2 (hc1 s hs n t').symm) t)).symm
  have hkey : ∀ n, dysonExp (fun s => stepAverage X D n s + stepAverage Y D n s) D =
      dysonExp (stepAverage X D n) D * dysonExp (stepAverage Y D n) D := fun n =>
    dysonExp_add_of_commute_of_stepwise
      (fun _ hj => exists_continuousOn_eqOn_stepAverage hXi n hj)
      (fun _ hj => exists_continuousOn_eqOn_stepAverage hYi n hj) (hc2 n)
  have hXn := tendsto_dysonExp_of_tendsto_integral_norm_sub hD
    (Eventually.of_forall (intervalIntegrable_stepAverage hXi)) hX
    (tendsto_integral_norm_stepAverage_sub hXi)
  have hYn := tendsto_dysonExp_of_tendsto_integral_norm_sub hD
    (Eventually.of_forall (intervalIntegrable_stepAverage hYi)) hY
    (tendsto_integral_norm_stepAverage_sub hYi)
  have hsum : Tendsto (fun n => dysonExp (fun s => stepAverage X D n s + stepAverage Y D n s) D)
      atTop (𝓝 (dysonExp (fun s => X s + Y s) D)) := by
    refine tendsto_dysonExp_of_tendsto_integral_norm_sub hD (Eventually.of_forall fun n =>
      (intervalIntegrable_stepAverage hXi n).add (intervalIntegrable_stepAverage hYi n))
      (hX.add hY) ?_
    have hlim := (tendsto_integral_norm_stepAverage_sub hXi).add
      (tendsto_integral_norm_stepAverage_sub hYi)
    rw [add_zero] at hlim
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hD fun _ _ => norm_nonneg _)
      (fun n => ?_) hlim
    rw [← intervalIntegral.integral_add ((intervalIntegrable_stepAverage hXi n).sub hX).norm
      ((intervalIntegrable_stepAverage hYi n).sub hY).norm]
    refine intervalIntegral.integral_mono_on hD
      ((((intervalIntegrable_stepAverage hXi n).add (intervalIntegrable_stepAverage hYi n)).sub
        (hX.add hY)).norm)
      (((intervalIntegrable_stepAverage hXi n).sub hX).norm.add
        ((intervalIntegrable_stepAverage hYi n).sub hY).norm) fun s _ => ?_
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  refine tendsto_nhds_unique hsum ?_
  simp only [hkey]
  exact hXn.mul hYn

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- The sum of a list of integrable functions is integrable. -/
theorem intervalIntegrable_list_sum {Xs : List (ℝ → A)} {a b : ℝ}
    (hX : ∀ X ∈ Xs, IntervalIntegrable X volume a b) :
    IntervalIntegrable (fun s => (Xs.map fun X => X s).sum) volume a b := by
  induction Xs with
  | nil => simp
  | cons X Xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hX X List.mem_cons_self).add (ih fun Y hY => hX Y (List.mem_cons_of_mem _ hY))

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
/-- A function integrable over the computation is integrable over each time step. -/
theorem intervalIntegrable_comp_natCast_add {f : ℝ → A} {D : ℕ}
    (hf : IntervalIntegrable f volume 0 D) {j : ℕ} (hj : j < D) :
    IntervalIntegrable (fun s => f (j + s)) volume 0 1 := by
  have hjD : (j : ℝ) + 1 ≤ D := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  exact (hf.comp_add_left (j : ℝ)).mono_set (uIcc_subset_uIcc
    (Icc_subset_uIcc ⟨by linarith, by linarith⟩) (Icc_subset_uIcc ⟨by linarith, by linarith⟩))

/-- **Pairwise commuting integrable generators**: over one time step the evolution of the sum of a
list of generators that commute at all pairs of times is the product of their evolutions. -/
theorem dysonExp_list_sum_of_commute (Xs : List (ℝ → A))
    (hX : ∀ X ∈ Xs, IntervalIntegrable X volume 0 1)
    (hcomm : Xs.Pairwise fun X Y => ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
      Commute (X s) (Y s')) :
    dysonExp (fun s => (Xs.map fun X => X s).sum) 1 = (Xs.map fun X => dysonExp X 1).prod := by
  induction Xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.prod_nil]
    rw [dysonExp_const _ zero_le_one]
    simp [stepExp]
  | cons X Xs ih =>
    rw [List.pairwise_cons] at hcomm
    have hXs : ∀ Y ∈ Xs, IntervalIntegrable Y volume 0 1 := fun Y hY =>
      hX Y (List.mem_cons_of_mem _ hY)
    have h := dysonExp_add_of_commute 1 (X := X) (Y := fun s => (Xs.map fun X => X s).sum)
      (by simpa using hX X List.mem_cons_self) (by simpa using intervalIntegrable_list_sum hXs)
      (by
        intro s hs s' hs'
        rw [Nat.cast_one] at hs hs'
        refine Commute.list_sum_right _ _ fun b hb => ?_
        obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hb
        exact hcomm.1 Y hY s hs s' hs')
    rw [Nat.cast_one] at h
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    rw [h, ih hXs hcomm.2]

end Banach

section CStar

variable {A : Type*} [CStarAlgebra A]

/-- **An integrable self-adjoint generator gives a unitary evolution** over `D` time steps. -/
theorem dysonExp_mem_unitary {X : ℝ → A} (D : ℕ) (hX : IntervalIntegrable X volume 0 D)
    (hsa : ∀ s ∈ Ico (0 : ℝ) D, IsSelfAdjoint (X s)) : dysonExp X D ∈ unitary A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (dysonExp X D) 1]
    exact (unitary A).one_mem
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hXi := (intervalIntegrable_iff_integrableOn_Icc_of_le hD).1 hX
  refine isClosed_unitary.mem_of_tendsto (tendsto_dysonExp_of_tendsto_integral_norm_sub hD
    (Eventually.of_forall (intervalIntegrable_stepAverage hXi)) hX
    (tendsto_integral_norm_stepAverage_sub hXi)) (Eventually.of_forall fun n => ?_)
  rw [dysonExp_eq_tprod_timeOrderedExp fun _ hj => exists_continuousOn_eqOn_stepAverage hXi n hj]
  refine tprod_mem (M := unitary A) fun j hj => ?_
  obtain ⟨g, hg, hXg⟩ := exists_continuousOn_eqOn_stepAverage hXi n hj
  rw [NonMarkovianLimit.timeOrderedExp_congr_Ico hXg]
  exact timeOrderedExp_mem_unitary zero_le_one hg fun s hs => by
    rw [← hXg hs]
    exact isSelfAdjoint_stepAverage n hsa _

end CStar

end NonMarkovianModel
