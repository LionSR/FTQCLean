/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RegularityTimeOrdered
import Mathlib.MeasureTheory.Function.Floor

/-!
# Lemma 15.6 for Hamiltonians with no regularity in time

Definition 15.2 lets all terms of the Hamiltonian `H = H_S + H_B + ∑_a H_a` vary in time and
assumes nothing on the time dependence. This file proves Lemma 15.6 under the hypotheses that
make the evolution exist: the terms are Bochner integrable on `[0, D]` (strongly measurable,
`H_S` and `H_B` of integrable norm, the coupling terms of norm at most `η`). The evolution is the
Dyson series `NonMarkovianModel.dysonExp`.

The fault-path operators are defined directly in the limit: `U^Ξ` is the evolution of the
Hamiltonian with the coupling terms switched off at the (time step, term) pairs whose location
is outside `Ξ` (`NonMarkovianLimit.regEvolution`), and
`W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ` (`NonMarkovianLimit.regW`). For terms continuous on each
time step these are the limits `Δ → 0` of the operators `W_{Ω,Δ}` of the book
(`NonMarkovianLimit.regW_eq_limitW`, `NonMarkovianLimit.tendsto_fineW_of_stepwise`). For
integrable terms the products of eq. (15.43), which sample the terms at the times `j Δ`, need
not converge; the bounds are obtained from the continuous case by approximation in `L¹`.

## Main definitions

* `NonMarkovianLimit.regEvolution`: the evolution with ideal locations outside `Ξ`.
* `NonMarkovianLimit.regW`: the fault-path operators `W_Ω`.

## Main statements

* `NonMarkovianLimit.sum_regW`: eq. (15.39).
* `NonMarkovianLimit.sum_subset_regW`, `NonMarkovianLimit.regW_congr`: `W_Ω` performs the ideal
  operation at the locations outside `Ω`.
* `NonMarkovianLimit.norm_regW_le`: eq. (15.40).
* `NonMarkovianLimit.isLocallyBounded_regW`: eq. (15.42).
* `NonMarkovianLimit.regW_eq_limitW`: agreement with the limit operators for terms continuous on
  each time step.
* `NonMarkovianLimit.Model.faultPathExpansion_of_integrable`: Lemma 15.6 for the `1`-local error
  models of Definition 15.2 with integrable terms.

**Scope restriction (bounded bath Hamiltonian):** `H_B(s)` is an element of the algebra, a
bounded operator. Definition 15.2 allows any bath, whose Hamiltonian may be unbounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.39)-(15.42) (p. 309), and the
remark after eq. (15.43) (p. 310).
-/

open Finset MeasureTheory

namespace NonMarkovianLimit

open NonMarkovianModel FaultPathExpansion

section Moebius

variable {α G : Type*} [AddCommGroup G]

/-- **Möbius inversion on the subsets of a set**, the inverse composition of
`NonMarkovianLimit.sum_powerset_neg_one_pow_smul_sum`: for a function `f` on finite sets,
`∑_{Ξ ⊆ Ω} ∑_{Υ ⊆ Ξ} (-1) ^ (|Ξ| - |Υ|) f Υ = f Ω`. -/
theorem sum_powerset_sum_neg_one_pow_smul (f : Finset α → G) (Ω : Finset α) :
    ∑ Ξ ∈ Ω.powerset, ∑ Υ ∈ Ξ.powerset, (-1 : ℤ) ^ (#Ξ - #Υ) • f Υ = f Ω := by
  classical
  rw [sum_comm' (t' := Ω.powerset) (s' := fun Υ => Icc Υ Ω) fun Ξ Υ => by
    simp only [mem_powerset, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h2, h1⟩, h2.trans h1⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h2, h1⟩]
  simp_rw [← sum_smul]
  rw [sum_eq_single Ω (fun Υ hΥ hne => ?_) fun h => absurd (mem_powerset_self Ω) h]
  · simp
  have hsub := mem_powerset.mp hΥ
  have hd : ∀ V ∈ (Ω \ Υ).powerset, Disjoint Υ V := fun V hV =>
    disjoint_left.mpr fun x hx hxV => (mem_sdiff.mp (mem_powerset.mp hV hxV)).2 hx
  rw [Icc_eq_image_powerset hsub, sum_image fun V hV V' hV' h => ?_]
  · rw [sum_congr rfl fun V hV => by rw [card_union_of_disjoint (hd V hV), Nat.add_sub_cancel_left],
      sum_powerset_neg_one_pow_card_of_nonempty, zero_smul]
    exact sdiff_nonempty.mpr fun h => hne (Subset.antisymm hsub h)
  · have h' := congrArg (· \ Υ) h
    simpa [union_sdiff_cancel_left (hd V (mem_coe.mp hV)),
      union_sdiff_cancel_left (hd V' (mem_coe.mp hV'))] using h'

end Moebius

section Dyson

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

/-- **The evolution is continuous in the generator for the `L¹` norm**: if the generators `G n`
converge to `H` in `L¹` on `[0, T]`, the evolutions over `[0, T]` converge. -/
theorem tendsto_dysonExp_of_tendsto_integral {G : ℕ → ℝ → A} {H : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hG : ∀ n, IntervalIntegrable (G n) volume 0 T) (hH : IntervalIntegrable H volume 0 T)
    (hlim : Filter.Tendsto (fun n => ∫ s in (0 : ℝ)..T, ‖G n s - H s‖) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => dysonExp (G n) T) Filter.atTop (nhds (dysonExp H T)) := by
  set I := ∫ s in (0 : ℝ)..T, ‖H s‖
  set ε := fun n => ∫ s in (0 : ℝ)..T, ‖G n s - H s‖ with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n => intervalIntegral.integral_nonneg hT fun s _ => norm_nonneg _
  have hbound : ∀ n, ∫ s in (0 : ℝ)..T, ‖G n s‖ ≤ I + ε n := by
    intro n
    rw [hε, ← intervalIntegral.integral_add hH.norm ((hG n).sub hH).norm]
    refine intervalIntegral.integral_mono_on hT (hG n).norm (hH.norm.add ((hG n).sub hH).norm)
      fun s _ => ?_
    calc ‖G n s‖ = ‖H s + (G n s - H s)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _)
    (fun n => (norm_dysonExp_sub_le hT (hG n) hH).trans ?_)
    (g := fun n => ε n * Real.exp (I + ε n + I)) ?_
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hbound n])) (hε0 n)
  · have h := hlim.mul (Real.continuous_exp.tendsto _ |>.comp
      ((tendsto_const_nhds (x := I)).add hlim |>.add (tendsto_const_nhds (x := I))))
    simpa using h

end Dyson

section Hamiltonian

variable {A : Type*} [CStarAlgebra A] {r : ℕ} (HS HB : ℝ → A) (h : Fin (r + 1) → ℝ → A)
  {Loc : Type*} [DecidableEq Loc] (cloc : ℕ → Fin (r + 1) → Loc)

/-- **The evolution with the interaction switched off outside `Ξ`**, for integrable terms: the
evolution over `[0, D]` of `H_S + H_B + ∑_a H_a`, the term `a` being kept at the times of the
steps `j` with `cloc j a ∈ Ξ` only. The locations outside `Ξ` evolve ideally. -/
noncomputable def regEvolution (D : ℕ) (Ξ : Finset Loc) : A :=
  dysonExp (fun s => HS s + HB s + ∑ a, switchOff h cloc Ξ a s) D

/-- **The fault-path operators** `W_Ω = ∑_{Ξ ⊆ Ω} (-1) ^ (|Ω| - |Ξ|) U^Ξ` of Lemma 15.6, for
integrable terms. -/
noncomputable def regW (D : ℕ) (Ω : Finset Loc) : A :=
  ∑ Ξ ∈ Ω.powerset, (-1 : ℤ) ^ (#Ω - #Ξ) • regEvolution HS HB h cloc D Ξ

/-- **`W_Ω` performs the ideal operation outside `Ω`** (Lemma 15.6): `∑_{Ξ ⊆ Ω} W_Ξ = U^Ω`, the
evolution with the interaction switched off outside `Ω`. No hypothesis is needed. -/
theorem sum_subset_regW (D : ℕ) (Ω : Finset Loc) :
    ∑ Ξ ∈ Ω.powerset, regW HS HB h cloc D Ξ = regEvolution HS HB h cloc D Ω :=
  sum_powerset_sum_neg_one_pow_smul _ Ω

/-- **Eq. (15.39)**: `∑_Ω W_Ω` is the evolution `𝒯 exp (-i ∫₀ᴰ (H_S + H_B + ∑_a H_a))` of the
model. No hypothesis is needed. -/
theorem sum_regW [Fintype Loc] (D : ℕ) :
    ∑ Ω, regW HS HB h cloc D Ω = dysonExp (fun s => HS s + HB s + ∑ a, h a s) D := by
  have h1 := sum_subset_regW HS HB h cloc D univ
  rw [powerset_univ] at h1
  rw [h1]
  simp only [regEvolution, switchOff, mem_univ, ite_true]

variable {HS HB h cloc}

/-- **`W_Ω` depends only on the interaction at the locations of `Ω`** (Lemma 15.6, "performs the
correct ideal operation at locations `L ∉ Ω`"): two models whose interaction terms agree at all
the (time step, term) pairs belonging to locations of `Ω` have the same operator `W_Ω`. -/
theorem regW_congr {h' : Fin (r + 1) → ℝ → A} {D : ℕ} {Ω : Finset Loc}
    (hh : ∀ j < D, ∀ a, cloc j a ∈ Ω → ∀ s ∈ Set.Ico (0 : ℝ) 1, h a (j + s) = h' a (j + s)) :
    regW HS HB h cloc D Ω = regW HS HB h' cloc D Ω := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  refine sum_congr rfl fun Ξ hΞ => congrArg _ (dysonExp_congr_Ico (Nat.cast_nonneg D)
    fun s hs => congrArg _ (sum_congr rfl fun a _ => ?_))
  have hjD : ⌊s⌋₊ < D := (Nat.floor_lt hs.1).mpr hs.2
  have hsj : s - ⌊s⌋₊ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hs.1), by linarith [Nat.lt_floor_add_one s]⟩
  unfold switchOff
  split_ifs with ha
  · simpa using hh _ hjD a (mem_powerset.mp hΞ ha) _ hsj
  · rfl

/-- Switching a term off on the time steps of some locations is integrable when the term is. -/
theorem intervalIntegrable_switchOff {D : ℕ} {a : Fin (r + 1)}
    (hi : IntervalIntegrable (h a) volume 0 D) (Ξ : Finset Loc) :
    IntervalIntegrable (switchOff h cloc Ξ a) volume 0 D := by
  have heq : switchOff h cloc Ξ a = (Nat.floor ⁻¹' {j | cloc j a ∈ Ξ}).indicator (h a) := by
    funext s
    by_cases hs : cloc ⌊s⌋₊ a ∈ Ξ
    · rw [Set.indicator_of_mem (by exact hs)]
      simp [switchOff, hs]
    · rw [Set.indicator_of_notMem (by exact hs)]
      simp [switchOff, hs]
  rw [heq, intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg D)] at *
  exact hi.indicator (Nat.measurable_floor MeasurableSet.of_discrete)

/-- Switching two families of terms off at the same places does not increase their distance. -/
theorem norm_switchOff_sub_le (h' : Fin (r + 1) → ℝ → A) (Ξ : Finset Loc)
    (a : Fin (r + 1)) (s : ℝ) :
    ‖switchOff h cloc Ξ a s - switchOff h' cloc Ξ a s‖ ≤ ‖h a s - h' a s‖ := by
  unfold switchOff
  split_ifs <;> simp

/-- The generator of the evolution with the interaction switched off outside `Ξ` is integrable
when the terms are. -/
theorem intervalIntegrable_add_sum_switchOff {D : ℕ} (hS : IntervalIntegrable HS volume 0 D)
    (hB : IntervalIntegrable HB volume 0 D) (hi : ∀ a, IntervalIntegrable (h a) volume 0 D)
    (Ξ : Finset Loc) :
    IntervalIntegrable (fun s => HS s + HB s + ∑ a, switchOff h cloc Ξ a s) volume 0 D := by
  have hsum := IntervalIntegrable.sum univ fun a _ => intervalIntegrable_switchOff (cloc := cloc)
    (hi a) Ξ
  rw [Finset.sum_fn] at hsum
  exact (hS.add hB).add hsum

/-- The distance between the generators of two models with the interaction switched off outside
`Ξ` is at most the sum of the distances between their terms. -/
theorem norm_add_sum_switchOff_sub_le (HS' HB' : ℝ → A) (h' : Fin (r + 1) → ℝ → A)
    (Ξ : Finset Loc) (s : ℝ) :
    ‖HS s + HB s + ∑ a, switchOff h cloc Ξ a s - (HS' s + HB' s + ∑ a, switchOff h' cloc Ξ a s)‖ ≤
      ‖HS s - HS' s‖ + ‖HB s - HB' s‖ + ∑ a, ‖h a s - h' a s‖ := by
  have heq : HS s + HB s + ∑ a, switchOff h cloc Ξ a s -
      (HS' s + HB' s + ∑ a, switchOff h' cloc Ξ a s) = (HS s - HS' s) + (HB s - HB' s) +
        ∑ a, (switchOff h cloc Ξ a s - switchOff h' cloc Ξ a s) := by
    rw [sum_sub_distrib]
    abel
  rw [heq]
  exact norm_add₃_le.trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (sum_le_sum fun a _ => norm_switchOff_sub_le h' Ξ a s)))

/-- If the evolutions with the interaction switched off converge for every set of locations, the
operators `W_Ω` converge. -/
theorem tendsto_regW {HSn HBn : ℕ → ℝ → A} {hn : ℕ → Fin (r + 1) → ℝ → A} {D : ℕ}
    (hlim : ∀ Ξ : Finset Loc, Filter.Tendsto
      (fun n => regEvolution (HSn n) (HBn n) (hn n) cloc D Ξ) Filter.atTop
      (nhds (regEvolution HS HB h cloc D Ξ))) (Ω : Finset Loc) :
    Filter.Tendsto (fun n => regW (HSn n) (HBn n) (hn n) cloc D Ω) Filter.atTop
      (nhds (regW HS HB h cloc D Ω)) :=
  tendsto_finsetSum _ fun Ξ _ => (hlim Ξ).const_smul _

variable [Nontrivial A]

/-- **For terms continuous on each time step, the evolution with the interaction switched off
outside `Ξ` is the time-ordered product of the time-ordered exponentials of the steps**
(`NonMarkovianLimit.switchedEvolution`). -/
theorem regEvolution_eq_switchedEvolution {D : ℕ} (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    (Ξ : Finset Loc) : regEvolution HS HB h cloc D Ξ = switchedEvolution HS HB h cloc D Ξ := by
  have heq : ∀ j : ℕ, Set.EqOn
      (fun s => HS (j + s) + HB (j + s) + ∑ a, switchOff h cloc Ξ a (j + s))
      (fun s => ∑ i, blockTerms HS HB h cloc Ξ j i s) (Set.Ico 0 1) := by
    intro j s hs
    have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith [hs.1])]
      constructor <;> linarith [hs.1, hs.2]
    simp only [blockTerms, sum_fullTerms, switchOff, hfl]
  unfold regEvolution switchedEvolution
  rw [dysonExp_eq_tprod_timeOrderedExp fun j hj => ?_]
  · exact tprod_congr fun j _ => timeOrderedExp_congr_Ico (heq j)
  · obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := cloc) hcS hcB hch Ξ hj
    refine ⟨fun s => ∑ i, G i s, continuousOn_finsetSum _ fun i _ => hG i, fun s hs => ?_⟩
    exact (heq j hs).trans (sum_congr rfl fun i _ => hFG i hs)

/-- **For terms continuous on each time step the operators `W_Ω` are the limits `Δ → 0` of the
fault-path operators of the book** (`NonMarkovianLimit.limitW`,
`NonMarkovianLimit.tendsto_fineW_of_stepwise`). -/
theorem regW_eq_limitW {D : ℕ} (hcS : IsStepwiseContinuous HS D)
    (hcB : IsStepwiseContinuous HB D) (hch : ∀ a, IsStepwiseContinuous (h a) D)
    (Ω : Finset Loc) : regW HS HB h cloc D Ω = limitW HS HB h cloc D Ω :=
  sum_congr rfl fun Ξ _ => congrArg _ (regEvolution_eq_switchedEvolution hcS hcB hch Ξ)

/-- **The operators `W_Ω` of integrable terms are limits of those of terms continuous on each
time step** with the same self-adjointness and the same bound on the coupling: there are
`H_S^n`, `H_B^n`, `H_a^n`, continuous on each time step, self-adjoint, with `‖H_a^n‖ ≤ η`, such
that `U^Ξ_n → U^Ξ` for every `Ξ`. -/
theorem exists_tendsto_regEvolution {D : ℕ}
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    ∃ (HSn HBn : ℕ → ℝ → A) (hn : ℕ → Fin (r + 1) → ℝ → A),
      (∀ n, (∀ s, IsSelfAdjoint (HSn n s)) ∧ (∀ s, IsSelfAdjoint (HBn n s)) ∧
        (∀ a s, IsSelfAdjoint (hn n a s)) ∧ IsStepwiseContinuous (HSn n) D ∧
        IsStepwiseContinuous (HBn n) D ∧ (∀ a, IsStepwiseContinuous (hn n a) D) ∧
        ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖hn n a s‖ ≤ η) ∧
      ∀ Ξ : Finset Loc, Filter.Tendsto
        (fun n => regEvolution (HSn n) (HBn n) (hn n) cloc D Ξ) Filter.atTop
        (nhds (regEvolution HS HB h cloc D Ξ)) := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, hD0⟩)
  have hih : ∀ a, IntegrableOn (h a) (Set.Icc 0 (D : ℝ)) := fun a =>
    Integrable.of_bound (hmh a) η (ae_restrict_of_forall_mem measurableSet_Icc (hη a))
  have hII : ∀ {f : ℝ → A}, IntegrableOn f (Set.Icc 0 (D : ℝ)) →
      IntervalIntegrable f volume 0 D := fun hf =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hD0).mpr (hf.mono_set Set.Ioc_subset_Icc_self)
  have hie : ∀ {f : ℝ → A}, IntegrableOn f (Set.Icc 0 (D : ℝ)) → ∀ n,
      IntervalIntegrable (fun s => ‖stepAverage f D n s - f s‖) volume 0 D := fun hf n =>
    ((intervalIntegrable_stepAverage hf n).sub (hII hf)).norm
  refine ⟨fun n => stepAverage HS D n, fun n => stepAverage HB D n,
    fun n a => stepAverage (h a) D n, fun n => ⟨isSelfAdjoint_stepAverage n fun s _ => hHS s,
      isSelfAdjoint_stepAverage n fun s _ => hHB s,
      fun a => isSelfAdjoint_stepAverage n fun s _ => hh a s,
      isStepwiseContinuous_stepAverage hiS n, isStepwiseContinuous_stepAverage hiB n,
      fun a => isStepwiseContinuous_stepAverage (hih a) n,
      fun a s _ => norm_stepAverage_le n hη0 (fun s hs => hη a s (Set.Ico_subset_Icc_self hs)) s⟩,
    fun Ξ => ?_⟩
  have hGn := fun n => intervalIntegrable_add_sum_switchOff (cloc := cloc)
    (intervalIntegrable_stepAverage hiS n) (intervalIntegrable_stepAverage hiB n)
    (fun a => intervalIntegrable_stepAverage (hih a) n) Ξ
  have hG := intervalIntegrable_add_sum_switchOff (cloc := cloc) (hII hiS) (hII hiB)
    (fun a => hII (hih a)) Ξ
  refine tendsto_dysonExp_of_tendsto_integral hD0 hGn hG (squeeze_zero
    (fun n => intervalIntegral.integral_nonneg hD0 fun s _ => norm_nonneg _) (fun n => ?_)
    (g := fun n => (∫ s in (0 : ℝ)..D, ‖stepAverage HS D n s - HS s‖) +
      (∫ s in (0 : ℝ)..D, ‖stepAverage HB D n s - HB s‖) +
      ∑ a, ∫ s in (0 : ℝ)..D, ‖stepAverage (h a) D n s - h a s‖) ?_)
  · have hsum : IntervalIntegrable (fun s => ∑ a, ‖stepAverage (h a) D n s - h a s‖)
        volume 0 D := by
      have h1 := IntervalIntegrable.sum univ fun a _ => hie (hih a) n
      rwa [Finset.sum_fn] at h1
    rw [← intervalIntegral.integral_finsetSum fun a _ => hie (hih a) n,
      ← intervalIntegral.integral_add (hie hiS n) (hie hiB n),
      ← intervalIntegral.integral_add ((hie hiS n).add (hie hiB n)) hsum]
    exact intervalIntegral.integral_mono_on hD0 ((hGn n).sub hG).norm
      (((hie hiS n).add (hie hiB n)).add hsum) fun s _ =>
        norm_add_sum_switchOff_sub_le _ _ _ Ξ s
  · have h0 := ((tendsto_integral_norm_stepAverage_sub hiS).add
      (tendsto_integral_norm_stepAverage_sub hiB)).add
      (tendsto_finsetSum univ fun a _ => tendsto_integral_norm_stepAverage_sub (hih a))
    simp only [add_zero, sum_const_zero] at h0
    exact h0

/-- **Eq. (15.40) for integrable terms**: `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η`, `m_L` the number of
(time step, term) pairs of the location `L`; this is `(m p) ^ |Ω|` for locations of at most `m`
pairs and noise strength `p`. The terms are self-adjoint, `H_S` and `H_B` are integrable on
`[0, D]` and the coupling terms are strongly measurable of norm at most `η`. -/
theorem norm_regW_le [Finite Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) (Ω : Finset Loc) :
    ‖regW HS HB h cloc D Ω‖ ≤ ∏ L ∈ Ω, locCount cloc D L * η := by
  obtain ⟨HSn, HBn, hn, hprop, hlim⟩ :=
    exists_tendsto_regEvolution (cloc := cloc) hHS hHB hh hiS hiB hmh hη
  refine le_of_tendsto' (tendsto_regW hlim Ω).norm fun n => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hprop n
  rw [regW_eq_limitW h4 h5 h6]
  exact norm_limitW_le_of_stepwise hD h1 h2 h3 h4 h5 h6 h7 Ω

/-- **Eq. (15.42) for integrable terms**: the `W_Ω` are locally bounded with the rate `m_L η` at
the location `L`: `‖∑_{Ξ ⊇ S} W_Ξ‖ ≤ ∏_{L ∈ S} m_L η`. -/
theorem isLocallyBounded_regW [Fintype Loc] {D : ℕ} (hD : 1 ≤ D)
    (hHS : ∀ s, IsSelfAdjoint (HS s)) (hHB : ∀ s, IsSelfAdjoint (HB s))
    (hh : ∀ a s, IsSelfAdjoint (h a s)) (hiS : IntegrableOn HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn HB (Set.Icc 0 (D : ℝ)))
    (hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))))
    {η : ℝ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η) :
    IsLocallyBounded (regW HS HB h cloc D) fun L => locCount cloc D L * η := by
  intro S
  obtain ⟨HSn, HBn, hn, hprop, hlim⟩ :=
    exists_tendsto_regEvolution (cloc := cloc) hHS hHB hh hiS hiB hmh hη
  refine le_of_tendsto' (tendsto_finsetSum _ fun Ω _ => tendsto_regW hlim Ω).norm fun n => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hprop n
  rw [sum_congr rfl fun Ω _ => regW_eq_limitW h4 h5 h6 Ω]
  exact isLocallyBounded_limitW_of_stepwise hD h1 h2 h3 h4 h5 h6 h7 S

end Hamiltonian

/-! ### Lemma 15.6 for the error models of Definition 15.2 with integrable terms -/

section ModelReg

open scoped Matrix.Norms.L2Operator

variable {Q B : Type*} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B] [Nonempty B]

/-- **Lemma 15.6 for a `1`-local non-Markovian error model with no regularity in time**
(Definition 15.2, eqs. (15.39)-(15.42)). Let the terms of the Hamiltonian be integrable on
`[0, D]`, `D ≥ 1`, the noise strength at most `η` during the `D` time steps, and `cloc τ q` the
location containing the qubit `q` at the time step `τ`; let `e` enumerate the qubits. Then the
operators `W_Ω` satisfy
* `∑_Ω W_Ω = 𝒯 exp (-i ∫₀ᴰ H)` (eq. (15.39));
* for every `Ω`, `∑_{Ξ ⊆ Ω} W_Ξ` is the evolution with the system-bath interaction switched off
  at the locations outside `Ω`: `W_Ω` performs the ideal operation outside `Ω`;
* `‖W_Ω‖ ≤ ∏_{L ∈ Ω} m_L η` (eq. (15.40)) and `‖∑_{Ξ ⊇ S} W_Ξ‖ ≤ ∏_{L ∈ S} m_L η`
  (eq. (15.42)), `m_L` the number of (time step, qubit) pairs of `L`.

**Scope restriction (finite-dimensional bath):** `NonMarkovianModel.Model` has a bath with a
finite basis; `NonMarkovianLimit.norm_regW_le` and `NonMarkovianLimit.isLocallyBounded_regW`
hold in every C⋆-algebra. -/
theorem Model.faultPathExpansion_of_integrable (M : Model Q B) (hM : M.IsLocal 1) {D : ℕ}
    (hD : 1 ≤ D) (hiS : IntegrableOn M.HS (Set.Icc 0 (D : ℝ)))
    (hiB : IntegrableOn M.HB (Set.Icc 0 (D : ℝ)))
    (hmT : ∀ T, AEStronglyMeasurable (M.HT T) (volume.restrict (Set.Icc 0 (D : ℝ)))) {η : ℝ}
    (hη : ∀ s ∈ Set.Icc (0 : ℝ) D, M.strengthAt s ≤ η) {Loc : Type*} [Fintype Loc]
    [DecidableEq Loc] (cloc : ℕ → Q → Loc) {r : ℕ} (e : Q ≃ Fin (r + 1)) :
    let h : Fin (r + 1) → ℝ → Matrix (Idx Q B) (Idx Q B) ℂ := fun a => M.HT {e.symm a}
    let cl : ℕ → Fin (r + 1) → Loc := fun τ a => cloc τ (e.symm a)
    ∑ Ω, regW M.HS M.HB h cl D Ω = dysonExp M.H D ∧
      (∀ Ω, ∑ Ξ ∈ Ω.powerset, regW M.HS M.HB h cl D Ξ = regEvolution M.HS M.HB h cl D Ω) ∧
      (∀ Ω, ‖regW M.HS M.HB h cl D Ω‖ ≤
        ∏ L ∈ Ω, #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η) ∧
      IsLocallyBounded (regW M.HS M.HB h cl D) fun L =>
        #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) * η := by
  intro h cl
  have hsa : ∀ (X : ℝ → Matrix (Idx Q B) (Idx Q B) ℂ), (∀ s, (X s).IsHermitian) →
      ∀ s, IsSelfAdjoint (X s) := fun X hX s => hX s
  have hmh : ∀ a, AEStronglyMeasurable (h a) (volume.restrict (Set.Icc 0 (D : ℝ))) :=
    fun a => hmT _
  have hηa : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) D, ‖h a s‖ ≤ η :=
    fun a s hs => (M.norm_HT_le_strengthAt _ s).trans (hη s hs)
  have hcount : ∀ L, (locCount cl D L : ℝ) =
      #((range D ×ˢ (univ : Finset Q)).filter fun p => cloc p.1 p.2 = L) := by
    intro L
    unfold locCount
    congr 1
    refine card_nbij' (fun p => (p.1, e.symm p.2)) (fun p => (p.1, e p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      exact hp
    · intro p hp
      simp only [coe_filter, mem_product, mem_range, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
      simpa [cl] using hp
    · intro p _
      simp
    · intro p _
      simp
  refine ⟨?_, sum_subset_regW M.HS M.HB h cl D, fun Ω => ?_, fun S => ?_⟩
  · rw [sum_regW]
    congr 1
    funext s
    rw [Model.H, Model.HSB_eq_sum_singleton hM s]
    congr 1
    exact Equiv.sum_comp e.symm fun q => M.HT {q} s
  · refine (norm_regW_le hD (hsa _ M.isHermitian_HS) (hsa _ M.isHermitian_HB)
      (fun a s => M.isHermitian_HT _ s) hiS hiB hmh hηa Ω).trans (le_of_eq ?_)
    exact prod_congr rfl fun L _ => by rw [hcount L]
  · refine (isLocallyBounded_regW hD (hsa _ M.isHermitian_HS) (hsa _ M.isHermitian_HB)
      (fun a s => M.isHermitian_HT _ s) hiS hiB hmh hηa S).trans (le_of_eq ?_)
    exact prod_congr rfl fun L _ => by simp only [hcount L]

end ModelReg

end NonMarkovianLimit
