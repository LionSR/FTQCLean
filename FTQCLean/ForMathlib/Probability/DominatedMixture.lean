/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.POVM.Helstrom
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.Option

/-!
# Statistical distance under dominated weights

Let the law of a mixture depend on a label with weights `W`, and suppose that every choice of the
components, some of which may be replaced by a fixed law `e`, gives a law close to `g`. Then the
mixture is close to `g` also for weights that are at most `c` times as large
(`statDist_dominated_le`).
-/

open Finset

variable {O ι κ : Type*} [Fintype O] [Fintype ι] [Fintype κ]

/-- Two functions of the same total mass are within `ε` in statistical distance if no event has a
probability larger by more than `ε` under the first one. -/
theorem statDist_le_of_forall_event {f g : O → ℝ} (h : ∑ o, f o = ∑ o, g o) {ε : ℝ}
    (hE : ∀ E : Finset O, ∑ o ∈ E, (f o - g o) ≤ ε) : totalVariationDistance f g ≤ ε := by
  classical
  let E := univ.filter fun o => g o ≤ f o
  have hc := sum_add_sum_compl E fun o => f o - g o
  rw [sum_sub_distrib (s := univ), h, sub_self] at hc
  have h₁ : ∑ o ∈ E, |f o - g o| = ∑ o ∈ E, (f o - g o) :=
    sum_congr rfl fun o ho => abs_of_nonneg (sub_nonneg.mpr (mem_filter.mp ho).2)
  have h₂ : ∑ o ∈ Eᶜ, |f o - g o| = -∑ o ∈ Eᶜ, (f o - g o) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun o ho => abs_of_nonpos ?_
    have : ¬ g o ≤ f o := fun hh => mem_compl.mp ho (mem_filter.mpr ⟨mem_univ _, hh⟩)
    linarith
  rw [totalVariationDistance, ← sum_add_sum_compl E, h₁, h₂]
  linarith [hE E]

/-- An event has a probability larger by at most the statistical distance. -/
theorem sum_sub_le_statDist {f g : O → ℝ} (h : ∑ o, f o = ∑ o, g o) (E : Finset O) :
    ∑ o ∈ E, (f o - g o) ≤ totalVariationDistance f g := by
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans (abs_eventDifference_le_totalVariationDistance h E)

/-- Let `W` be weights on labels, and choose for every label `k` one of the laws `out i` with
`π i = k`, or the fixed law `e`. Suppose that for every such choice the mixture is within `ε` of
`g`. Then the mixture of the laws `out` with weights `w`, such that the labels have weights at most
`c * W`, is within `(2 * c + 1) * ε` of `g`. -/
theorem statDist_dominated_le [DecidableEq κ] {π : ι → κ} {W : κ → ℝ} {w : ι → ℝ} {c ε : ℝ}
    (hW : ∑ k, W k = 1) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) (hc : 0 ≤ c)
    (hd : ∀ k, ∑ i with π i = k, w i ≤ c * W k) {out : ι → O → ℝ} {e g : O → ℝ}
    (ho : ∀ i, ∑ o, out i o = 1) (he : ∑ o, e o = 1) (hg : ∑ o, g o = 1)
    (h : ∀ a : ∀ k, Option {i // π i = k},
      totalVariationDistance (fun o => ∑ k, W k * (a k).elim e (fun i => out i) o) g ≤ ε) :
    totalVariationDistance (fun o => ∑ i, w i * out i o) g ≤ (2 * c + 1) * ε := by
  have hs (a : ∀ k, Option {i // π i = k}) :
      ∑ o, ∑ k, W k * (a k).elim e (fun i => out i) o = 1 := by
    rw [sum_comm, ← hW]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    cases a k with
    | none => rw [Option.elim_none, he, mul_one]
    | some i => rw [Option.elim_some, ho, mul_one]
  have hs' : ∑ o, ∑ i, w i * out i o = 1 := by
    rw [sum_comm, ← hw₁]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, ho, mul_one]
  refine statDist_le_of_forall_event (hs'.trans hg.symm) fun E => ?_
  -- the gain over `e` on the event `E`
  let v (k : κ) (a : Option {i // π i = k}) := ∑ o ∈ E, (a.elim e (fun i => out i) o - e o)
  choose a ha using fun k => Finite.exists_max (v k)
  have h₀ (k) : 0 ≤ v k (a k) := by simpa [v] using ha k none
  have hn : (fun o => ∑ k, W k * e o) = e := by
    funext o
    rw [← sum_mul, hW, one_mul]
  have hn' : totalVariationDistance e g ≤ ε := by
    have hh := h fun _ => none
    simp only [Option.elim_none] at hh
    rwa [hn] at hh
  have hq : ∑ o ∈ E, (e o - g o) ≤ ε := (sum_sub_le_statDist (he.trans hg.symm) E).trans hn'
  have hq' : ∑ o ∈ E, (g o - e o) ≤ ε :=
    (sum_sub_le_statDist (hg.trans he.symm) E).trans ((totalVariationDistance_comm g e).trans_le
        hn')
  have hv : ∑ k, W k * v k (a k) ≤ 2 * ε := by
    have hh := (sum_sub_le_statDist ((hs a).trans hg.symm) E).trans (h a)
    have eq : ∑ k, W k * v k (a k) =
        ∑ o ∈ E, (∑ k, W k * (a k).elim e (fun i => out i) o - g o) + ∑ o ∈ E, (g o - e o) := by
      rw [← sum_add_distrib]
      simp only [v, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hW, one_mul]
      ring
    rw [eq]
    linarith
  have hb : ∑ i, w i * ∑ o ∈ E, (out i o - e o) ≤ c * ∑ k, W k * v k (a k) := by
    calc
      ∑ i, w i * ∑ o ∈ E, (out i o - e o) ≤ ∑ i, w i * v (π i) (a (π i)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha (π i) (some ⟨i, rfl⟩)) (hw i)
      _ = ∑ k, (∑ i with π i = k, w i) * v k (a k) := by
        rw [← sum_fiberwise_of_maps_to (g := π) (fun i _ => mem_univ _)]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun i hi => ?_
        obtain rfl := (mem_filter.mp hi).2
        rfl
      _ ≤ ∑ k, c * W k * v k (a k) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hd k) (h₀ k)
      _ = c * ∑ k, W k * v k (a k) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => mul_assoc _ _ _
  have eq : ∑ o ∈ E, (∑ i, w i * out i o - g o) =
      ∑ i, w i * ∑ o ∈ E, (out i o - e o) + ∑ o ∈ E, (e o - g o) := by
    have hh : ∑ i, w i * ∑ o ∈ E, (out i o - e o) = ∑ o ∈ E, (∑ i, w i * out i o - e o) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun o _ => ?_
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw₁, one_mul]
    rw [hh, ← sum_add_distrib]
    exact sum_congr rfl fun o _ => by ring
  rw [eq]
  have := mul_le_mul_of_nonneg_left hv hc
  linarith
