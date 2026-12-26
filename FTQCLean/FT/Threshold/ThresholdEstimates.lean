/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MaximalHoeffding
import FTQCLean.FT.Threshold.ThresholdValue

/-!
# Comparing threshold estimates: noise classes and statistical sampling

Two statements behind the comparison of rigorous proofs and simulations of the threshold.

**Noise classes.** Proofs of the threshold work with the worst noise of a given rate, simulations
with a particular error model. `ProtocolFamily.ToleratesOn 𝓒 p` is `ProtocolFamily.Tolerates p` for
the noises of a class `𝓒` only. A rate tolerated on a class is tolerated on every narrower class
(`ProtocolFamily.ToleratesOn.anti`), so the threshold for adversarial noise is a lower bound on the
threshold for every class (`ProtocolFamily.threshold_le_thresholdOn`). In the other direction an
assumption that excludes part of the noise can only raise the value obtained.

**Sampling with controlled error.** A proof may use statistical sampling in one step, with an error
that is known. Suppose every level of the towers of a family reduces the rate `q` to
`(a + m) q ^ 2`, where `m` is the number of malignant elements of a finite set `Ω` of pairs of
locations and `a` is a constant that has been computed. Draw `N` pairs uniformly and
independently, and let `k` of them be malignant. Then, except with probability
`exp (- N δ ^ 2 / 2)` over the draw, the threshold is at least
`1 / (a + |Ω| (k / N + δ))` (`ProtocolFamily.prob_threshold_lt_sampled_le`, by Hoeffding's
inequality).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 10.4.

## Main definitions

* `ProtocolFamily.ToleratesOn`, `ProtocolFamily.thresholdOn`
* `ProtocolFamily.sampledBound`

## Main statements

* `ProtocolFamily.ToleratesOn.anti`, `ProtocolFamily.thresholdOn_anti`
* `ProtocolFamily.threshold_le_thresholdOn`
* `ProtocolFamily.prob_threshold_lt_sampled_le`
-/

open Finset

universe u v w x

namespace ProtocolFamily

variable (F : ProtocolFamily.{u, v, w, x})

/-! ### Classes of noise -/

/-- A class of noises on the circuits of a family: which adversarial noises on which level of the
tower of which circuit are considered. -/
abbrev NoiseClass : Type _ :=
  ∀ (C : F.Circ) (l : ℕ) (I : Type) [Fintype I], AdvNoise (F.tower C l) I → Prop

/-- The family tolerates the rate `p` for the noises of the class `𝓒`: the statement of
`ProtocolFamily.Tolerates` with the noise restricted to `𝓒`. -/
def ToleratesOn (𝓒 : F.NoiseClass) (p : ℝ) : Prop :=
  ∃ K d : ℝ, ∀ (C : F.Circ) (ε : ℝ), 0 < ε → ∃ l : ℕ,
    (Fintype.card (F.Loc C l) : ℝ) ≤
      K * max 1 (Real.log (Fintype.card (F.Loc C 0) / ε)) ^ d * Fintype.card (F.Loc C 0) ∧
    ∀ (I : Type) [Fintype I] (ν : AdvNoise (F.tower C l) I), 𝓒 C l I ν → (∀ L, ν.rate L ≤ p) →
      statDist ν.out (F.tower C 0).ideal ≤ ε

/-- The threshold of the family for the noises of the class `𝓒`. -/
noncomputable def thresholdOn (𝓒 : F.NoiseClass) : ℝ :=
  sSup {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ F.ToleratesOn 𝓒 p}

variable {F}

/-- Tolerating a rate is tolerating it for all noises. -/
theorem toleratesOn_true_iff {p : ℝ} :
    F.ToleratesOn (fun _ _ _ _ _ ↦ True) p ↔ F.Tolerates p := by
  simp [ToleratesOn, Tolerates]

/-- A rate tolerated for a class of noises is tolerated for every narrower class, with the same
overhead: a proof for the wider class applies to more computers. -/
theorem ToleratesOn.anti {𝓒 𝓓 : F.NoiseClass} {p : ℝ} (h : F.ToleratesOn 𝓒 p)
    (h𝓓 : ∀ (C : F.Circ) (l : ℕ) (I : Type) [Fintype I] (ν : AdvNoise (F.tower C l) I),
      𝓓 C l I ν → 𝓒 C l I ν) : F.ToleratesOn 𝓓 p := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨K, d, fun C ε hε ↦ ?_⟩
  obtain ⟨l, hcard, hacc⟩ := h C ε hε
  exact ⟨l, hcard, fun I _ ν hν hp ↦ hacc I ν (h𝓓 C l I ν hν) hp⟩

/-- A rate tolerated for adversarial noise is tolerated for every class of noises. -/
theorem Tolerates.toleratesOn {p : ℝ} (h : F.Tolerates p) (𝓒 : F.NoiseClass) :
    F.ToleratesOn 𝓒 p :=
  (toleratesOn_true_iff.2 h).anti fun _ _ _ _ _ _ ↦ trivial

/-- The threshold for a narrower class of noises is at least the threshold for a wider one. -/
theorem thresholdOn_anti {𝓒 𝓓 : F.NoiseClass}
    (h𝓓 : ∀ (C : F.Circ) (l : ℕ) (I : Type) [Fintype I] (ν : AdvNoise (F.tower C l) I),
      𝓓 C l I ν → 𝓒 C l I ν) : F.thresholdOn 𝓒 ≤ F.thresholdOn 𝓓 := by
  rcases Set.eq_empty_or_nonempty {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ F.ToleratesOn 𝓒 p} with he | hne
  · rw [thresholdOn, he, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ hp ↦ hp.1.1
  · exact csSup_le_csSup ⟨1, fun _ hp ↦ hp.1.2⟩ hne fun _ hp ↦ ⟨hp.1, hp.2.anti h𝓓⟩

/-- **The threshold for adversarial noise is a lower bound for every error model.** -/
theorem threshold_le_thresholdOn (𝓒 : F.NoiseClass) : F.threshold ≤ F.thresholdOn 𝓒 := by
  have h : F.threshold = F.thresholdOn (fun _ _ _ _ _ ↦ True) := by
    simp only [threshold, thresholdOn, toleratesOn_true_iff]
  rw [h]
  exact thresholdOn_anti fun _ _ _ _ _ _ ↦ trivial

/-! ### Statistical sampling -/

/-- The estimate of the threshold from a sample `x` of `N` elements of `Ω` with margin `δ`:
`1 / (a + |Ω| (k / N + δ))`, where `k` of the sampled elements are malignant, or `1` if this is
larger than `1`. -/
noncomputable def sampledBound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (Mal : Finset Ω) (a δ : ℝ)
    {N : ℕ} (x : Fin N → Ω) : ℝ :=
  min 1 (1 / (a + Fintype.card Ω * (#{i | x i ∈ Mal} / N + δ)))

/-- **A threshold bound with controlled statistical error.** If every level of every tower of the
family reduces the rate `q` to `(a + |Mal|) q ^ 2` and grows by a bounded factor, the estimate of
the threshold from `N` uniform samples exceeds the threshold for at most the fraction
`exp (- N δ ^ 2 / 2)` of the samples (Gottesman, Section 10.4: the error of a proof that uses
statistical methods is controlled and known). -/
theorem prob_threshold_lt_sampled_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (Mal : Finset Ω) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hred : ∀ (I : Type) [Fintype I] (C : F.Circ) k q, 0 ≤ q → q ≤ 1 →
      LevelReduces I (F.tower C (k + 1)) (F.tower C k) q ((a + #Mal) * q ^ 2))
    {B : ℕ} (hB1 : 1 ≤ B)
    (hB : ∀ C k, Fintype.card (F.Loc C (k + 1)) ≤ B * Fintype.card (F.Loc C k))
    {N : ℕ} (hN : 0 < N) :
    (#{x : Fin N → Ω | F.threshold < sampledBound Mal a δ x} : ℝ) / Fintype.card (Fin N → Ω) ≤
      Real.exp (-(N * δ ^ 2 / 2)) := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set M : ℝ := (Fintype.card Ω : ℝ) with hM
  set μ : ℝ := #Mal / M with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hμ1 : μ ≤ 1 := by
    rw [hμ, div_le_one hΩ, hM]
    exact_mod_cast card_le_univ Mal
  let φ : Fin N → Ω → ℝ := fun _ b ↦ μ - if b ∈ Mal then 1 else 0
  have hr1 : ∑ _b : Ω, M⁻¹ = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hΩ.ne']
  have hφ0 : ∀ i, ∑ b, M⁻¹ * φ i b = 0 := by
    intro i
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← hM, hμ,
      mul_div_cancel₀ _ hΩ.ne', sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one,
      sub_self, mul_zero]
  have hφ1 : ∀ i b, |φ i b| ≤ 1 := by
    intro i b
    simp only [φ]
    split_ifs
    · rw [abs_le]
      constructor <;> linarith
    · rw [abs_le]
      constructor <;> linarith
  have hsumc : ∑ _i : Fin N, (1 : ℝ) ^ 2 = N := by simp
  have hH := MaximalHoeffding.maximal_hoeffding (r := fun _ : Ω ↦ M⁻¹)
    (fun _ ↦ by positivity) hr1 φ hφ0 (fun _ ↦ 1) hφ1 (by rw [hsumc]; exact hNR)
    (t := N * δ) (by positivity)
  rw [hsumc] at hH
  have hexp : (N * δ) ^ 2 / (2 * (N : ℝ)) = N * δ ^ 2 / 2 := by
    field_simp
  rw [hexp] at hH
  refine le_trans ?_ hH
  -- the samples counted on the left satisfy the event on the right
  have hevent : ∀ x : Fin N → Ω, F.threshold < sampledBound Mal a δ x →
      ∃ k ≤ N, N * δ ≤ KolmogorovMaximal.S φ k x := by
    intro x hx
    refine ⟨N, le_rfl, ?_⟩
    have hS : KolmogorovMaximal.S φ N x = N * μ - #{i | x i ∈ Mal} := by
      rw [KolmogorovMaximal.S, filter_true_of_mem fun i _ ↦ i.isLt]
      simp only [φ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_boole]
    rw [hS]
    by_contra hlt
    rw [not_le] at hlt
    refine absurd hx (not_lt.2 ?_)
    set κ : ℝ := #{i | x i ∈ Mal} / N with hκ
    have hκ' : (#{i | x i ∈ Mal} : ℝ) = N * κ := by rw [hκ, mul_div_cancel₀ _ hNR.ne']
    have hμκ : μ < κ + δ := by
      rw [hκ', ← mul_sub] at hlt
      have := lt_of_mul_lt_mul_left hlt hNR.le
      linarith
    have hκ0 : 0 ≤ κ := by positivity
    have hle : a + #Mal ≤ a + M * (κ + δ) := by
      have h1 : (#Mal : ℝ) = M * μ := by rw [hμ, mul_div_cancel₀ _ hΩ.ne']
      rw [h1]
      gcongr
    have hc : 0 < a + M * (κ + δ) := by positivity
    refine le_threshold_of_forall (min_le_left _ _) fun p hp0 hp ↦ ?_
    have hp : p < min 1 (1 / (a + M * (κ + δ))) := hp
    set p' := (p + min 1 (1 / (a + M * (κ + δ)))) / 2 with hp'
    have hpp' : p ≤ p' := by linarith
    have hp'0 : 0 < p' := by linarith
    have hp'1 : p' ≤ 1 := by linarith [min_le_left 1 (1 / (a + M * (κ + δ)))]
    have hp'c : p' < 1 / (a + M * (κ + δ)) := by
      linarith [min_le_right 1 (1 / (a + M * (κ + δ)))]
    exact (tolerates_of_levelReduces hc hp'0 hp'c (fun I _ C k q hq0 hq ↦
      (hred I C k q hq0 (hq.trans hp'1)).mono_right (by gcongr)) hB1 hB).mono hpp'
  rw [EfronStein.E, card_filter, Nat.cast_sum, sum_div]
  refine sum_le_sum fun x _ ↦ ?_
  rw [prod_const, card_univ, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← hM, div_eq_inv_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hx : F.threshold < sampledBound Mal a δ x
  · rw [ite_eq_left hx, ite_eq_left (hevent x hx), Nat.cast_one]
  · rw [ite_eq_right hx, Nat.cast_zero]
    split_ifs <;> norm_num

end ProtocolFamily
