/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.MetropolisHastings
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Glauber (heat-bath) dynamics

Configurations are maps `σ : V → S` from finitely many sites to finitely many spin values, and
`w > 0` is an unnormalized target weight (for a Gibbs measure, `w σ = exp (-β H σ)`). The
**heat-bath update at site `v`** resamples the spin at `v` from the target conditioned on all
other spins:

  `P_v σ τ = [τ = σ off v] · w τ / Z_v σ`,  `Z_v σ = ∑ₛ w (σ[v ↦ s])`.

* `GlauberDynamics.heatBath_stochastic`, `GlauberDynamics.heatBath_detailedBalance`: each site
  update is a stochastic matrix reversible with respect to `w`, because `Z_v σ = Z_v τ` whenever
  `σ` and `τ` agree off `v`.
* `GlauberDynamics.glauber_stochastic`, `GlauberDynamics.glauber_detailedBalance`,
  `GlauberDynamics.glauber_stationary`: the **random-scan Glauber dynamics**
  `P = (1 / |V|) ∑_v P_v` is reversible, so `w` is stationary.
* `GlauberDynamics.gibbs_stationary`: in particular for Gibbs weights `exp (-β H)`.

## References

* R. J. Glauber, *Time-dependent statistics of the Ising model*, J. Math. Phys. 4 (1963).
* D. A. Levin, Y. Peres and E. L. Wilmer, *Markov Chains and Mixing Times*, §3.3.
-/

open Finset Matrix Doeblin MetropolisHastings

namespace GlauberDynamics

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S]
  (w : (V → S) → ℝ)

/-- `σ` and `τ` agree off `v`. -/
def Agree (v : V) (σ τ : V → S) : Prop := ∀ u, u ≠ v → σ u = τ u

instance (v : V) (σ τ : V → S) : Decidable (Agree v σ τ) := by unfold Agree; infer_instance

/-- The conditional normalizer at site `v`. -/
def Z (v : V) (σ : V → S) : ℝ := ∑ s, w (Function.update σ v s)

/-- The heat-bath update at site `v`. -/
noncomputable def heatBath (v : V) : Matrix (V → S) (V → S) ℝ :=
  fun σ τ => if Agree v σ τ then w τ / Z w v σ else 0

/-- The random-scan Glauber dynamics. -/
noncomputable def glauber : Matrix (V → S) (V → S) ℝ :=
  fun σ τ => (∑ v, heatBath w v σ τ) / Fintype.card V

variable {w}

omit [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] in
theorem agree_symm {v : V} {σ τ : V → S} (h : Agree v σ τ) : Agree v τ σ :=
  fun u hu => (h u hu).symm

omit [Fintype V] [Fintype S] [DecidableEq S] in
theorem agree_iff {v : V} {σ τ : V → S} : Agree v σ τ ↔ τ = Function.update σ v (τ v) := by
  constructor
  · intro h; funext u
    by_cases hu : u = v
    · subst hu; simp
    · simp [Function.update_of_ne hu, h u hu]
  · intro h u hu; rw [h, Function.update_of_ne hu]

omit [Fintype V] [DecidableEq S] in
theorem Z_eq {v : V} {σ τ : V → S} (h : Agree v σ τ) : Z w v σ = Z w v τ := by
  refine sum_congr rfl fun s _ => congrArg w (funext fun u => ?_)
  by_cases hu : u = v
  · subst hu; simp
  · simp [Function.update_of_ne hu, h u hu]

theorem sum_agree (v : V) (σ : V → S) (f : (V → S) → ℝ) :
    ∑ τ, (if Agree v σ τ then f τ else 0) = ∑ s, f (Function.update σ v s) := by
  have : ∀ τ, (if Agree v σ τ then f τ else 0) =
      ∑ s, if τ = Function.update σ v s then f τ else 0 := fun τ => by
    by_cases h : Agree v σ τ
    · simp only [h, ↓reduceIte]
      rw [sum_eq_single (τ v)]
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (agree_iff.1 h))]
      · intro s _ hs
        have : τ ≠ Function.update σ v s := fun e => hs (by rw [e]; simp)
        simp [this]
      · simp
    · simp only [h, ↓reduceIte]
      refine (sum_eq_zero fun s _ => ?_).symm
      have : τ ≠ Function.update σ v s := fun e =>
        h (fun u hu => by rw [e, Function.update_of_ne hu])
      simp [this]
  rw [sum_congr rfl fun τ _ => this τ, sum_comm]
  exact sum_congr rfl fun s _ => by rw [sum_ite_eq']; simp

omit [Fintype V] [DecidableEq S] in
theorem Z_pos (hw : ∀ σ, 0 < w σ) [Nonempty S] (v : V) (σ : V → S) : 0 < Z w v σ :=
  sum_pos (fun _ _ => hw _) univ_nonempty

theorem heatBath_stochastic (hw : ∀ σ, 0 < w σ) [Nonempty S] (v : V) :
    Stochastic (heatBath w v) := by
  refine ⟨fun σ τ => ?_, fun σ => ?_⟩
  · unfold heatBath; split_ifs
    · exact div_nonneg (hw τ).le (Z_pos hw v σ).le
    · exact le_rfl
  · simp only [heatBath]
    rw [sum_agree v σ (fun τ => w τ / Z w v σ), ← sum_div]
    exact div_self (Z_pos hw v σ).ne'

theorem heatBath_detailedBalance (v : V) : DetailedBalance (heatBath w v) w := by
  intro σ τ
  simp only [heatBath]
  by_cases h : Agree v σ τ
  · simp only [h, agree_symm h, ↓reduceIte]
    rw [Z_eq h]; ring
  · have h' : ¬ Agree v τ σ := fun h' => h (agree_symm h')
    simp [h, h']

theorem glauber_stochastic (hw : ∀ σ, 0 < w σ) [Nonempty S] [Nonempty V] :
    Stochastic (glauber w) := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨fun σ τ => div_nonneg (sum_nonneg fun v _ => (heatBath_stochastic hw v).1 σ τ)
    hV.le, fun σ => ?_⟩
  simp only [glauber]
  rw [← sum_div, sum_comm]
  rw [sum_congr rfl fun v _ => (heatBath_stochastic hw v).2 σ, sum_const, card_univ, nsmul_eq_mul,
    mul_one]
  exact div_self hV.ne'

theorem glauber_detailedBalance : DetailedBalance (glauber w) w := by
  intro σ τ
  simp only [glauber, mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun v _ => heatBath_detailedBalance v σ τ

/-- **The target is stationary for Glauber dynamics.** -/
theorem glauber_stationary (hw : ∀ σ, 0 < w σ) [Nonempty S] [Nonempty V] :
    w ᵥ* glauber w = w :=
  stationary_of_detailedBalance (glauber_stochastic hw) glauber_detailedBalance

/-- Gibbs measures are stationary for Glauber dynamics. -/
theorem gibbs_stationary [Nonempty S] [Nonempty V] (β : ℝ) (H : (V → S) → ℝ) :
    (fun σ => Real.exp (-β * H σ)) ᵥ* glauber (fun σ => Real.exp (-β * H σ)) =
      fun σ => Real.exp (-β * H σ) :=
  glauber_stationary fun _ => Real.exp_pos _

end GlauberDynamics
