/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CorrelatedNoise
import FTQCLean.FT.Threshold.ThresholdValue

/-!
# The threshold for exponentially decaying correlations

A protocol family that tolerates a rate for adversarial local stochastic noise tolerates the same
rate for noise with exponentially decaying correlations (`ProtocolFamily.Tolerates.correlated`). So
the threshold of a family (Gottesman, Definition 14.10) is also a threshold for these noises, for
every constant `c`. The constant enters the overhead only through the accuracy `ε / (2 * c + 1)`.
-/

open Finset

universe u v w x

/-- The same noise with another name for the hidden variable. -/
def AdvNoise.reindex {Loc Out I I' : Type*} [Fintype Out] [DecidableEq Loc] [Fintype I]
    [Fintype I'] {N : NoisyCircuit Loc Out} (ν : AdvNoise N I) (e : I' ≃ I) : AdvNoise N I' where
  w := ν.w ∘ e
  w_nonneg i := ν.w_nonneg (e i)
  w_sum := (e.sum_comp ν.w).trans ν.w_sum
  path := ν.path ∘ e
  real i := ν.real (e i)
  rate := ν.rate
  sum_superset_le S := by
    refine le_of_eq_of_le ?_ (ν.sum_superset_le S)
    rw [sum_filter, sum_filter]
    exact e.sum_comp fun i => if S ⊆ ν.path i then ν.w i else 0

theorem AdvNoise.out_reindex {Loc Out I I' : Type*} [Fintype Out] [DecidableEq Loc] [Fintype I]
    [Fintype I'] {N : NoisyCircuit Loc Out} (ν : AdvNoise N I) (e : I' ≃ I) :
    (ν.reindex e).out = ν.out :=
  funext fun o => e.sum_comp fun i => ν.w i * N.out (ν.real i) o

namespace ProtocolFamily

variable {F : ProtocolFamily.{u, v, w, x}}

/-- A family that tolerates the rate `q` simulates every circuit to every accuracy with
polylogarithmic overhead also under correlated noise, for every constant `c`, if the rates `p l` of
the locations are at most `q`. The circuits of the family need realizations without faults. -/
theorem Tolerates.correlated {q : ℝ} (h : F.Tolerates q)
    (h₀ : ∀ C k, Nonempty ((F.tower C k).Real ∅)) :
    ∃ K d : ℝ, ∀ (C : F.Circ) (ε c : ℝ), 0 < ε → 0 ≤ c → ∃ l : ℕ,
      (Fintype.card (F.Loc C l) : ℝ) ≤
        K * max 1 (Real.log (Fintype.card (F.Loc C 0) / (ε / (2 * c + 1)))) ^ d *
          Fintype.card (F.Loc C 0) ∧
      ∀ (I : Type*) [Fintype I] (p : F.Loc C l → ℝ) (ν : CorrelatedNoise (F.tower C l) I c p),
        (∀ L, 0 ≤ p L) → (∀ L, p L ≤ 1) → (∀ L, p L ≤ q) →
        statDist ν.out (F.tower C 0).ideal ≤ ε := by
  obtain ⟨K, d, h⟩ := h
  refine ⟨K, d, fun C ε c hε hc => ?_⟩
  have hc' : 0 < 2 * c + 1 := by positivity
  obtain ⟨l, hl, hν⟩ := h C _ (div_pos hε hc')
  refine ⟨l, hl, fun I _ p ν hp₀ hp₁ hp => ?_⟩
  refine (ν.statDist_out_le hp₀ hp₁ (h₀ C l) (F.tower C 0).isProbDist_ideal
    (ε := ε / (2 * c + 1)) fun μ hμ => ?_).trans_eq (mul_div_cancel₀ _ hc'.ne')
  rw [← μ.out_reindex (Fintype.equivFin _).symm]
  exact hν _ (μ.reindex (Fintype.equivFin _).symm) fun L => (congrFun hμ L).trans_le (hp L)

end ProtocolFamily
