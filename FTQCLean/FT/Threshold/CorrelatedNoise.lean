/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.DominatedMixture
import FTQCLean.FT.Threshold.NoisyCircuit

/-!
# Exponentially decaying correlations

Aharonov and Ben-Or allow any distribution of the fault paths in which a path with `k` faults among
`v` locations has probability at most `c * η ^ k * (1 - η) ^ (v - k)`. A `CorrelatedNoise` is such
a noise on a `NoisyCircuit`, with a rate for every location and a hidden variable that may decide
the fault path and the faulty operations. For `c > 1` it need not be local stochastic with the same
rates.

Accuracy under independent faults, for every choice of the faulty operations, gives accuracy
under correlated faults of the same rates (`CorrelatedNoise.statDist_out_le`). The error grows by
the factor `2 * c + 1`. So every threshold theorem for `AdvNoise` holds for correlated noise, with
the same threshold.

Source: D. Aharonov, M. Ben-Or, *Fault-Tolerant Quantum Computation with Constant Error Rate*,
SIAM J. Comput. 38 (2008), the section "Robustness against exponentially decaying correlations".
Their proof bounds the weight of the bad fault paths again.
-/

open Finset

variable {Loc Out : Type*} [Fintype Out] [Fintype Loc] [DecidableEq Loc]

omit [Fintype Out] in
/-- The probability of a fault path under independent faults with one rate `η`. -/
theorem faultWeight_eq_pow (η : ℝ) (Φ : Finset Loc) :
    faultWeight (fun _ => η) Φ = η ^ Φ.card * (1 - η) ^ (Fintype.card Loc - Φ.card) := by
  rw [faultWeight, prod_const, prod_const, card_compl]

/-- Noise on the circuit `N` with a hidden variable `I`, under which a fault path has probability at
most `c` times its probability under independent faults with rates `p`. -/
structure CorrelatedNoise (N : NoisyCircuit Loc Out) (I : Type*) [Fintype I] (c : ℝ)
    (p : Loc → ℝ) where
  /-- The probability of a value of the hidden variable. -/
  w : I → ℝ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  /-- The fault path chosen for a value of the hidden variable. -/
  path : I → Finset Loc
  /-- The realization chosen for a value of the hidden variable. -/
  real : ∀ i, N.Real (path i)
  sum_path_le : ∀ Φ, ∑ i with path i = Φ, w i ≤ c * faultWeight p Φ

namespace CorrelatedNoise

variable {N : NoisyCircuit Loc Out} {I : Type*} [Fintype I] {c ε : ℝ} {p : Loc → ℝ}

/-- The outcome distribution of the circuit under the noise `ν`. -/
def out (ν : CorrelatedNoise N I c p) (x : Out) : ℝ :=
  ∑ i, ν.w i * N.out (ν.real i) x

theorem isProbDist_out (ν : CorrelatedNoise N I c p) : IsProbDist ν.out where
  nonneg x := sum_nonneg fun i _ =>
    mul_nonneg (ν.w_nonneg i) ((N.isProbDist_out (ν.real i)).nonneg x)
  sum_eq_one := by
    unfold out
    rw [sum_comm]
    simp_rw [← mul_sum, (N.isProbDist_out (ν.real _)).sum_eq_one, mul_one, ν.w_sum]

theorem one_le (ν : CorrelatedNoise N I c p) : 1 ≤ c := by
  have h := sum_le_sum fun Φ (_ : Φ ∈ univ) => ν.sum_path_le Φ
  rwa [sum_fiberwise_of_maps_to (fun i _ => mem_univ _), ν.w_sum, ← mul_sum, sum_faultWeight,
    mul_one] at h

/-- Independent faults, with a realization for every fault path, are the case `c = 1`. -/
def ofIndependent (N : NoisyCircuit Loc Out) (hp₀ : ∀ l, 0 ≤ p l) (hp₁ : ∀ l, p l ≤ 1)
    (real : ∀ Φ, N.Real Φ) : CorrelatedNoise N (Finset Loc) 1 p where
  w := faultWeight p
  w_nonneg := faultWeight_nonneg hp₀ hp₁
  w_sum := sum_faultWeight p
  path := id
  real := real
  sum_path_le Φ := by simp [sum_filter]

/-- If the outcome distribution is within `ε` of `g` under every adversarial local stochastic noise
with rates `p`, then it is within `(2 * c + 1) * ε` of `g` under correlated noise. The circuit needs
a realization without faults. -/
theorem statDist_out_le (ν : CorrelatedNoise N I c p) (hp₀ : ∀ l, 0 ≤ p l) (hp₁ : ∀ l, p l ≤ 1)
    (h₀ : Nonempty (N.Real ∅)) {g : Out → ℝ} (hg : IsProbDist g)
    (h : ∀ ν : AdvNoise N (Finset Loc), ν.rate = p → statDist ν.out g ≤ ε) :
    statDist ν.out g ≤ (2 * c + 1) * ε := by
  obtain ⟨r⟩ := h₀
  refine statDist_dominated_le (π := ν.path) (W := faultWeight p) (sum_faultWeight p) ν.w_nonneg
    ν.w_sum (zero_le_one.trans ν.one_le) ν.sum_path_le
    (fun i => (N.isProbDist_out (ν.real i)).sum_eq_one) N.isProbDist_ideal.sum_eq_one hg.sum_eq_one
    fun a => ?_
  -- the noise with the realizations `a`, switched off where `a` has none
  let run (Φ : Finset Loc) : Σ Φ, N.Real Φ := (a Φ).elim ⟨∅, r⟩ fun i => ⟨ν.path i, ν.real i⟩
  have hs (Φ) : (run Φ).1 ⊆ Φ := by
    unfold run
    cases a Φ with
    | none => exact empty_subset _
    | some i => exact i.property.subset
  have hr (Φ) : N.out (run Φ).2 = (a Φ).elim N.ideal fun i => N.out (ν.real i) := by
    unfold run
    cases a Φ with
    | none => exact N.out_empty r
    | some i => rfl
  let μ : AdvNoise N (Finset Loc) :=
    { w := faultWeight p
      w_nonneg := faultWeight_nonneg hp₀ hp₁
      w_sum := sum_faultWeight p
      path := fun Φ => (run Φ).1
      real := fun Φ => (run Φ).2
      rate := p
      sum_superset_le := fun S =>
        (sum_le_sum_of_subset_of_nonneg
          (monotone_filter_right _ fun Φ _ (hS : S ⊆ (run Φ).1) => hS.trans (hs Φ))
          fun Φ _ _ => faultWeight_nonneg hp₀ hp₁ Φ).trans
        ((isLocalStochastic_faultWeight hp₀ hp₁).sum_superset_le S) }
  refine le_of_eq_of_le (congrArg (statDist · g) ?_) (h μ rfl)
  funext o
  exact sum_congr rfl fun Φ _ => congrArg _ (congrFun (hr Φ) o).symm

end CorrelatedNoise
