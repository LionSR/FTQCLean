/-
Copyright (c) 2027 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Amplitude
import FTQCLean.FT.Decoding.SyndromePacking.CriticalTilt
import FTQCLean.FT.Decoding.Window.Noise
import FTQCLean.FT.Hamiltonian.FaultPaths.PeriodAmplitudes

/-!
# More local bounds on fault paths and the canonical predicates

The canonical predicates on weights of fault paths are `IsLocalStochastic w p` (probabilities)
and `IsLocallyBounded W p` (norms). This file relates three further formulations to them.

* `SyndromePacking.Critical.Bound p U C w` bounds the moments of the sets disjoint from a set
  `U` of used sites by `C * p ^ #T`, for an unnormalized weight. With `U = ∅`, `C = 1` and total
  mass one it is local stochasticity with the constant rate `p`.
* `WindowCode.MaskBudget N μ p` bounds the moments of the nonempty sets by `N * p ^ #U`, for a
  distribution `μ`. With `N = 1` it is local stochasticity with the constant rate `p`.
* The field `bounded` of `PeriodAmplitudes.Amplitudes` bounds, by `p ^ #Q`, the family indexed by
  the outcomes of the superset sums of the amplitudes. This is `IsLocallyBounded` of the operator
  obtained by stacking the outcomes, in the operator norm.

## Main statements

* `isLocalStochastic_iff_criticalBound`, `IsLocalStochastic.criticalBound`.
* `SyndromePacking.Critical.Bound.isLocalStochastic_fiberWeight`: a general bound, normalized,
  is local stochastic noise on the unused sites.
* `isLocalStochastic_iff_maskBudget_one`, `IsLocalStochastic.maskBudget`.
* `BathFamilies.bounded_iff_norm_stack_le`: `Bounded c K` is the bound `c` on the norm of the
  stacked operator.
* `PeriodAmplitudes.bounded_iff_isLocallyBounded`: the field `Amplitudes.bounded` is
  `IsLocallyBounded` of the stacked amplitudes, with the rate `p` on `A` and `0` outside.
* `PeriodAmplitudes.Amplitudes.isLocallyBounded`: the amplitudes of one outcome are locally
  bounded.
-/

open Finset Matrix

/-! ## Moment bounds with a prefactor -/

section Critical

open SyndromePacking.Critical

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p C : ℝ}
  {U : Finset Loc}

/-- A local stochastic weight whose rates are at most `p` satisfies the moment bound with
prefactor `1`, for any set `U` of used sites. -/
theorem IsLocalStochastic.criticalBound {q : Loc → ℝ} (h : IsLocalStochastic w q)
    (hq : ∀ l, q l ≤ p) (U : Finset Loc) : Bound p U 1 w where
  nonneg := h.nonneg
  moment T _ := by
    rw [one_mul, ← prod_const]
    exact (h.sum_superset_le T).trans (prod_le_prod₀ (fun l _ => h.rate_nonneg l) fun l _ => hq l)

/-- **Local stochasticity with a constant rate** is the moment bound with no used sites and
prefactor `1`, together with total mass one. -/
theorem isLocalStochastic_iff_criticalBound (w : Finset Loc → ℝ) (p : ℝ) :
    IsLocalStochastic w (fun _ => p) ↔ Bound p ∅ 1 w ∧ ∑ Φ, w Φ = 1 := by
  refine ⟨fun h => ⟨h.criticalBound (fun _ => le_rfl) ∅, h.sum_eq_one⟩, fun h => ?_⟩
  refine ⟨h.1.nonneg, h.2, fun S => ?_⟩
  simpa using h.1.moment S (disjoint_empty_left _)

/-- **A moment bound, normalized, is local stochastic noise on the unused sites**: if the total
mass equals the prefactor `C > 0`, then the distribution of `E \ U`, for `E` of weight
`w E / C`, is local stochastic with the constant rate `p`. -/
theorem SyndromePacking.Critical.Bound.isLocalStochastic_fiberWeight (h : Bound p U C w)
    (hp : 0 ≤ p) (hC : 0 < C) (htot : ∑ E, w E = C) :
    IsLocalStochastic (fiberWeight (fun E => E \ U) fun E => C⁻¹ * w E) (fun _ => p) where
  nonneg := fiberWeight_nonneg fun E => mul_nonneg (inv_nonneg.mpr hC.le) (h.nonneg E)
  sum_eq_one := by rw [sum_fiberWeight, ← mul_sum, htot, inv_mul_cancel₀ hC.ne']
  sum_superset_le S := by
    rw [sum_fiberWeight_filter (fun E => E \ U) _ (S ⊆ ·), ← mul_sum, prod_const,
      inv_mul_le_iff₀ hC]
    by_cases hS : Disjoint U S
    · refine le_of_eq_of_le (sum_congr (filter_congr fun E _ => ?_) fun _ _ => rfl)
        (h.moment S hS)
      simp [subset_sdiff, hS.symm]
    · rw [sum_eq_zero fun E hE => ?_]
      · exact mul_nonneg hC.le (pow_nonneg hp _)
      · exact absurd (subset_sdiff.mp (mem_filter.mp hE).2).2.symm hS

end Critical

/-! ## Mask budgets -/

section Mask

open WindowCode

variable {L : ℕ} {μ : Finset (Fin L) → ℝ} {p : ℝ}

/-- A local stochastic distribution of masks with rates at most `p` has the mask budget `N`, for
every `N ≥ 1`. -/
theorem IsLocalStochastic.maskBudget {q : Fin L → ℝ} (h : IsLocalStochastic μ q)
    (hq : ∀ l, q l ≤ p) (hp : 0 ≤ p) {N : ℝ} (hN : 1 ≤ N) : MaskBudget N μ p where
  nonneg := h.nonneg
  total := h.sum_eq_one
  rate := hp
  bound U _ := by
    refine le_trans ?_ (le_mul_of_one_le_left (pow_nonneg hp _) hN)
    rw [← prod_const]
    exact (h.sum_superset_le U).trans (prod_le_prod₀ (fun l _ => h.rate_nonneg l) fun l _ => hq l)

/-- **A mask budget with `N = 1`** is local stochasticity with the constant rate `p`, for a
nonnegative `p`. -/
theorem isLocalStochastic_iff_maskBudget_one (μ : Finset (Fin L) → ℝ) (p : ℝ) (hp : 0 ≤ p) :
    IsLocalStochastic μ (fun _ => p) ↔ MaskBudget 1 μ p := by
  refine ⟨fun h => h.maskBudget (fun _ => le_rfl) hp le_rfl, fun h => ⟨h.nonneg, h.total,
    fun S => ?_⟩⟩
  rcases eq_or_ne S ∅ with rfl | hS
  · simp [h.total]
  · simpa using h.bound S hS

end Mask

/-! ## Amplitudes with outcomes -/

section Stack

open scoped Matrix.Norms.L2Operator
open BathAmplitudes BathFamilies

variable {R N M : Type} [Fintype R] [Fintype N] [Fintype M]

/-- The operators of all outcomes, stacked into one operator. -/
def BathFamilies.stack (K : R → Matrix N M ℂ) : Matrix (R × N) M ℂ :=
  Matrix.of fun q j => K q.1 q.2 j

omit [Fintype R] [Fintype N] [Fintype M] in
/-- Stacking commutes with finite sums. -/
theorem BathFamilies.stack_sum {ι : Type*} (s : Finset ι) (K : ι → R → Matrix N M ℂ) :
    BathFamilies.stack (fun r => ∑ i ∈ s, K i r) = ∑ i ∈ s, BathFamilies.stack (K i) := by
  ext q j
  simp [BathFamilies.stack, Matrix.sum_apply]

private theorem nsq_eq_norm_stack_sq (K : R → Matrix N M ℂ) (x : M → ℂ) :
    nsq (fun r => K r *ᵥ x) = ‖WithLp.toLp 2 (BathFamilies.stack K *ᵥ x)‖ ^ 2 := by
  rw [nsq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem re_dotProduct_self_eq (x : M → ℂ) :
    (star x ⬝ᵥ x).re = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [Complex.sq_norm, Complex.normSq_apply]

/-- **`Bounded c K` is the bound `c` on the operator norm of the stacked operator.** -/
theorem BathFamilies.bounded_iff_norm_stack_le [DecidableEq M] (c : ℝ) (K : R → Matrix N M ℂ) :
    Bounded c K ↔ ‖BathFamilies.stack K‖ ≤ c := by
  constructor
  · intro h
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ h.1 fun x => ?_
    have h2 := h.2 x.ofLp
    rw [nsq_eq_norm_stack_sq, re_dotProduct_self_eq, ← mul_pow] at h2
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg h.1 (norm_nonneg _)) h2
  · intro h
    have hc : 0 ≤ c := (norm_nonneg _).trans h
    refine ⟨hc, fun x => ?_⟩
    rw [nsq_eq_norm_stack_sq, re_dotProduct_self_eq, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (Matrix.l2_opNorm_mulVec _ (WithLp.toLp 2 x)).trans ?_
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable {S : Type} [Fintype S] [DecidableEq S]

private theorem sum_superset_ite {V : Type*} [AddCommMonoid V] (A Q : Finset S)
    (F : Finset S → V) :
    ∑ Φ with Q ⊆ Φ, (if Φ ⊆ A then F Φ else 0) = ∑ Φ ∈ A.powerset with Q ⊆ Φ, F Φ := by
  rw [← sum_filter, filter_filter]
  exact sum_congr (by ext Φ; simp [and_comm]) fun _ _ => rfl

private theorem superset_bound_iff {V : Type*} [SeminormedAddCommGroup V] (A : Finset S) (p : ℝ)
    (F : Finset S → V) :
    (∀ Q ⊆ A, ‖∑ Φ ∈ A.powerset with Q ⊆ Φ, F Φ‖ ≤ p ^ #Q) ↔
      IsLocallyBounded (fun Φ => if Φ ⊆ A then F Φ else 0)
        (fun s => if s ∈ A then p else 0) := by
  have hprod : ∀ Q ⊆ A, ∏ s ∈ Q, (if s ∈ A then p else 0) = p ^ #Q := fun Q hQ => by
    rw [← prod_const]
    exact prod_congr rfl fun s hs => ite_eq_left (hQ hs)
  constructor
  · intro h Q
    rw [sum_superset_ite]
    by_cases hQ : Q ⊆ A
    · rw [hprod Q hQ]
      exact h Q hQ
    · obtain ⟨s, hsQ, hsA⟩ := not_subset.mp hQ
      have he : (A.powerset.filter fun Φ => Q ⊆ Φ) = ∅ :=
        filter_eq_empty_iff.mpr fun Φ hΦ hQΦ => hQ (hQΦ.trans (mem_powerset.mp hΦ))
      rw [he, sum_empty, norm_zero, prod_eq_zero hsQ (ite_eq_right hsA)]
  · intro h Q hQ
    have h1 := h Q
    rwa [sum_superset_ite, hprod Q hQ] at h1

/-- **The field `Amplitudes.bounded` is `IsLocallyBounded`** of the stacked amplitudes of the
fault paths in `A` (zero for other fault paths), with the rate `p` on `A` and `0` outside `A`. -/
theorem PeriodAmplitudes.bounded_iff_isLocallyBounded [DecidableEq M] (A : Finset S) (p : ℝ)
    (K : Finset S → R → Matrix N M ℂ) :
    (∀ Q ⊆ A, Bounded (p ^ #Q) fun r => ∑ Φ ∈ A.powerset with Q ⊆ Φ, K Φ r) ↔
      IsLocallyBounded (fun Φ => if Φ ⊆ A then BathFamilies.stack (K Φ) else 0)
        (fun s => if s ∈ A then p else 0) := by
  rw [← superset_bound_iff]
  refine forall₂_congr fun Q _ => ?_
  rw [BathFamilies.bounded_iff_norm_stack_le, BathFamilies.stack_sum]

/-- A bound for a family bounds every member. -/
private theorem bounded_apply {c : ℝ} {K : R → Matrix N M ℂ} (h : Bounded c K) (r : R) :
    Bounded c fun _ : Unit => K r := by
  refine ⟨h.1, fun x => le_trans ?_ (h.2 x)⟩
  simp only [nsq, univ_unique, sum_singleton]
  refine single_le_sum (f := fun r' => (star (K r' *ᵥ x) ⬝ᵥ (K r' *ᵥ x)).re)
    (fun r' _ => ?_) (mem_univ r)
  rw [re_dotProduct_self_eq]
  exact sq_nonneg _

/-- **The amplitudes of one outcome are locally bounded**, in the operator norm, with the rate
`p` on the locations of the period and `0` outside. This uses less than `Amplitudes.bounded`,
which bounds all outcomes together. -/
theorem PeriodAmplitudes.Amplitudes.isLocallyBounded {X E : Type} [Zero X] [DecidableEq X]
    [Fintype E] [DecidableEq E] {n m : Type} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Finset S} {p : ℝ} {K : Finset S → R → Matrix (n × E) (m × E) ℂ}
    {W : R → Matrix (n × E) (m × E) ℂ} {f : R → (S → X → ℂ) → Matrix n m ℂ}
    (h : PeriodAmplitudes.Amplitudes A p K W f) (r : R) :
    IsLocallyBounded (fun Φ => if Φ ⊆ A then K Φ r else 0)
      (fun s => if s ∈ A then p else 0) := by
  refine (superset_bound_iff A p fun Φ => K Φ r).mp fun Q hQ => ?_
  have h1 := (BathFamilies.bounded_iff_norm_stack_le _ _).mp (bounded_apply (h.bounded Q hQ) r)
  refine le_trans ?_ h1
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  refine le_trans (le_of_eq ?_) (Matrix.l2_opNorm_mulVec
    (BathFamilies.stack fun _ : Unit => ∑ Φ ∈ A.powerset with Q ⊆ Φ, K Φ r) x)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_equiv (Equiv.punitProd _).symm _ _ fun _ => rfl

end Stack
