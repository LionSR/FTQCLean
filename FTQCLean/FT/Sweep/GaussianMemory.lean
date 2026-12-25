/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Sweep.PauliChannelMemory
import FTQCLean.FT.Sweep.ScaleEvents
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The local memory with a long-range correlated Gaussian field

The rate of the errors is a random function of space and time. A classical Gaussian field `φ` has a
value at every location of the syndrome extraction. For given `φ`, the errors are independent, and a
location has a Pauli error with the probability `sin² φ`. The field is a sum of fields of the scales
`128^i`, `i < J`, which have a finite range and the standard deviation `lam 128^(-δ i)`. So the
correlations of `φ` can decay as slowly as the power `r^(-2δ)` of the distance.

* `prob_causes_le`, `exists_cause`: the causes of the faults of every scale and their probability.

## The question

H. K. Ng and J. Preskill, arXiv:0810.4953, prove a threshold for Gaussian noise if the integral of
the modulus of the correlation function is finite and small. For a power law `r^(-2δ)` in `D`
dimensions with the dynamical exponent `z` this needs `D + z < 2δ`. They say that computation may be
possible if this does not hold. E. Novais, E. Mucciolo and H. Baranger, arXiv:0710.1624, say that
fault tolerance may be possible for `δ < (D + z) / 2`, and that it "would be very interesting to
show in any example that such is, or is not, the case". Here is an example for which it is: a
classical field, for a memory.

## Limits

* The field is classical. A quantum bath also has a commutator, which gives interactions of the
  qubits with each other; this is not treated, and `power_law_no_memory` shows that such
  interactions can destroy the memory.
* The errors are random Pauli errors with the probability `sin² φ`, as for rotations by the angle
  `φ` in a random Pauli frame. Coherent rotations are not treated.
* The correlations decay in space and in time. A field that is constant in time is not covered.
* The last syndrome measurement and the decoder have no faults, and the bound for `lam` is very
  small.
-/

open Finset MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant Peeling UnionFind
open Toric.Extraction (Slot)

variable {L T J : ℕ} [NeZero L]

/-! ### The field -/

/-- The independent variables: a uniform variable for every location, which decides about the error,
and a Gaussian variable for every scale and location. -/
abbrev Var (L T J : ℕ) : Type := (Fin T × Slot L) ⊕ (Fin J × (Fin T × Slot L))

/-- The distributions of the variables: uniform on `[0, 1]`, or standard Gaussian. -/
noncomputable def varLaw : Var L T J → Measure ℝ
  | .inl _ => volume.restrict (Set.Icc 0 1)
  | .inr _ => gaussianReal 0 1

instance (ξ : Var L T J) : IsProbabilityMeasure (varLaw ξ) := by
  rcases ξ with l | c
  · exact ⟨by simp [varLaw]⟩
  · exact inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))

/-- The probability measure of all variables. -/
noncomputable def fieldLaw (L T J : ℕ) [NeZero L] : Measure (Var L T J → ℝ) := Measure.pi varLaw

instance : IsProbabilityMeasure (fieldLaw L T J) := by unfold fieldLaw; infer_instance

/-- The position of a variable. -/
def varPos : Var L T J → Pt₂ L := Sum.elim placeOf fun c => placeOf c.2

/-- **The weights of the fields of all scales.** The field of the scale `i` at `l` is a combination
of independent Gaussian variables `c` with the weights `w i l c`, a moving average. It has variance
at most `1`, and the range `128^i / 4`, `0` for `i = 0`. -/
structure ScaleWeights (L T J : ℕ) [NeZero L] where
  /-- the weights -/
  w : Fin J → Fin T × Slot L → Fin T × Slot L → ℝ
  sum_sq_le : ∀ i l, ∑ c, w i l c ^ 2 ≤ 1
  range : ∀ i l c, w i l c ≠ 0 → Nr₂ (causeRange i) (placeOf l) (placeOf c)

namespace ScaleWeights

variable (K : ScaleWeights L T J)

/-- The normalized field of the scale `i`. -/
def part (i : Fin J) (l : Fin T × Slot L) (x : Var L T J → ℝ) : ℝ :=
  ∑ c, K.w i l c * x (.inr (i, c))

/-- **The field** `φ = ∑ i, lam 128^(-δ i) φ_i`. -/
noncomputable def field (lam δ : ℝ) (l : Fin T × Slot L) (x : Var L T J → ℝ) : ℝ :=
  ∑ i : Fin J, lam * ((128 : ℝ) ^ (-δ)) ^ (i : ℕ) * K.part i l x

theorem measurable_part (i : Fin J) (l : Fin T × Slot L) : Measurable (K.part i l) :=
  Finset.measurable_sum _ fun _ _ => (measurable_pi_apply _).const_mul _

theorem measurable_field (lam δ : ℝ) (l : Fin T × Slot L) : Measurable (K.field lam δ l) :=
  Finset.measurable_sum _ fun i _ => (K.measurable_part i l).const_mul _

/-- **The faulty locations**: for given `φ` they are independent, with the probabilities `sin² φ`.
-/
def faults (lam δ : ℝ) (x : Var L T J → ℝ) : Set (Fin T × Slot L) :=
  {l | x (.inl l) < Real.sin (K.field lam δ l x) ^ 2}

/-- **The distribution of the errors.** A faulty location `l` has the label `a ≠ 0` with the
probability `r l a`. -/
noncomputable def errorLaw (lam δ : ℝ) (r : Fin T × Slot L → Label → ℝ)
    (ω : Fin T × Slot L → Label) : ℝ :=
  (fieldLaw L T J).real {x | ∀ l, ω l ≠ 0 ↔ l ∈ K.faults lam δ x} *
    ∏ l, if ω l = 0 then 1 else r l (ω l)

/-! ### The tails -/

theorem hasSubgaussianMGF_part (i : Fin J) (l : Fin T × Slot L) :
    HasSubgaussianMGF (K.part i l) 1 (fieldLaw L T J) := by
  classical
  have h1 : ∀ c, HasSubgaussianMGF (fun x : Var L T J → ℝ => x (.inr (i, c))) 1
      (fieldLaw L T J) := by
    intro c
    have hp : MeasurePreserving (fun x : Var L T J → ℝ => x (.inr (i, c))) (fieldLaw L T J)
        (gaussianReal 0 1) := measurePreserving_eval varLaw (.inr (i, c))
    refine ⟨fun t => ?_, fun t => ?_⟩
    · exact hp.integrable_comp_of_integrable (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
    · rw [← mgf_id_map hp.measurable.aemeasurable, hp.map_eq, mgf_id_gaussianReal]
      simp
  have hind : iIndepFun (fun (c : Fin T × Slot L) (x : Var L T J → ℝ) =>
      K.w i l c * x (.inr (i, c))) (fieldLaw L T J) := by
    have h2 : iIndepFun (fun (ξ : Var L T J) (x : Var L T J → ℝ) => x ξ) (fieldLaw L T J) :=
      iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
    exact (h2.precomp (g := fun c => .inr (i, c)) fun a b h => by simpa using h).comp
      (fun c y => K.w i l c * y) fun c => measurable_const_mul _
  have h3 := HasSubgaussianMGF.sum_of_iIndepFun hind (s := univ) fun c _ =>
    (h1 c).const_mul (K.w i l c)
  refine ⟨h3.integrable_exp_mul, fun t => (h3.mgf_le t).trans (Real.exp_le_exp.2 ?_)⟩
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg t)) two_pos.le
  rw [NNReal.coe_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun c _ => ?_)) (K.sum_sq_le i l)
  exact mul_one _

/-- The tail bound for the field of one scale. -/
theorem prob_part_le (i : Fin J) (l : Fin T × Slot L) {y : ℝ} (hy : 0 ≤ y) :
    (fieldLaw L T J).real {x | y < |K.part i l x|} ≤ 2 * Real.exp (-(y ^ 2 / 2)) := by
  have h1 := (K.hasSubgaussianMGF_part i l).measure_ge_le hy
  have h2 := (K.hasSubgaussianMGF_part i l).neg.measure_ge_le hy
  have h3 : -y ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -(y ^ 2 / 2) := by push_cast; ring
  rw [h3] at h1 h2
  calc _ ≤ (fieldLaw L T J).real ({x | y ≤ K.part i l x} ∪ {x | y ≤ (-K.part i l) x}) :=
        measureReal_mono (show {x | y < |K.part i l x|} ⊆ _ from fun x hx => by
          have hx' : y < |K.part i l x| := hx
          rcases lt_abs.1 hx' with h | h
          · exact .inl h.le
          · exact .inr h.le)
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

/-! ### The causes of the faults -/

/-- The causes of the scale `i`: the field of this scale is larger than `R θ^i`, in units of
`θ^(2i)`; and for `i = 0`, the uniform variable is smaller than `q`. -/
def causes (q R θ : ℝ) (i : ℕ) (l : Fin T × Slot L) : Set (Var L T J → ℝ) :=
  {x | i = 0 ∧ x (.inl l) < q} ∪ {x | ∃ h : i < J, R * (θ ^ i)⁻¹ < |K.part ⟨i, h⟩ l x|}

theorem measurableSet_causes (q R θ : ℝ) (i : ℕ) (l : Fin T × Slot L) :
    MeasurableSet (K.causes q R θ i l) := by
  refine MeasurableSet.union ?_ ?_
  · by_cases hi : i = 0
    · simpa only [hi, true_and] using measurableSet_lt (measurable_pi_apply _) measurable_const
    · simp [hi]
  · by_cases hi : i < J
    · simp only [hi, exists_true_left]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (K.measurable_part ⟨i, hi⟩ l))
    · simp [hi]

theorem eventOn_causes (q R θ : ℝ) (i : ℕ) (l : Fin T × Slot L) :
    EventOn {ξ | Nr₂ (causeRange i) (placeOf l) (varPos ξ)} (K.causes q R θ i l) := by
  intro x y hxy
  refine or_congr (and_congr_right fun _ => ?_) (exists_congr fun h => ?_)
  · rw [hxy (.inl l) (nr₂_refl _ _ |>.mono (Nat.zero_le _))]
  · have : K.part ⟨i, h⟩ l x = K.part ⟨i, h⟩ l y := sum_congr rfl fun c _ => by
      by_cases hc : K.w ⟨i, h⟩ l c = 0
      · rw [hc, zero_mul, zero_mul]
      · rw [hxy (.inr (⟨i, h⟩, c)) (K.range _ _ _ hc)]
    rw [this]

/-- **A fault has a cause.** -/
theorem exists_cause {lam lam₀ δ θ q R : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR : 0 ≤ R)
    (hq : (lam₀ * R / (1 - θ)) ^ 2 ≤ q) {x : Var L T J → ℝ} {l : Fin T × Slot L}
    (hl : l ∈ K.faults lam δ x) : ∃ i, x ∈ K.causes q R θ i l := by
  by_contra hno
  push Not at hno
  have h1 : ∀ i : Fin J, |K.part i l x| ≤ R * (θ ^ (i : ℕ))⁻¹ := fun i =>
    not_lt.1 fun h => hno i (.inr ⟨i.isLt, h⟩)
  have h2 : q ≤ x (.inl l) := not_lt.1 fun h => hno 0 (.inl ⟨rfl, h⟩)
  have h3 : |K.field lam δ l x| ≤ lam₀ * R / (1 - θ) := by
    calc |K.field lam δ l x| ≤ ∑ i : Fin J, |lam * ((128 : ℝ) ^ (-δ)) ^ (i : ℕ) * K.part i l x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin J, lam₀ * R * θ ^ (i : ℕ) := by
          refine sum_le_sum fun i _ => ?_
          have hθi : 0 < θ ^ (i : ℕ) := by positivity
          rw [← hθ, abs_mul, abs_of_nonneg (by positivity), ← pow_mul, mul_comm 2, pow_mul]
          calc lam * (θ ^ (i : ℕ)) ^ 2 * |K.part i l x|
              ≤ lam₀ * (θ ^ (i : ℕ)) ^ 2 * (R * (θ ^ (i : ℕ))⁻¹) :=
                mul_le_mul (by gcongr) (h1 i) (abs_nonneg _) (by
                  have := hlam.trans hlam₀; positivity)
            _ = _ := by field_simp
      _ = lam₀ * R * ∑ i ∈ Finset.range J, θ ^ i := by
          rw [← mul_sum, Fin.sum_univ_eq_sum_range fun i => θ ^ i]
      _ ≤ lam₀ * R * (1 - θ)⁻¹ := by
          have := hlam.trans hlam₀
          gcongr
          rw [← tsum_geometric_of_lt_one hθ0.le hθ1]
          exact (summable_geometric_of_lt_one hθ0.le hθ1).sum_le_tsum _ fun _ _ => by positivity
      _ = _ := by rw [div_eq_mul_inv]
  have h4 : Real.sin (K.field lam δ l x) ^ 2 ≤ q := by
    refine le_trans ?_ hq
    rw [← sq_abs (Real.sin _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans h3) 2
  exact absurd (lt_of_lt_of_le hl h4) (not_lt.2 h2)

/-- **The probability of the causes.** -/
theorem prob_causes_le {A β q R θ : ℝ} (hβ : 1 < β) (hq0 : 0 ≤ q)
    (hq : q ≤ (2 : ℝ)⁻¹ ^ 91 * Real.exp (-A)) (hθ0 : 0 < θ) (hθβ : β * θ ^ 2 ≤ 1) (hR0 : 0 ≤ R)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) (i : ℕ) (l : Fin T × Slot L) :
    (fieldLaw L T J).real (K.causes q R θ i l) ≤
      (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) := by
  have h1 : (fieldLaw L T J).real {x | i = 0 ∧ x (.inl l) < q} ≤
      (2 : ℝ)⁻¹ ^ (42 * i + 91) * Real.exp (-(A * β ^ i)) := by
    by_cases hi : i = 0
    · subst hi
      simp only [true_and, mul_zero, zero_add, pow_zero, mul_one]
      refine le_trans ?_ hq
      have hp : MeasurePreserving (fun x : Var L T J → ℝ => x (.inl l)) (fieldLaw L T J)
          (volume.restrict (Set.Icc 0 1)) := measurePreserving_eval varLaw (.inl l)
      have h2 := hp.measureReal_preimage (s := Set.Iio q) measurableSet_Iio.nullMeasurableSet
      refine (le_of_eq h2).trans ?_
      rw [measureReal_restrict_apply measurableSet_Iio]
      calc volume.real (Set.Iio q ∩ Set.Icc 0 1) ≤ volume.real (Set.Icc 0 q) :=
            measureReal_mono (fun y hy => ⟨hy.2.1, (Set.mem_Iio.1 hy.1).le⟩) (by simp)
        _ = q := by simp [Real.volume_real_Icc, hq0]
    · simp only [hi, false_and]
      rw [show {x : Var L T J → ℝ | False} = ∅ from rfl, measureReal_empty]
      positivity
  have h2 : (fieldLaw L T J).real {x | ∃ h : i < J, R * (θ ^ i)⁻¹ < |K.part ⟨i, h⟩ l x|} ≤
      (2 : ℝ)⁻¹ ^ (42 * i + 91) * Real.exp (-(A * β ^ i)) := by
    by_cases hi : i < J
    · simp only [hi, exists_true_left]
      refine (K.prob_part_le ⟨i, hi⟩ l (by positivity)).trans ?_
      have hβi : 1 ≤ β ^ i := one_le_pow₀ hβ.le
      have h3 : β ^ i ≤ ((θ ^ i)⁻¹) ^ 2 := by
        rw [inv_pow, le_inv_comm₀ (by positivity) (by positivity), ← pow_mul, mul_comm i, pow_mul,
          ← inv_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ i
        rw [le_inv_comm₀ (by positivity) (by positivity)]
        exact (le_inv_comm₀ (by linarith) (by positivity)).2 (by
          rw [← one_div, le_div_iff₀ (by linarith)]; linarith)
      have h4 : (i : ℝ) * (β - 1) ≤ β ^ i := by
        have := one_add_mul_le_pow (a := β - 1) (by linarith) i
        rw [add_sub_cancel] at this
        linarith
      have h5 : (42 * i : ℝ) ≤ 42 / (β - 1) * β ^ i := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      have h6 : A * β ^ i + (42 * i + 92) ≤ (R * (θ ^ i)⁻¹) ^ 2 / 2 := by
        have h7 : 0 ≤ 42 / (β - 1) := div_nonneg (by norm_num) (by linarith)
        calc _ ≤ (A + 92 + 42 / (β - 1)) * β ^ i := by
              rw [add_mul, add_mul]
              linarith
          _ ≤ R ^ 2 / 2 * ((θ ^ i)⁻¹) ^ 2 :=
              mul_le_mul (by linarith) h3 (by positivity) (by positivity)
          _ = _ := by ring
      have h8 : Real.exp (-((42 * i + 92 : ℕ) : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (42 * i + 92) := by
        generalize 42 * i + 92 = k
        rw [Real.exp_neg, inv_pow, ← Real.exp_one_pow]
        refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ?_ _)
        linarith [Real.add_one_le_exp (1 : ℝ)]
      calc 2 * Real.exp (-((R * (θ ^ i)⁻¹) ^ 2 / 2))
          ≤ 2 * (Real.exp (-((42 * i + 92 : ℕ) : ℝ)) * Real.exp (-(A * β ^ i))) := by
            rw [← Real.exp_add]
            gcongr
            push_cast
            linarith
        _ ≤ 2 * ((2 : ℝ)⁻¹ ^ (42 * i + 92) * Real.exp (-(A * β ^ i))) := by gcongr
        _ = _ := by rw [pow_succ _ (42 * i + 91)]; ring
    · simp only [hi, IsEmpty.exists_iff]
      rw [show {x : Var L T J → ℝ | False} = ∅ from rfl, measureReal_empty]
      positivity
  refine (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  rw [pow_succ _ (42 * i + 90)]
  ring

end ScaleWeights

end LocalDecoder.Sweep.Circuit
