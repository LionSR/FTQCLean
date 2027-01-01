/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.PauliChannelMemory
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.ScaleEvents
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The local memory with a long-range correlated Gaussian field

The rate of the errors is a random function of space and time. A classical Gaussian field `φ` has a
value at every location of the syndrome extraction. For given `φ`, the errors are independent, and a
location has a Pauli error with the probability `sin² φ`. The field is a sum of fields of the scales
`128^i`, `i < J`, which have a finite range and a standard deviation of at most `lam 128^(-δ i)`.
The correlations of `φ` can decay as slowly as the power `r^(-2δ)` of the distance
(`FieldCorrelation.lean`).

* `gaussian_memory`: **for every `δ > 0`, however small, there is a threshold for `lam`**, which
  does not depend on the size `L` of the code, the number of rounds and the number of scales. The
  error of the translation-invariant local memory for the toric code decays as `exp(-A (L/5000)^κ)`,
  `κ = min δ (1/12)`.

## The question

H. K. Ng and J. Preskill, arXiv:0810.4953, prove a threshold for Gaussian noise if the integral of
the modulus of the correlation function is finite and small. For a power law `r^(-2δ)` in `D`
dimensions with the dynamical exponent `z` this needs `D + z < 2δ`. They say that computation may be
possible if this does not hold. E. Novais, E. Mucciolo and H. Baranger, arXiv:0710.1624, say that
fault tolerance may be possible for `δ < (D + z) / 2`, and that it "would be very interesting to
show in any example that such is, or is not, the case". Here is an example for which it is: a
classical field, for a memory.

## Related work

R. Klesse and S. Frank, arXiv:quant-ph/0505153, study perfect error correction for a dephasing bath,
with one common Gaussian variable for all qubits. For a fixed variance there is no threshold; if the
variance decreases as a power of the size, they conclude that scalable correction is possible. This
is the mechanism of the theorem here, which treats all distances and scales, noisy syndrome
extraction and a local decoder. S. Muirhead and F. Severo, arXiv:2206.10723, prove for Gaussian
fields with any algebraic decay that connections in the set of large values are improbable; the
recursion here is of the same type as in this field. B. Clader et al., arXiv:2101.11631, find that
codes fail for distributions with heavy tails, and A. Sriram et al., arXiv:2409.03325, argue that
rare events on the whole code with a fixed rate in time destroy the threshold; the Gaussian tail
excludes both. We found no earlier proof of the theorem.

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

/-! ### The distribution of the faulty locations -/

/-- The event that `Φ` is the set of faulty locations. -/
def faultEvent (lam δ : ℝ) (Φ : Finset (Fin T × Slot L)) : Set (Var L T J → ℝ) :=
  {x | ∀ l, l ∈ Φ ↔ l ∈ K.faults lam δ x}

theorem measurableSet_faultEvent (lam δ : ℝ) (Φ : Finset (Fin T × Slot L)) :
    MeasurableSet (K.faultEvent lam δ Φ) := by
  have h1 : ∀ l, MeasurableSet {x : Var L T J → ℝ | l ∈ K.faults lam δ x} := fun l =>
    measurableSet_lt (measurable_pi_apply _)
      ((Real.measurable_sin.comp (K.measurable_field lam δ l)).pow_const 2)
  rw [show K.faultEvent lam δ Φ = ⋂ l, {x | l ∈ Φ ↔ l ∈ K.faults lam δ x} by
    ext x; simp [faultEvent]]
  refine MeasurableSet.iInter fun l => ?_
  by_cases hl : l ∈ Φ
  · simpa only [hl, true_iff] using h1 l
  · simp only [hl, false_iff]; exact (h1 l).compl

open Classical in
/-- The probability that the set of faulty locations is in a family. -/
theorem sum_faultEvent (lam δ : ℝ) (𝓕 : Finset (Finset (Fin T × Slot L))) :
    ∑ Φ ∈ 𝓕, (fieldLaw L T J).real (K.faultEvent lam δ Φ) =
      (fieldLaw L T J).real {x | univ.filter (fun l => l ∈ K.faults lam δ x) ∈ 𝓕} := by
  have h : ∀ Φ x, x ∈ K.faultEvent lam δ Φ ↔ univ.filter (fun l => l ∈ K.faults lam δ x) = Φ := by
    intro Φ x
    rw [Finset.ext_iff]
    exact forall_congr' fun l => by rw [mem_filter]; simp [iff_comm]
  rw [← measureReal_biUnion_finset (fun Φ _ Φ' _ hne => Set.disjoint_left.2 fun x hx hx' =>
    hne (((h Φ x).1 hx).symm.trans ((h Φ' x).1 hx'))) fun Φ _ => K.measurableSet_faultEvent _ _ _]
  congr 1
  ext x
  simp only [Set.mem_iUnion, h, exists_prop, exists_eq_right']
  rfl

/-- The labels of the faulty locations have the total probability `1`. -/
theorem sum_errorLaw (lam δ : ℝ) {r : Fin T × Slot L → Label → ℝ}
    (hr : ∀ l, ∑ a with a ≠ 0, r l a = 1) (Φ : Finset (Fin T × Slot L)) :
    ∑ ω with faulty ω = Φ, K.errorLaw lam δ r ω =
      (fieldLaw L T J).real (K.faultEvent lam δ Φ) := by
  classical
  have h1 : (univ.filter fun ω : Fin T × Slot L → Label => faulty ω = Φ) =
      Fintype.piFinset fun l => if l ∈ Φ then univ.filter (fun a : Label => a ≠ 0) else {0} := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, faulty]
    refine forall_congr' fun l => ?_
    by_cases hl : l ∈ Φ <;> simp [hl]
  have h2 : ∀ ω ∈ univ.filter fun ω : Fin T × Slot L → Label => faulty ω = Φ,
      K.errorLaw lam δ r ω = (fieldLaw L T J).real (K.faultEvent lam δ Φ) *
        ∏ l, if ω l = 0 then 1 else r l (ω l) := by
    intro ω hω
    have h3 : ∀ l, ω l ≠ 0 ↔ l ∈ Φ := fun l => by
      rw [← (mem_filter.1 hω).2]; simp [faulty]
    unfold errorLaw faultEvent
    simp only [h3]
  rw [sum_congr rfl h2, ← mul_sum, h1,
    ← prod_univ_sum (fun l => if l ∈ Φ then univ.filter (fun a : Label => a ≠ 0) else {0})
      fun l a => if a = 0 then 1 else r l a]
  rw [prod_eq_one, mul_one]
  intro l _
  split_ifs with hl
  · rw [← hr l]
    exact sum_congr rfl fun a ha => ite_eq_right (mem_filter.1 ha).2
  · simp

/-! ### The probability of a failure -/

/-- **The probability that the memory fails**, for the decoder with the levels `0, …, m`. -/
theorem prob_fails_le (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L)
    {lam lam₀ δ θ q R A β : ℝ} (hθ : θ ^ 2 = (128 : ℝ) ^ (-δ)) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hlam : 0 ≤ lam) (hlam₀ : lam ≤ lam₀) (hR0 : 0 ≤ R)
    (hqR : (lam₀ * R / (1 - θ)) ^ 2 ≤ q) (hA : 2 ≤ A) (hβ : 1 < β) (hβ1 : β ≤ 3 / 2)
    (hq : q ≤ (2 : ℝ)⁻¹ ^ 91 * Real.exp (-A)) (hθβ : β * θ ^ 2 ≤ 1)
    (hR : 2 * (A + 92 + 42 / (β - 1)) ≤ R ^ 2) {x₀ : Set (Var L T J → ℝ)}
    (hx₀ : ∀ x ∈ x₀, ∃ Φ : Finset (Fin T × Slot L), (∀ l ∈ Φ, l ∈ K.faults lam δ x) ∧
      PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ) :
    (fieldLaw L T J).real x₀ ≤ (T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * β ^ (m + 1))) := by
  classical
  set μ := fieldLaw L T J
  set H := K.causes q R θ with hH
  have hq0 : 0 ≤ q := (sq_nonneg _).trans hqR
  have hp := K.prob_causes_le hβ hq0 hq hθ0 hθβ hR0 hR
  set y := Real.exp (-(A * β ^ (m + 1))) with hy
  have hy0 : 0 ≤ y := Real.exp_nonneg _
  let I := (Finset.range J).filter fun i => m + 1 < i
  have hsub : x₀ ⊆ (⋃ u ∈ spaceTime L T, badAt (spaceTime L T) H (m + 1) u) ∪
      ⋃ p ∈ I ×ˢ (univ : Finset (Fin T × Slot L)), H p.1 p.2 := by
    intro x hx
    obtain ⟨Φ, hΦ, hf⟩ := hx₀ x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists, not_and] at hno
    refine restores_of_no_badAt h2 hL (fun l hl => K.exists_cause hθ hθ0 hθ1 hlam hlam₀ hR0 hqR
      (hΦ l hl)) hno.1 (fun i hi l hl => ?_) hf
    have hiJ : i < J := by
      rcases hl with h | ⟨h, -⟩
      · exact absurd h.1 (by omega)
      · exact h
    exact hno.2 (i, l) (mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 hiJ, hi⟩, mem_univ _⟩) hl
  have hbad : μ.real (⋃ u ∈ spaceTime L T, badAt (spaceTime L T) H (m + 1) u) ≤
      (T + 1) * (L : ℝ) ^ 2 * (2⁻¹ * y) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ _u ∈ spaceTime L T, 2⁻¹ * y := sum_le_sum fun u _ => by
          refine (prob_badAt_le (K.measurableSet_causes q R θ) (K.eventOn_causes q R θ) hA hβ.le hβ1
            hp (m + 1) u).trans ?_
          gcongr
          exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by
          rw [sum_const, nsmul_eq_mul, spaceTime, card_product, card_range, card_univ,
            Fintype.card_prod, ZMod.card]
          push_cast; ring
  have hlarge : μ.real (⋃ p ∈ I ×ˢ (univ : Finset (Fin T × Slot L)), H p.1 p.2) ≤
      (T + 1) * (L : ℝ) ^ 2 * (2⁻¹ * y) := by
    have h1 : ∀ i ∈ I, (2 : ℝ)⁻¹ ^ (42 * i + 90) * Real.exp (-(A * β ^ i)) ≤
        (2 : ℝ)⁻¹ ^ 90 * (2 : ℝ)⁻¹ ^ i * y := by
      intro i hi
      rw [← pow_add]
      refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ?_
        (Real.exp_nonneg _) (by positivity)
      refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by linarith)))
      exact pow_le_pow_right₀ hβ.le (mem_filter.1 hi).2.le
    have h3 : ∑ i ∈ I, (2 : ℝ)⁻¹ ^ i ≤ 2 := by
      have h4 : (2 : ℝ)⁻¹ < 1 := by norm_num
      calc _ ≤ ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i :=
            (summable_geometric_of_lt_one (by norm_num) h4).sum_le_tsum _ fun _ _ => by positivity
        _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) h4]; norm_num
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ p ∈ I ×ˢ (univ : Finset (Fin T × Slot L)),
            (2 : ℝ)⁻¹ ^ 90 * (2 : ℝ)⁻¹ ^ p.1 * y := sum_le_sum fun p hp' =>
              (hp p.1 p.2).trans (h1 p.1 (mem_product.1 hp').1)
      _ = Fintype.card (Fin T × Slot L) * ((2 : ℝ)⁻¹ ^ 90 * (∑ i ∈ I, (2 : ℝ)⁻¹ ^ i) * y) := by
          rw [sum_product_right]
          simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum, sum_mul]
      _ ≤ (32 * (T * L ^ 2) : ℕ) * ((2 : ℝ)⁻¹ ^ 90 * 2 * y) := by
          gcongr
          exact card_loc_le
      _ = T * (L : ℝ) ^ 2 * (32 * (2 : ℝ)⁻¹ ^ 90 * 2 * y) := by push_cast; ring
      _ ≤ _ := by
          have h5 : 32 * (2 : ℝ)⁻¹ ^ 90 * 2 ≤ 2⁻¹ := by norm_num
          gcongr
          linarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hbad hlarge).trans (le_of_eq (by ring))))

end ScaleWeights

/-! ### The memory -/

/-- The exponent of the memory. -/
noncomputable def fieldExponent (δ : ℝ) : ℝ := min δ (1 / 12)

/-- The bound for `R²`, in the proof. -/
noncomputable def fieldLevel (δ A : ℝ) : ℝ :=
  2 * (A + 92 + 42 / ((128 : ℝ) ^ fieldExponent δ - 1))

/-- **The threshold** for the strength `lam` of the field. It depends only on the exponent `δ` of
the correlations and on `A`. -/
noncomputable def fieldThreshold (δ A : ℝ) : ℝ :=
  √((2 : ℝ)⁻¹ ^ 91 * Real.exp (-A)) * (1 - (128 : ℝ) ^ (-(δ / 2))) / √(fieldLevel δ A)

theorem one_lt_base {δ : ℝ} (hδ : 0 < δ) : 1 < (128 : ℝ) ^ fieldExponent δ :=
  Real.one_lt_rpow (by norm_num) (lt_min hδ (by norm_num))

theorem fieldLevel_pos {δ A : ℝ} (hδ : 0 < δ) (hA : 2 ≤ A) : 0 < fieldLevel δ A := by
  have h1 := one_lt_base hδ
  have h2 : 0 ≤ 42 / ((128 : ℝ) ^ fieldExponent δ - 1) := div_nonneg (by norm_num) (by linarith)
  unfold fieldLevel
  linarith

theorem fieldThreshold_pos {δ A : ℝ} (hδ : 0 < δ) (hA : 2 ≤ A) : 0 < fieldThreshold δ A := by
  have h1 : (128 : ℝ) ^ (-(δ / 2)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (by linarith)
  have h2 := fieldLevel_pos hδ hA
  unfold fieldThreshold
  have : 0 < 1 - (128 : ℝ) ^ (-(δ / 2)) := by linarith
  positivity

theorem base_le (δ : ℝ) : (128 : ℝ) ^ fieldExponent δ ≤ 3 / 2 := by
  calc (128 : ℝ) ^ fieldExponent δ ≤ (128 : ℝ) ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_right _ _)
    _ ≤ (((3 : ℝ) / 2) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    _ = 3 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- The probability of a failure, with the threshold. -/
theorem prob_fails_le_of_threshold (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L) {δ A lam : ℝ}
    (hδ : 0 < δ) (hA : 2 ≤ A) (K : ScaleWeights L T J) (hlam : 0 ≤ lam)
    (hlam₀ : lam ≤ fieldThreshold δ A) {x₀ : Set (Var L T J → ℝ)}
    (hx₀ : ∀ x ∈ x₀, ∃ Φ : Finset (Fin T × Slot L), (∀ l ∈ Φ, l ∈ K.faults lam δ x) ∧
      PhysicalFails h2 (planeSweeper m) (2000 * 128 ^ m + 30) Φ) :
    (fieldLaw L T J).real x₀ ≤ (T + 1) * (L : ℝ) ^ 2 *
      Real.exp (-(A * ((128 : ℝ) ^ fieldExponent δ) ^ (m + 1))) := by
  have hθ0 : 0 < (128 : ℝ) ^ (-(δ / 2)) := by positivity
  have hθ1 : (128 : ℝ) ^ (-(δ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hθ2 : ((128 : ℝ) ^ (-(δ / 2))) ^ 2 = (128 : ℝ) ^ (-δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
  have hθβ : (128 : ℝ) ^ fieldExponent δ * ((128 : ℝ) ^ (-(δ / 2))) ^ 2 ≤ 1 := by
    rw [hθ2, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by linarith [show fieldExponent δ ≤ δ from min_le_left _ _])
  have hR0 := fieldLevel_pos hδ hA
  have hRpos : 0 < √(fieldLevel δ A) := Real.sqrt_pos.2 hR0
  refine K.prob_fails_le h2 hL (q := (2 : ℝ)⁻¹ ^ 91 * Real.exp (-A)) (R := √(fieldLevel δ A)) hθ2
    hθ0 hθ1 hlam hlam₀ hRpos.le ?_ hA (one_lt_base hδ) (base_le δ) le_rfl hθβ ?_ hx₀
  · have h4 : fieldThreshold δ A * √(fieldLevel δ A) / (1 - (128 : ℝ) ^ (-(δ / 2))) =
        √((2 : ℝ)⁻¹ ^ 91 * Real.exp (-A)) := by
      have h5 : 1 - (128 : ℝ) ^ (-(δ / 2)) ≠ 0 := by linarith
      rw [fieldThreshold, div_mul_cancel₀ _ hRpos.ne', mul_div_cancel_right₀ _ h5]
    rw [h4, Real.sq_sqrt (by positivity)]
  · rw [Real.sq_sqrt hR0.le]
    exact le_rfl

/-- The trace distance for the decoder with the levels `0, …, m`. -/
theorem traceDistance_gaussian_le (h2 : 2 ≤ L) {m : ℕ} (hL : 5000 * 128 ^ m ≤ L) {δ A lam : ℝ}
    (hδ : 0 < δ) (hA : 2 ≤ A) (K : ScaleWeights L T J) (hlam : 0 ≤ lam)
    (hlam₀ : lam ≤ fieldThreshold δ A) {r : Fin T × Slot L → Label → ℝ} (hr : ∀ l a, 0 ≤ r l a)
    (hr1 : ∀ l, ∑ a with a ≠ 0, r l a = 1) {ψ : (Toric.Edge L → F2) → ℂ}
    (hψ : ψ ∈ (toricCode L h2).toStabCode.codeSpace) (hψ1 : star ψ ⬝ᵥ ψ = 1) :
    traceDistance (vecMulVec ψ (star ψ))
      (decodedState (planeSweeper m) (2000 * 128 ^ m + 30) (K.errorLaw lam δ r) ψ) ≤
        (T + 1) * (L : ℝ) ^ 2 * Real.exp (-(A * ((128 : ℝ) ^ fieldExponent δ) ^ (m + 1))) := by
  classical
  have hnn : ∀ ω, 0 ≤ K.errorLaw lam δ r ω := fun ω =>
    mul_nonneg measureReal_nonneg (prod_nonneg fun l _ => by split_ifs <;> simp [hr])
  have htot : ∑ ω, K.errorLaw lam δ r ω = 1 := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := faulty) fun _ _ => mem_univ _]
    simp only [K.sum_errorLaw lam δ hr1, K.sum_faultEvent, mem_univ]
    exact probReal_univ
  refine (traceDistance_decodedState_le h2 _ _ hnn htot hψ hψ1).trans ?_
  simp only [K.sum_errorLaw lam δ hr1, K.sum_faultEvent]
  exact prob_fails_le_of_threshold h2 hL hδ hA K hlam hlam₀ fun x hx =>
    ⟨_, fun l hl => (mem_filter.1 hl).2, (mem_filter.1 hx).2⟩

/-- **A translation-invariant local memory for the toric code with a Gaussian field whose
correlations decay as any power of the distance.** For every `L ≥ 5000` there is one machine without
positions and without a clock, with at most `2 (log₂ L)²` bits for every site and latency at most
`L`, such that the following holds for every `δ > 0`, `A ≥ 2`, every number `T` of rounds and every
number `J` of scales.

Let `φ = ∑ i < J, lam 128^(-δ i) φ_i` on the locations of the syndrome extraction in space and time,
where the `φ_i` are independent Gaussian fields with variance at most `1` and range `128^i / 4`. For
given `φ`, every location has independently with the probability `sin² φ` a Pauli error, with any
distribution `r`. If `lam ≤ fieldThreshold δ A`, which is positive and does not depend on `L`, `T`
and `J`, the decoded state has trace distance at most `(T+1) L² exp(-A (L/5000)^κ)`, `κ = min δ
(1/12)`, to the encoded pure state `ψ`. The probability is averaged over the field.

The field is classical, and the errors are random Pauli errors; see the introduction of this file.
-/
theorem gaussian_memory (hL : 5000 ≤ L) :
    ∃ (B : Type) (_ : Fintype B) (M : InvariantMachine 2 B) (ℓ : ℕ),
      Fintype.card B ≤ 2 ^ (2 * Nat.log 2 L ^ 2) ∧ ℓ ≤ L ∧
      ∀ (δ A : ℝ), 0 < δ → 2 ≤ A → ∀ (T J : ℕ) (K : ScaleWeights L T J) (lam : ℝ), 0 ≤ lam →
        lam ≤ fieldThreshold δ A → ∀ r : Fin T × Slot L → Label → ℝ, (∀ l a, 0 ≤ r l a) →
        (∀ l, ∑ a with a ≠ 0, r l a = 1) →
        ∀ ψ ∈ (toricCode L (le_trans (by norm_num) hL)).toStabCode.codeSpace, star ψ ⬝ᵥ ψ = 1 →
          traceDistance (vecMulVec ψ (star ψ)) (decodedState M ℓ (K.errorLaw lam δ r) ψ) ≤
            (T + 1) * (L : ℝ) ^ 2 *
              Real.exp (-(A * ((L : ℝ) / 5000) ^ fieldExponent δ)) := by
  classical
  set m := Nat.log 128 (L / 5000) with hm
  have hpos : L / 5000 ≠ 0 := by omega
  have h1 : 128 ^ m ≤ L / 5000 := Nat.pow_log_le_self _ hpos
  have h2 : 5000 * 128 ^ m ≤ L := by omega
  have h3 : L < 5000 * 128 ^ (m + 1) := by
    have : L / 5000 < 128 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    omega
  have hone : 1 ≤ 128 ^ m := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨PlaneState m, inferInstance, planeSweeper m, 2000 * 128 ^ m + 30, card_planeState_le h2,
    by omega, fun δ A hδ hA T J K lam hlam hlam₀ r hr hr1 ψ hψ hψ1 => ?_⟩
  refine (traceDistance_gaussian_le _ h2 hδ hA K hlam hlam₀ hr hr1 hψ hψ1).trans ?_
  have hfin : ((L : ℝ) / 5000) ^ fieldExponent δ ≤
      ((128 : ℝ) ^ fieldExponent δ) ^ (m + 1) := by
    have h4 : (L : ℝ) / 5000 ≤ (128 : ℝ) ^ (m + 1) := by
      rw [div_le_iff₀ (by norm_num)]
      have : (L : ℝ) < 5000 * 128 ^ (m + 1) := by exact_mod_cast h3
      linarith
    calc _ ≤ ((128 : ℝ) ^ (m + 1)) ^ fieldExponent δ :=
          Real.rpow_le_rpow (by positivity) h4 (lt_min hδ (by norm_num)).le
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num), mul_comm]
  gcongr

end LocalDecoder.Sweep.Circuit
