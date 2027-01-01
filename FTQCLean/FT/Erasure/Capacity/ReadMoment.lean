/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Moment
import FTQCLean.FT.Noise.TailBounds.BernoulliTilt
import FTQCLean.FT.Noise.TailBounds.Finner
import FTQCLean.FT.Noise.TailBounds.HarrisMoment

/-!
# Loss moments with bounded trigger footprints

Each atom's erasure flag may be an arbitrary Boolean function of its
incident triggers. Finner's inequality compares the physical loss count
to independent Bernoulli variables with enlarged exponents. In the
uniform case the enlargement is the number of sites that read each
trigger, as in the read-k setting of Gavinsky, Lovett, Saks and Srinivasan
(arXiv:1205.1478, Definition 1 and Theorem 1.1).

Logical leakage itself need not be a sum of local functions. When loss is
monotone, the increments of leakage are bounded by the increments of twice
the physical loss count. Positive association then transfers the entire
centered exponential moment bound.
-/

open Finset Real BernoulliLaplace

namespace PatternLoss

variable {ι β : Type*} [DecidableEq β]

/-- The flag at site i reads only triggers whose footprint contains i.
The reciprocal weights form a fractional matching on the input sets. -/
structure Reads (loss : Finset β → Finset ι) (H : β → Finset ι) (b : ι → ℝ) : Prop where
  one : ∀ i, 1 ≤ b i
  pack : ∀ j, ∑ i ∈ H j, (b i)⁻¹ ≤ 1
  local_flag : ∀ j i, i ∉ H j → ∀ A, i ∈ loss (insert j A) ↔ i ∈ loss A

variable {loss : Finset β → Finset ι} {H : β → Finset ι} {b : ι → ℝ}

/-- A trigger affecting at most B sites has the uniform certificate. -/
theorem Reads.uniform {B : ℕ} (hB : 1 ≤ B) (h : ∀ j, (H j).card ≤ B)
    (hf : ∀ j i, i ∉ H j → ∀ A, i ∈ loss (insert j A) ↔ i ∈ loss A) :
    Reads loss H (fun _ => B) where
  one _ := by exact_mod_cast hB
  pack j := by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast h j
  local_flag := hf

variable {p : β → ℝ}

/-- Downward variance proxy. It is the actual variance if the flags are
independent and b is identically one. -/
noncomputable def readVariance [Fintype ι] (b ρ : ι → ℝ) : ℝ :=
  ∑ i, b i * ρ i * (1 - ρ i)

namespace Reads

variable (h : Reads loss H b)

include h in
theorem pos (i) : 0 < b i := lt_of_lt_of_le zero_lt_one (h.one _)

variable [Fintype ι]

include h in
theorem card_le_sum : (Fintype.card ι : ℝ) ≤ ∑ i, b i := by
  simpa using (sum_le_sum (s := univ) fun i _ => h.one i)

variable [DecidableEq ι] [Fintype β]

include h in
/-- **Fractional moment bound** for the number of physically lost sites,
valid at either sign of t. No monotonicity is needed. -/
theorem card_moment (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (t : ℝ) :
    ∑ A, faultWeight p A * exp (t * (loss A).card) ≤
      exp (∑ i, (b i)⁻¹ * log (1 - siteRate loss (faultWeight p) i +
        siteRate loss (faultWeight p) i * exp (t * b i))) := by
  let f (i : ι) (A : Finset β) := if i ∈ loss A then t * b i else 0
  have hf : ∀ j i, i ∉ H j → ∀ A, f i (insert j A) = f i A :=
    fun j i hi A => by simp only [f, h.local_flag j i hi A]
  have he (A) : ∑ i, (b i)⁻¹ * f i A = t * (loss A).card := by
    calc
      _ = ∑ i, if i ∈ loss A then t else 0 := by
        refine sum_congr rfl fun i _ => ?_
        dsimp only [f]
        split_ifs
        · field_simp [(h.pos i).ne']
        · rw [mul_zero]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
        mul_comm]
  have hs (i) : ∑ A, faultWeight p A * exp (f i A) = 1 - siteRate loss (faultWeight p) i +
      siteRate loss (faultWeight p) i * exp (t * b i) := by
    have hh := sum_filter_add_sum_filter_not univ (fun A => i ∈ loss A) (faultWeight p)
    rw [sum_faultWeight] at hh
    rw [← sum_filter_add_sum_filter_not univ (fun A => i ∈ loss A)]
    rw [show ∑ A with i ∈ loss A, faultWeight p A * exp (f i A) =
        siteRate loss (faultWeight p) i * exp (t * b i) by
      rw [siteRate, sum_mul]
      exact sum_congr rfl fun A hA => by rw [show f i A = _ from ite_eq_left (mem_filter.1 hA).2]]
    rw [add_comm]
    congr 1
    refine Eq.trans ?_ (eq_sub_of_add_eq' hh)
    exact sum_congr rfl fun A hA => by simp [f, (mem_filter.1 hA).2]
  have hb := finner H hp hp' (fun i => (inv_pos.2 (h.pos i)).le) h.pack f hf
  simpa only [he, hs] using hb

omit [Fintype ι] in
private theorem rate_nonneg (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (i) :
    0 ≤ siteRate loss (faultWeight p) i :=
  sum_nonneg fun A _ => faultWeight_nonneg hp hp' A

include h in
private theorem card_moment_aux (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {v : ι → ℝ} {t : ℝ}
    (hv : ∀ i, log (1 - siteRate loss (faultWeight p) i +
      siteRate loss (faultWeight p) i * exp (t * b i)) ≤
      siteRate loss (faultWeight p) i * (t * b i) + v i * (t * b i) ^ 2 / 2) :
    ∑ A, faultWeight p A * exp (t * (loss A).card) ≤
      exp (t * (∑ A, faultWeight p A * (loss A).card) + t ^ 2 / 2 * ∑ i, b i * v i) := by
  refine (h.card_moment hp hp' t).trans (exp_le_exp.2 ?_)
  rw [sum_siteRate, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (hv i) (inv_pos.2 (h.pos i)).le).trans_eq ?_
  field_simp [(h.pos i).ne']

omit [DecidableEq ι] in
include h in
/-- A two-sided quadratic estimate independent of the number of triggers. -/
theorem card_moment_le (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (t : ℝ) :
    ∑ A, faultWeight p A * exp (t * (loss A).card) ≤
      exp (t * (∑ A, faultWeight p A * (loss A).card) + t ^ 2 / 8 * ∑ i, b i) := by
  classical
  have hv (i) : siteRate loss (faultWeight p) i ≤ 1 := by
    rw [← sum_faultWeight p]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun a _ _ => faultWeight_nonneg hp hp' a
  refine le_trans (h.card_moment_aux hp hp' (t := t) (v := fun _ => 1 / 4) (fun i => ?_)) ?_
  · refine (log_le_quarter (rate_nonneg hp hp' i) (hv i) _).trans_eq ?_
    ring
  rw [← sum_mul]
  exact le_of_eq (by ring_nf)

include h in
/-- A one-sided estimate using the physical variances, available for
every paired law. -/
theorem card_moment_neg_le (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (Q : ErasurePairing loss (faultWeight p)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ A, faultWeight p A * exp (-t * (loss A).card) ≤
      exp (-t * (∑ A, faultWeight p A * (loss A).card) +
        t ^ 2 / 2 * readVariance b (siteRate loss (faultWeight p))) := by
  let r := siteRate loss (faultWeight p)
  refine le_trans (h.card_moment_aux hp hp' (t := -t) (v := fun i => r i * (1 - r i))
    (fun i => ?_)) ?_
  · have h₀ := log_neg_le_variance (rate_nonneg hp hp' i)
      (Q.siteRate_le_half (sum_faultWeight _) i) (mul_nonneg ht (h.pos i).le)
    rw [neg_mul]
    exact h₀.trans_eq (by unfold r; ring)
  simp only [neg_sq, readVariance, mul_assoc, r, le_refl]

include h in
theorem twice_expected_card_le (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (Q : ErasurePairing loss (faultWeight p)) :
    2 * (∑ A, faultWeight p A * (loss A).card) ≤
      4 * readVariance b (siteRate loss (faultWeight p)) := by
  rw [sum_siteRate, readVariance, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hr := Q.siteRate_le_half (sum_faultWeight _) i
  have hr₀ := rate_nonneg (loss := loss) hp hp' i
  have hb := le_mul_of_one_le_left hr₀ (h.one i)
  nlinarith [mul_nonneg (hr₀.trans hb) (sub_nonneg.2 hr)]

end Reads

variable [Fintype ι] [Fintype β] (S : StabCode ι)

/-- **Transferring the moment bound.** The number of logical Pauli bits
need not be a sum of local terms. Both centered tails are bounded by
those of twice the number of lost sites. -/
theorem logical_moment_le_card_moment (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (t : ℝ) :
    (∑ A, faultWeight p A * exp (t * S.logicalCount (loss A))) ≤
      exp (t * (meanLogical loss S (faultWeight p) -
        2 * ∑ A, faultWeight p A * (loss A).card)) *
      ∑ A, faultWeight p A * exp ((2 * t) * (loss A).card) := by
  let f (A) : ℝ := S.logicalCount (loss A)
  let g (A) : ℝ := 2 * (loss A).card
  have hf : Monotone f := fun _ _ h => Nat.cast_le.2 (S.logicalCount_mono (hm h))
  have hg : Monotone (fun A => g A - f A) := by
    intro A C h
    have hs := S.logicalCount_le_add_of_subset (hm h)
    have hc := card_le_card (hm h)
    dsimp only [f, g]
    have h₀ : (S.logicalCount (loss C) : ℝ) ≤ S.logicalCount (loss A) +
        2 * ((loss C).card - (loss A).card : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hc]
        using Nat.cast_le (α := ℝ) |>.2 hs
    linarith only [h₀]
  have h := centered_le hp hp' hf hg t
  simp only [g, mul_left_comm (faultWeight p _) (2 : ℝ), ← mul_sum,
    ← mul_assoc t (2 : ℝ), mul_comm t (2 : ℝ)] at h
  exact h

/-- The lower-tail comparison bounds the mean inverse class count. -/
theorem inverseClasses_le_card_moment (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) {t : ℝ} (ht : t ≤ log 2) :
    inverseClasses loss S (faultWeight p) ≤
      exp (-t * (meanLogical loss S (faultWeight p) -
        2 * ∑ A, faultWeight p A * (loss A).card)) *
      ∑ A, faultWeight p A * exp (-(2 * t) * (loss A).card) := by
  refine (inverseClasses_le_laplace loss S (faultWeight_nonneg hp hp') ht).trans ?_
  simpa only [mul_neg] using logical_moment_le_card_moment S hm hp hp' (-t)

namespace Reads

variable [DecidableEq ι] (h : Reads loss H b)

omit [DecidableEq ι] in
include h in
/-- A two-sided quadratic bound for logical leakage. No pairing is needed. -/
theorem logical_moment_le (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (t : ℝ) :
    (∑ A, faultWeight p A * exp (t * S.logicalCount (loss A))) ≤
      exp (t * meanLogical loss S (faultWeight p) + t ^ 2 / 2 * ∑ i, b i) := by
  refine (logical_moment_le_card_moment S hm hp hp' t).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.card_moment_le hp hp' (2 * t)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

include h in
/-- A variance-sensitive exponent for every monotone paired law. -/
theorem inverseClasses_le_variance (hm : Monotone loss)
    (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1) (Q : ErasurePairing loss (faultWeight p))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    inverseClasses loss S (faultWeight p) ≤
      exp (-t * meanLogical loss S (faultWeight p) +
        2 * t ^ 2 * readVariance b (siteRate loss (faultWeight p))) := by
  refine (inverseClasses_le_card_moment S hm hp hp' ht').trans ?_
  refine (mul_le_mul_of_nonneg_left
    (h.card_moment_neg_le hp hp' Q (mul_nonneg (by norm_num) ht)) (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Reads

end PatternLoss
