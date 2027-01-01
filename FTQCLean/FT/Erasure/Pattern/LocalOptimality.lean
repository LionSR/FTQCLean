/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.SupportOdds
import FTQCLean.Quantum.State.EntropyDeficit

/-!
# Local optimality of maximal mixing under correlated erasure

For a given input, the change of coherent information relative to
maximal mixing is the mean entropy deficit on lost qubits minus that
on survivors. A bound on the complete-loss odds of every support gives
a quantitative upper bound on this difference. The radius of local
optimality uses only the odds and scales with the eigenvalues relative
to their maximally mixed value, independently of the number of sites.
-/

open Finset Matrix InformationTheory Pauli
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace PatternLoss

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω]
  {X : Ω → Finset ι} {u : Ω → ℝ} {q a b : ℝ}
  {ρ : Matrix (ι → F2) (ι → F2) ℂ}

/-- Excess coherent information in nats, measured from maximal mixing. -/
noncomputable def coherentGain (X : Ω → Finset ι) (u : Ω → ℝ)
    (ρ : Matrix (ι → F2) (ι → F2) ℂ) : ℝ :=
  ∑ t, u t * (entropyDeficit (reducedOn (X := fun _ => F2) (X t) ρ) -
    entropyDeficit (reducedOn (X := fun _ => F2) (X t)ᶜ ρ))

/-- The complete-loss tests control normalized purities of arbitrary
quantum inputs by the same odds. -/
theorem SupportOdds.purity (h : SupportOdds X u q) (hρ : ρ.IsHermitian) (ht : ρ.trace = 1) :
    q * (∑ t, u t * purityExcess (reducedOn (X := fun _ => F2) (X t) ρ)) ≤
    (1 - q) * ∑ t, u t * purityExcess (reducedOn (X := fun _ => F2) (X t)ᶜ ρ) := by
  refine h.sum (B := fun v : {v : Symp ι F2 // v ≠ 0} => v.val.support)
    (w := fun v => Complex.normSq (sigma v.val * ρ).trace)
    (f := fun E => purityExcess (reducedOn (X := fun _ => F2) E ρ))
    (fun v => ne_empty_iff_nonempty.mp (mt Symp.support_eq_empty.mp v.property))
    (fun _ => Complex.normSq_nonneg _) ?_
  intro E
  rw [purityExcess_reducedOn hρ ht]
  exact sum_subtype _ (fun _ => by simp) (fun v : Symp ι F2 =>
    if v.support ⊆ E then Complex.normSq (sigma v * ρ).trace else 0)

/-- Spectral obstruction to a positive gain. This is quantitative even
away from the maximally mixed input. -/
theorem SupportOdds.gain_bound (h : SupportOdds X u q) (hu : ∀ t, 0 ≤ u t) (hq : 0 ≤ q)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (ha : 0 ≤ a) (hs : ρ.RelativeBounds a b) :
    q * coherentGain X u ρ ≤ ((1 - q) * klSlope a - q * klSlope b) *
      ∑ t, u t * purityExcess (reducedOn (X := fun _ => F2) (X t)ᶜ ρ) := by
  let P (E : Finset ι) := purityExcess (reducedOn (X := fun _ => F2) E ρ)
  let D (E : Finset ι) := entropyDeficit (reducedOn (X := fun _ => F2) E ρ)
  have he (E : Finset ι) : klSlope b * P E ≤ D E ∧ D E ≤ klSlope a * P E :=
    (hs.reducedOn E).deficit ha (hρ.reducedOn E).isHermitian
      ((trace_reducedOn _ _).trans ht)
  have hg : coherentGain X u ρ ≤
      klSlope a * (∑ t, u t * P (X t)) - klSlope b * (∑ t, u t * P (X t)ᶜ) := by
    unfold coherentGain
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [mul_left_comm (klSlope a), mul_left_comm (klSlope b), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (he (X t)).2 (he (X t)ᶜ).1) (hu t)
  refine (mul_le_mul_of_nonneg_left hg hq).trans ?_
  have hp := mul_le_mul_of_nonneg_left (h.purity hρ.isHermitian ht) (klSlope_pos ha).le
  unfold P
  linarith only [hp]

private theorem survivor_pos (hu : ∀ t, 0 ≤ u t) (h₀ : ∃ t, 0 < u t ∧ X t = ∅)
    (hρ : ρ.IsHermitian) (ht : ρ.trace = 1)
    (hne : ρ ≠ ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1) :
    0 < ∑ t, u t * purityExcess (reducedOn (X := fun _ => F2) (X t)ᶜ ρ) := by
  have hv : ∃ v : Symp ι F2, v ≠ 0 ∧ (sigma v * ρ).trace ≠ 0 := by
    by_contra! hn
    apply hne
    conv_lhs => rw [eq_sum_trace_smul_sigma ρ]
    rw [sum_eq_single (0 : Symp ι F2) (fun v _ h => by rw [hn v h, mul_zero, zero_smul])
      (by simp)]
    simp [sigma, ht]
  obtain ⟨v, hv, hv'⟩ := hv
  obtain ⟨t, ht₀, ht'⟩ := h₀
  simp_rw [purityExcess_reducedOn hρ ht]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun t => u t *
    ∑ v : Symp ι F2 with v ≠ 0, if v.support ⊆ (X t)ᶜ then
      Complex.normSq (sigma v * ρ).trace else 0) (fun t _ => mul_nonneg (hu t)
        (sum_nonneg fun _ _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl)) (mem_univ t))
  rw [ht', compl_empty]
  simp only [subset_univ, ite_true]
  exact mul_pos ht₀ ((Complex.normSq_pos.mpr hv').trans_le
    (single_le_sum (fun _ _ => Complex.normSq_nonneg _) (mem_filter.mpr ⟨mem_univ v, hv⟩)))

/-- Strict local optimality under the endpoint comparison. Only one
positive-weight all-surviving branch is needed to ensure strictness. -/
theorem SupportOdds.strict_gain_bound (h : SupportOdds X u q) (hu : ∀ t, 0 ≤ u t)
    (h₀ : ∃ t, 0 < u t ∧ X t = ∅) (hq : 0 < q)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hne : ρ ≠ ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)
    (ha : 0 ≤ a) (hs : ρ.RelativeBounds a b)
    (hgap : (1 - q) * klSlope a < q * klSlope b) : coherentGain X u ρ < 0 := by
  have hlt := (h.gain_bound hu hq.le hρ ht ha hs).trans_lt
    (mul_neg_of_neg_of_pos (sub_neg.mpr hgap) (survivor_pos hu h₀ hρ.isHermitian ht hne))
  exact neg_of_mul_neg_right hlt hq.le

/-- **A dimension-independent relative radius.** At every nontrivial
input with eigenvalues in [(1−δ)/d,(1+δ)/d] the gain is strictly negative
if 0 ≤ δ ≤ 1 and δ < 4q − 2. Here d is the dimension of the whole register. -/
theorem SupportOdds.local_maximum (h : SupportOdds X u q) (hu : ∀ t, 0 ≤ u t)
    (h₀ : ∃ t, 0 < u t ∧ X t = ∅) (hq : q ≤ 1)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hne : ρ ≠ ((2 : ℂ) ^ Fintype.card ι)⁻¹ • 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hgap : δ < 4 * q - 2)
    (hs : ρ.RelativeBounds (1 - δ) (1 + δ)) : coherentGain X u ρ < 0 := by
  have hpos : 0 < q := by linarith only [hδ, hgap]
  refine h.strict_gain_bound hu h₀ hpos hρ ht hne (sub_nonneg.mpr hδ') hs ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (klSlope_left (sub_nonneg.mpr hδ') (sub_le_self 1 hδ)).2 (sub_nonneg.mpr hq)) ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (klSlope_right (le_add_of_nonneg_right hδ)).1 hpos.le)
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith only [hgap]

end PatternLoss
