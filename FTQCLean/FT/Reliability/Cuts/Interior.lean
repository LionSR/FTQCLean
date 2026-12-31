/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.ProductWeights
import FTQCLean.FT.Reliability.Cuts.TwoSigns
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# A negative exponential moment from admissible perturbations

Think of the elements of the complex vector space A as local maps in the
Heisenberg picture. The global response is separately linear in the maps.
At every site two pairs of perturbations of the unperturbed map are admissible.
For example, the real and imaginary parts of a cross term in a unitary dilation
give such perturbations when the channel has a completely depolarising part.

The conclusion estimates the weighted sum of squared norms over all choices of
cross terms. There is no factor depending on the number of sites. The theorem
is conditional on the four perturbations staying in the prescribed sets, and
on the pointwise estimate for admissible choices of all the maps.
-/

namespace Reliability

open Finset Function

variable {G A E R : Type*} [Fintype G] [DecidableEq G] [Fintype R]
variable [AddCommGroup A] [Module ℂ A]
variable [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- At each site there is a central map and a family of cross terms.
Each companion represents the adjoint cross term for Hermitian arguments. -/
structure Interior (G A R : Type*) [AddCommGroup A] [Module ℂ A] where
  allowed : G → Set A
  center : G → A
  term : G → R → A
  companion : G → R → A
  radius : ℝ
  central : ∀ i, center i ∈ allowed i
  real_pair : ∀ i r, let d := (radius : ℂ) • (term i r + companion i r)
                     center i + d ∈ allowed i ∧ center i - d ∈ allowed i
  imag_pair : ∀ i r, let d := ((radius : ℂ) * Complex.I) • (term i r - companion i r)
                     center i + d ∈ allowed i ∧ center i - d ∈ allowed i

namespace Interior

variable (K : Interior G A R)

omit [Fintype G] [DecidableEq G] [Fintype R] in
/-- Substitute a cross term at the sites with nonempty labels. -/
def columns (a : G → A) (x : G → Option R) : G → A :=
  fun i ↦ (x i).elim (a i) (K.term i)

/-- The factor charged for each nonempty label. -/
noncomputable def decay : ℝ := K.radius ^ 2 / (3 * Fintype.card R)

/-- Product weights for a partial expansion on a set of sites. -/
noncomputable def factor (S : Finset G) (i : G) : Option R → ℝ
  | none => 1
  | some _ => if i ∈ S then K.decay else 0

omit [Fintype G] in
theorem factor_nonneg (S : Finset G) (i : G) (r : Option R) : 0 ≤ K.factor S i r := by
  cases r
  · exact zero_le_one
  · simp only [factor, decay]
    split <;> positivity

/-- Scalar observables obtained by evaluating a multilinear function at a list of maps. -/
abbrev Scalar (G A : Type*) [AddCommGroup A] [Module ℂ A] :=
  MultilinearMap (RingHom.id ℂ) (fun _ : G ↦ A) ℂ

variable (F : MultilinearMap (RingHom.id ℂ) (fun _ : G ↦ A) E) (q b : Scalar G A)

/-- A bound for the partial expansion. Only the sites in S are expanded. -/
def Bound (S : Finset G) (a : G → A) : Prop :=
  energy (productWeight (K.factor S)) (fun x ↦ F (K.columns a x)) ≤ (q a).re * √(b a).re

private theorem directional {S : Finset G} {a : G → A} {i : G} (hi : i ∉ S)
    (d : A) (hp : K.Bound F q b S (update a i (a i + d)))
    (hm : K.Bound F q b S (update a i (a i - d)))
    (hqp : 0 ≤ (q (update a i (a i + d))).re) (hqm : 0 ≤ (q (update a i (a i - d))).re)
    (hbp : 0 ≤ (b (update a i (a i + d))).re) (hbm : 0 ≤ (b (update a i (a i - d))).re) :
    energy (productWeight (K.factor S)) (fun x ↦ F (K.columns a x)) +
        energy (productWeight (K.factor S)) (fun x ↦ F (update (K.columns a x) i d)) / 3 ≤
      (q a).re * √(b a).re := by
  let w := productWeight (K.factor S)
  let X := fun x ↦ F (K.columns a x)
  let Y := fun x ↦ F (update (K.columns a x) i d)
  have he (c : A) : energy w (fun x ↦ F (K.columns (update a i c) x)) =
      energy w (fun x ↦ F (update (K.columns a x) i c)) := by
    refine sum_congr rfl fun x _ ↦ ?_
    cases h : x i with
    | none =>
      have heq : K.columns (update a i c) x = update (K.columns a x) i c := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [columns, h]
        · simp [columns, update_of_ne hj]
      simp only [heq]
    | some r =>
      have hz : w x = 0 := prod_eq_zero (mem_univ i) (by simp [factor, h, hi])
      rw [hz, zero_mul, zero_mul]
  have hbase : energy w (fun x ↦ F (update (K.columns a x) i (a i))) = energy w X := by
    rw [← he, update_eq_self]
  let X' := fun x ↦ F (update (K.columns a x) i (a i))
  have hp' : energy w (X' + Y) ≤ (q (update a i (a i + d))).re *
      √(b (update a i (a i + d))).re := by
    unfold Bound at hp
    rw [show productWeight (K.factor S) = w from rfl, he] at hp
    simp_rw [F.map_update_add] at hp
    exact hp
  have hm' : energy w (X' - Y) ≤ (q (update a i (a i - d))).re *
      √(b (update a i (a i - d))).re := by
    unfold Bound at hm
    rw [show productWeight (K.factor S) = w from rfl, he] at hm
    simp_rw [F.map_update_sub] at hm
    exact hm
  have h := two_signs (productWeight_nonneg (K.factor_nonneg S)) hqp hqm hbp hbm hp' hm'
  have avg (f : Scalar G A) :
      ((f (update a i (a i + d))).re + (f (update a i (a i - d))).re) / 2 = (f a).re := by
    rw [f.map_update_add, f.map_update_sub, update_eq_self, Complex.add_re, Complex.sub_re]
    ring
  rw [avg q, avg b] at h
  change energy w X' + energy w Y / 3 ≤ _ at h
  exact (congrArg (fun z ↦ z + energy w Y / 3) hbase).symm.trans_le h

/-- The pointwise assumption on unexpanded admissible maps. For a state on the
input, q is the expectation, b is the trace, and F gives the action on a purification. -/
def Pointwise : Prop :=
  ∀ a : G → A, (∀ i, a i ∈ K.allowed i) →
    0 ≤ (q a).re ∧ 0 ≤ (b a).re ∧ ‖F a‖ ^ 2 ≤ (q a).re * √(b a).re

private theorem one_term (h : K.Pointwise F q b) {S : Finset G} {a : G → A}
    {i : G} (hi : i ∉ S) (ha : ∀ j, a j ∈ K.allowed j) (hc : a i = K.center i)
    (ih : ∀ c ∈ K.allowed i, K.Bound F q b S (update a i c)) (r : R) :
    energy (productWeight (K.factor S)) (fun x ↦ F (K.columns a x)) +
        K.radius ^ 2 / 3 *
          energy (productWeight (K.factor S)) (fun x ↦ F (update (K.columns a x) i (K.term i r))) ≤
      (q a).re * √(b a).re := by
  let w := productWeight (K.factor S)
  let X := fun x ↦ F (K.columns a x)
  let Y := fun c x ↦ F (update (K.columns a x) i c)
  have hc' (c : A) (hci : c ∈ K.allowed i) : ∀ j, update a i c j ∈ K.allowed j := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hci
    · rw [update_of_ne hj]
      exact ha j
  have hd (d : A) (had : K.center i + d ∈ K.allowed i ∧ K.center i - d ∈ K.allowed i) :
      energy w X + energy w (Y d) / 3 ≤ (q a).re * √(b a).re := by
    rw [← hc] at had
    have hp := h _ (hc' _ had.1)
    have hm := h _ (hc' _ had.2)
    exact K.directional F q b hi d (ih _ had.1) (ih _ had.2) hp.1 hm.1 hp.2.1 hm.2.1
  let Z := Y (K.term i r)
  let T := Y (K.companion i r)
  have hp := hd _ (K.real_pair i r)
  have hm := hd _ (K.imag_pair i r)
  have hp' : Y ((K.radius : ℂ) • (K.term i r + K.companion i r)) =
      (K.radius : ℂ) • (Z + T) := by
    ext x
    simp only [Y, Z, T, F.map_update_smul, RingHom.id_apply, F.map_update_add,
      Pi.smul_apply, Pi.add_apply]
  have hm' : Y (((K.radius : ℂ) * Complex.I) • (K.term i r - K.companion i r)) =
      ((K.radius : ℂ) * Complex.I) • (Z - T) := by
    ext x
    simp only [Y, Z, T, F.map_update_smul, RingHom.id_apply, F.map_update_sub,
      Pi.smul_apply, Pi.sub_apply]
  rw [hp', energy_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  rw [hm', energy_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hm
  have hpar := congrArg (fun z ↦ K.radius ^ 2 * z) (energy_parallelogram w Z T)
  have ht := mul_nonneg (sq_nonneg K.radius) (energy_nonneg (productWeight_nonneg (K.factor_nonneg
      S)) T)
  change 0 ≤ K.radius ^ 2 * energy w T at ht
  change energy w X + K.radius ^ 2 / 3 * energy w Z ≤ _
  linarith

private theorem expand [Nonempty R] (h : K.Pointwise F q b) (S : Finset G)
    (a : G → A) (ha : ∀ i, a i ∈ K.allowed i) (hc : ∀ i ∈ S, a i = K.center i) :
    K.Bound F q b S a := by
  classical
  induction S using Finset.induction_on generalizing a with
  | empty =>
    have hf : K.factor ∅ = fun (_ : G) r ↦ if r = none then 1 else 0 := by
      ext i r
      cases r <;> simp [factor]
    unfold Bound energy
    rw [hf, sum_productWeight_point (fun _ ↦ none)]
    exact (h a ha).2.2
  | @insert i S hi ih =>
    have ih' (c : A) (hc' : c ∈ K.allowed i) : K.Bound F q b S (update a i c) := by
      apply ih
      · intro j
        by_cases hj : j = i
        · subst j
          simpa using hc'
        · rw [update_of_ne hj]
          exact ha j
      · intro j hj
        have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
        rw [update_of_ne hji]
        exact hc j (mem_insert_of_mem hj)
    let w := productWeight (K.factor S)
    let X := fun x ↦ F (K.columns a x)
    let Y := fun r x ↦ F (update (K.columns a x) i (K.term i r))
    have ht (r : R) : energy w X + K.radius ^ 2 / 3 * energy w (Y r) ≤
        (q a).re * √(b a).re :=
      K.one_term F q b h hi ha (hc i (mem_insert_self ..)) ih' r
    have hne : ∀ j, j ≠ i → K.factor (insert i S) j = K.factor S j := by
      intro j hj
      funext r
      cases r <;> simp [factor, hj]
    have hone : ∑ r, K.factor S i r = 1 := by simp [Fintype.sum_option, factor, hi]
    have hnone : ∑ x, w x * ‖X (update x i none)‖ ^ 2 = energy w X := by
      refine sum_congr rfl fun x _ ↦ ?_
      cases hxi : x i with
      | none => rw [← hxi, update_eq_self]
      | some r =>
        have hz : w x = 0 := prod_eq_zero (mem_univ i) (by simp [factor, hxi, hi])
        rw [hz, zero_mul, zero_mul]
    have hsome (r : R) (x : G → Option R) : X (update x i (some r)) = Y r x := by
      unfold X Y
      congr 1
      ext j
      by_cases hj : j = i
      · subst j
        simp [columns]
      · simp [columns, update_of_ne hj]
    unfold Bound energy
    rw [sum_productWeight_change hne hone, Fintype.sum_option]
    change K.factor (insert i S) i none * (∑ x, w x * ‖X (update x i none)‖ ^ 2) +
      (∑ r, K.factor (insert i S) i (some r) *
        ∑ x, w x * ‖X (update x i (some r))‖ ^ 2) ≤ _
    rw [hnone]
    simp only [factor, one_mul, hsome, mem_insert_self, ↓reduceIte]
    change energy w X + (∑ r, K.decay * energy w (Y r)) ≤ _
    have ht' := sum_le_sum (s := univ) (fun r _ ↦ ht r)
    rw [sum_add_distrib, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
      ← mul_sum] at ht'
    have hcard : 0 < (Fintype.card R : ℝ) := by positivity
    rw [← mul_sum, decay, ← div_div, div_mul_eq_mul_div, ← le_sub_iff_add_le',
      div_le_iff₀ hcard]
    linarith

/-- Negative exponential moment. The weight of a configuration with n nonempty
labels is the nth power of the squared radius divided by three times the number
of available nonempty labels. No bound on the number of sites is assumed. -/
theorem negative_moment [Nonempty R] (h : K.Pointwise F q b) :
    ∑ x, (∏ i : G, (x i : Option R).elim 1 (fun _ ↦ K.decay)) *
        ‖F (K.columns K.center x)‖ ^ 2 ≤ (q K.center).re * √(b K.center).re := by
  have hf : K.factor univ = fun (_ : G) (r : Option R) ↦ r.elim 1 (fun _ ↦ K.decay) := by
    funext i r
    cases r <;> simp [factor]
  have h' := K.expand F q b h univ K.center K.central (fun _ _ ↦ rfl)
  unfold Bound at h'
  rw [hf] at h'
  exact h'

end Interior
end Reliability
